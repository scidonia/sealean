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

section ScanStringUniversal

open Sealean.Contracts


def scan_stringBI0 : SExpr :=
  .index (.var "p" (.ptr .u8)) (.var "i" .u64) .u8

def scan_stringBI (k : Nat) : SExpr :=
  .index (.var "p" (.ptr .u8)) (.arith .add (.var "i" .u64) (.num k .int) .u64) .u8

/-! ## Pure integer and conversion facts -/

theorem scan_string_emod (w a : Nat) (h : a < 2 ^ w) :
    (a : Int) % (2 : Int) ^ w = (a : Int) := by
  have h' : (a : Int) < ((2 ^ w : Nat) : Int) := Int.ofNat_lt.mpr h
  exact Int.emod_eq_of_lt (Int.natCast_nonneg a) h'

theorem scan_string_norm (w : Nat) (a : Nat) (h : a < 2 ^ w) :
    Val.normalize w (a : Int) = (a : Int) := scan_string_emod w a h

theorem scan_string_signedValue_of (w : Nat) (x : Int) (hx : Val.normalize w x = x)
    (hb : x < (2 : Int) ^ (w - 1)) :
    Val.signedValue w x = x := by
  unfold Val.signedValue
  dsimp only
  rw [hx]
  by_cases hc : x < (2 : Int) ^ (w - 1)
  · rw [if_pos hc]
  · exact absurd hb hc

theorem scan_string_i32 (q : Nat) (hq : q < 2 ^ 31) :
    Ty.interpret .i32 (q : Int) = (q : Int) := by
  have h32 : q < 2 ^ 32 := by omega
  have hnorm : Val.normalize 32 (q : Int) = (q : Int) := scan_string_norm 32 q h32
  have hb : (q : Int) < (2 : Int) ^ (32 - 1) := by
    have h2 : (q : Int) < ((2 ^ 31 : Nat) : Int) := Int.ofNat_lt.mpr hq
    have h3 : ((2 ^ 31 : Nat) : Int) = (2 : Int) ^ (32 - 1) := by
      rw [show (32 - 1) = 31 from rfl]; exact Int.natCast_pow 2 31
    rwa [h3] at h2
  unfold Ty.interpret
  simp only [Ty.isSigned, Ty.bitWidth, reduceIte]
  exact scan_string_signedValue_of 32 (q : Int) hnorm hb

theorem scan_string_u64 (a : Nat) (h : a < 2 ^ 64) :
    Ty.interpret .u64 (a : Int) = (a : Int) := by
  unfold Ty.interpret
  simp only [Ty.isSigned, Ty.bitWidth]
  exact scan_string_norm 64 a h

theorem scan_string_u8 (c : UInt8) :
    Ty.interpret .u8 (c.toNat : Int) = (c.toNat : Int) := by
  have h8 : c.toNat < 2 ^ 8 := by have := c.toNat_lt; omega
  unfold Ty.interpret
  simp only [Ty.isSigned, Ty.bitWidth]
  exact scan_string_norm 8 c.toNat h8

theorem scan_string_natCast_add (i k : Nat) : ((i + k : Nat) : Int) = (i : Int) + (k : Int) := by
  push_cast; rfl

/-! ## Abstract-value conversions and comparisons -/

theorem scan_string_cast_u8_i32_of (x : Int) (hu : Ty.interpret .u8 x = x)
    (hn : Val.normalize 32 x = x) :
    Val.cast .u8 .i32 (.int x) = .ok (.int x) := by
  have hform : Val.cast .u8 .i32 (.int x)
      = .ok (.int (Val.normalize 32 (Ty.interpret .u8 x))) := by
    unfold Val.cast
    simp only [Ty.isInteger, reduceIte]
    rw [if_neg (by decide : ¬ (Ty.i32 = Ty.bool))]
    rfl
  rw [hform, hu, hn]

theorem scan_string_cast_i32_i32_of (x : Int) (hu : Ty.interpret .i32 x = x)
    (hn : Val.normalize 32 x = x) :
    Val.cast .i32 .i32 (.int x) = .ok (.int x) := by
  have hform : Val.cast .i32 .i32 (.int x)
      = .ok (.int (Val.normalize 32 (Ty.interpret .i32 x))) := by
    unfold Val.cast
    simp only [Ty.isInteger, reduceIte]
    rw [if_neg (by decide : ¬ (Ty.i32 = Ty.bool))]
    rfl
  rw [hform, hu, hn]

theorem scan_string_cast_u64_u64_of (x : Int) (hu : Ty.interpret .u64 x = x)
    (hn : Val.normalize 64 x = x) :
    Val.cast .u64 .u64 (.int x) = .ok (.int x) := by
  have hform : Val.cast .u64 .u64 (.int x)
      = .ok (.int (Val.normalize 64 (Ty.interpret .u64 x))) := by
    unfold Val.cast
    simp only [Ty.isInteger, reduceIte]
    rw [if_neg (by decide : ¬ (Ty.u64 = Ty.bool))]
    rfl
  rw [hform, hu, hn]

theorem scan_string_cast_i32_u64_of (x : Int) (hu : Ty.interpret .i32 x = x)
    (hn : Val.normalize 64 x = x) :
    Val.cast .i32 .u64 (.int x) = .ok (.int x) := by
  have hform : Val.cast .i32 .u64 (.int x)
      = .ok (.int (Val.normalize 64 (Ty.interpret .i32 x))) := by
    unfold Val.cast
    simp only [Ty.isInteger, reduceIte]
    rw [if_neg (by decide : ¬ (Ty.u64 = Ty.bool))]
    rfl
  rw [hform, hu, hn]

theorem scan_string_compare_eq (x y : Int) :
    Val.compare .i32 .eq (.int x) (.int y) =
      .ok (.int (if decide (x = y) then 1 else 0)) := by
  simp [Val.compare]

theorem scan_string_compare_ne (x y : Int) :
    Val.compare .i32 .ne (.int x) (.int y) =
      .ok (.int (if decide (x ≠ y) then 1 else 0)) := by
  simp [Val.compare]

theorem scan_string_compare_lt (x y : Int) (hx : Ty.interpret .i32 x = x)
    (hy : Ty.interpret .i32 y = y) :
    Val.compare .i32 .lt (.int x) (.int y) =
      .ok (.int (if decide (x < y) then 1 else 0)) := by
  simp [Val.compare, hx, hy]

theorem scan_string_compare_le (x y : Int) (hx : Ty.interpret .i32 x = x)
    (hy : Ty.interpret .i32 y = y) :
    Val.compare .i32 .le (.int x) (.int y) =
      .ok (.int (if decide (x ≤ y) then 1 else 0)) := by
  simp [Val.compare, hx, hy]

theorem scan_string_compare_u64_lt (x y : Int) (hx : Ty.interpret .u64 x = x)
    (hy : Ty.interpret .u64 y = y) :
    Val.compare .u64 .lt (.int x) (.int y) =
      .ok (.int (if decide (x < y) then 1 else 0)) := by
  simp [Val.compare, hx, hy]

theorem scan_string_compare_u64_eq (x y : Int) :
    Val.compare .u64 .eq (.int x) (.int y) =
      .ok (.int (if decide (x = y) then 1 else 0)) := by
  simp [Val.compare]

theorem scan_string_ofSigned_u64 (y : Int) :
    Val.ofSigned .u64 y = .ok (.int (Val.normalize 64 y)) := by
  unfold Val.ofSigned
  simp [Ty.isSigned, Ty.bitWidth]

theorem scan_string_arith_add_u64 (x y : Int) (hx : Ty.interpret .u64 x = x)
    (hy : Ty.interpret .u64 y = y) (hs : Val.normalize 64 (x + y) = x + y) :
    Val.arith .u64 .add (.int x) (.int y) = .ok (.int (x + y)) := by
  unfold Val.arith
  dsimp only
  rw [hx, hy, scan_string_ofSigned_u64, hs]

/-! ## Evaluating the emitted scalar expressions -/

theorem scan_string_cond_of_eval {env : Env} {m : Mem} {e : SExpr} {b : Bool}
    (h : evalExpr env m e = .ok (.int (if b then 1 else 0))) :
    evalCond env m e = .ok b := by
  unfold evalCond
  rw [h]
  cases b <;> rfl

theorem scan_string_eval_add (env : Env) (m : Mem) (i k : Nat)
    (hi : env "i" = some (.int (i : Int)))
    (hi64 : i < 2 ^ 64) (hk31 : k < 2 ^ 31) (hik : i + k < 2 ^ 64) :
    evalExpr env m (.arith .add (.var "i" .u64) (.num k .int) .u64) =
      .ok (.int ((i + k : Nat) : Int)) := by
  have ha : evalExpr env m (.var "i" .u64) = .ok (.int (i : Int)) := by
    simp [evalExpr, hi]
  have hb : evalExpr env m (.num k .int) = .ok (.int (k : Int)) := rfl
  have hc1 : Val.cast .u64 .u64 (.int (i : Int)) = .ok (.int (i : Int)) :=
    scan_string_cast_u64_u64_of (i : Int) (scan_string_u64 i hi64) (scan_string_norm 64 i hi64)
  have hk64 : k < 2 ^ 64 := by omega
  have hc2 : Val.cast .i32 .u64 (.int (k : Int)) = .ok (.int (k : Int)) :=
    scan_string_cast_i32_u64_of (k : Int) (scan_string_i32 k hk31) (scan_string_norm 64 k hk64)
  have har : Val.arith .u64 .add (.int (i : Int)) (.int (k : Int)) =
      .ok (.int ((i : Int) + (k : Int))) :=
    scan_string_arith_add_u64 (i : Int) (k : Int) (scan_string_u64 i hi64) (scan_string_u64 k hk64)
      (scan_string_norm 64 (i + k) hik)
  rw [Fragment.frag_evalExpr_arith ha hb]
  simp only [castVal, SExpr.ty, STy.target, arithOpToVal]
  rw [hc1, hc2]
  dsimp only
  rw [har, scan_string_natCast_add]

/-- A byte load at `p[i]`. -/
theorem scan_string_eval_byte_i0 (env : Env) (m : Mem) (b : Block) (o i : Nat)
    (c : UInt8) (blk : Alloc)
    (hp : env "p" = some (.ptr b o))
    (hi : env "i" = some (.int (i : Int))) (hi64 : i < 2 ^ 64)
    (hblk : m.blocks b = some blk) (hin : o + i < blk.size)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalExpr env m (.index (.var "p" (.ptr .u8)) (.var "i" .u64) .u8) =
      .ok (.int (c.toNat : Int)) := by
  have hbase : evalExpr env m (.var "p" (.ptr .u8)) = .ok (.ptr b o) := by
    simp [evalExpr, hp]
  have hidx : evalExpr env m (.var "i" .u64) = .ok (.int (i : Int)) := by
    simp [evalExpr, hi]
  rw [Fragment.frag_evalExpr_index hbase hidx]
  simp only [SExpr.ty, STy.target]
  rw [scan_string_u64 i hi64, show Ty.sizeOf .u8 = 1 from rfl]
  simp only [Int.natCast_one, Int.mul_one]
  have hptr : m.ptrAdd (.ptr b o) (i : Int) = .ok (.ptr b (o + i)) := by
    have hneg : ¬ ((o : Int) + (i : Int) < 0) := by omega
    have htoNat : ((o : Int) + (i : Int)).toNat = o + i := by omega
    have hle : o + i ≤ blk.size := by omega
    simp [Mem.ptrAdd, hneg, hblk, htoNat, hle]
  rw [hptr]
  exact jsonLexAux_mem_load_u8_byte hcell

/-- A byte load at `p[i + k]`. -/
theorem scan_string_eval_byte_add (env : Env) (m : Mem) (b : Block) (o i k : Nat)
    (c : UInt8) (blk : Alloc)
    (hp : env "p" = some (.ptr b o))
    (hi : env "i" = some (.int (i : Int))) (hi64 : i < 2 ^ 64)
    (hk31 : k < 2 ^ 31) (hik : i + k < 2 ^ 64)
    (hblk : m.blocks b = some blk) (hin : o + (i + k) < blk.size)
    (hcell : m.cell? b (o + (i + k)) = some (.byte c)) :
    evalExpr env m (.index (.var "p" (.ptr .u8))
        (.arith .add (.var "i" .u64) (.num k .int) .u64) .u8) =
      .ok (.int (c.toNat : Int)) := by
  have hbase : evalExpr env m (.var "p" (.ptr .u8)) = .ok (.ptr b o) := by
    simp [evalExpr, hp]
  have hidx : evalExpr env m (.arith .add (.var "i" .u64) (.num k .int) .u64) =
      .ok (.int ((i + k : Nat) : Int)) := scan_string_eval_add env m i k hi hi64 hk31 hik
  rw [Fragment.frag_evalExpr_index hbase hidx]
  simp only [SExpr.ty, STy.target]
  rw [scan_string_u64 (i + k) hik, show Ty.sizeOf .u8 = 1 from rfl]
  simp only [Int.natCast_one, Int.mul_one]
  have hptr : m.ptrAdd (.ptr b o) ((i + k : Nat) : Int) = .ok (.ptr b (o + (i + k))) := by
    have hneg : ¬ ((o : Int) + ((i : Int) + (k : Int)) < 0) := by omega
    have htoNat : ((o : Int) + ((i : Int) + (k : Int))).toNat = o + (i + k) := by omega
    have hleI : ((o : Int) + ((i : Int) + (k : Int))) ≤ (blk.size : Int) := by omega
    have hleNat : o + (i + k) ≤ blk.size := by omega
    simp [Mem.ptrAdd, scan_string_natCast_add, hneg, hblk, htoNat, hleI, hleNat]
  rw [hptr]
  exact jsonLexAux_mem_load_u8_byte hcell

theorem scan_string_eval_add_var (env : Env) (m : Mem) (x : VarName) (i k : Nat)
    (hx : env x = some (.int (i : Int)))
    (hi64 : i < 2 ^ 64) (hk31 : k < 2 ^ 31) (hik : i + k < 2 ^ 64) :
    evalExpr env m (.arith .add (.var x .u64) (.num k .int) .u64) =
      .ok (.int ((i + k : Nat) : Int)) := by
  have ha : evalExpr env m (.var x .u64) = .ok (.int (i : Int)) := by
    simp [evalExpr, hx]
  have hb : evalExpr env m (.num k .int) = .ok (.int (k : Int)) := rfl
  have hk64 : k < 2 ^ 64 := by omega
  have hc1 : Val.cast .u64 .u64 (.int (i : Int)) = .ok (.int (i : Int)) :=
    scan_string_cast_u64_u64_of (i : Int) (scan_string_u64 i hi64) (scan_string_norm 64 i hi64)
  have hc2 : Val.cast .i32 .u64 (.int (k : Int)) = .ok (.int (k : Int)) :=
    scan_string_cast_i32_u64_of (k : Int) (scan_string_i32 k hk31) (scan_string_norm 64 k hk64)
  have har : Val.arith .u64 .add (.int (i : Int)) (.int (k : Int)) =
      .ok (.int ((i : Int) + (k : Int))) :=
    scan_string_arith_add_u64 (i : Int) (k : Int) (scan_string_u64 i hi64) (scan_string_u64 k hk64)
      (scan_string_norm 64 (i + k) hik)
  rw [Fragment.frag_evalExpr_arith ha hb]
  simp only [castVal, SExpr.ty, STy.target, arithOpToVal]
  rw [hc1, hc2]
  dsimp only
  rw [har, scan_string_natCast_add]

/-! ## Comparison conditions -/

theorem scan_string_cmp_u8_eq (env : Env) (m : Mem) (a : SExpr) (c : UInt8) (q : Nat)
    (ha : evalExpr env m a = .ok (.int (c.toNat : Int))) (hty : a.ty = .u8)
    (hq : q < 2 ^ 31) :
    evalExpr env m (.cmp .eq a (.num q .int)) =
      .ok (.int (if decide (c.toNat = q) then 1 else 0)) := by
  have hb : evalExpr env m (.num q .int) = .ok (.int (q : Int)) := rfl
  have huc : STy.usualConversion a.ty (SExpr.num q .int).ty = some .int := by
    rw [hty]; rfl
  have hca : (castVal a.ty .int (.int (c.toNat : Int))) = .ok (.int (c.toNat : Int)) := by
    rw [hty]
    exact scan_string_cast_u8_i32_of _ (scan_string_u8 c) (scan_string_norm 32 c.toNat (by have := c.toNat_lt; omega))
  have hcb : (castVal (SExpr.num q .int).ty .int (.int (q : Int))) = .ok (.int (q : Int)) :=
    scan_string_cast_i32_i32_of _ (scan_string_i32 q hq) (scan_string_norm 32 q (by omega))
  rw [Fragment.frag_evalExpr_cmp huc ha hb, hca, hcb]
  simp only [cmpOpToVal, STy.target]
  rw [scan_string_compare_eq]
  simp [Int.ofNat_inj]

theorem scan_string_cmp_u8_ne (env : Env) (m : Mem) (a : SExpr) (c : UInt8) (q : Nat)
    (ha : evalExpr env m a = .ok (.int (c.toNat : Int))) (hty : a.ty = .u8)
    (hq : q < 2 ^ 31) :
    evalExpr env m (.cmp .ne a (.num q .int)) =
      .ok (.int (if decide (c.toNat ≠ q) then 1 else 0)) := by
  have hb : evalExpr env m (.num q .int) = .ok (.int (q : Int)) := rfl
  have huc : STy.usualConversion a.ty (SExpr.num q .int).ty = some .int := by
    rw [hty]; rfl
  have hca : (castVal a.ty .int (.int (c.toNat : Int))) = .ok (.int (c.toNat : Int)) := by
    rw [hty]
    exact scan_string_cast_u8_i32_of _ (scan_string_u8 c) (scan_string_norm 32 c.toNat (by have := c.toNat_lt; omega))
  have hcb : (castVal (SExpr.num q .int).ty .int (.int (q : Int))) = .ok (.int (q : Int)) :=
    scan_string_cast_i32_i32_of _ (scan_string_i32 q hq) (scan_string_norm 32 q (by omega))
  rw [Fragment.frag_evalExpr_cmp huc ha hb, hca, hcb]
  simp only [cmpOpToVal, STy.target]
  rw [scan_string_compare_ne]
  simp [Int.ofNat_inj]

theorem scan_string_cmp_u8_lt (env : Env) (m : Mem) (a : SExpr) (c : UInt8) (q : Nat)
    (ha : evalExpr env m a = .ok (.int (c.toNat : Int))) (hty : a.ty = .u8)
    (hq : q < 2 ^ 31) :
    evalExpr env m (.cmp .lt a (.num q .int)) =
      .ok (.int (if decide (c.toNat < q) then 1 else 0)) := by
  have hb : evalExpr env m (.num q .int) = .ok (.int (q : Int)) := rfl
  have huc : STy.usualConversion a.ty (SExpr.num q .int).ty = some .int := by
    rw [hty]; rfl
  have hca : (castVal a.ty .int (.int (c.toNat : Int))) = .ok (.int (c.toNat : Int)) := by
    rw [hty]
    exact scan_string_cast_u8_i32_of _ (scan_string_u8 c) (scan_string_norm 32 c.toNat (by have := c.toNat_lt; omega))
  have hcb : (castVal (SExpr.num q .int).ty .int (.int (q : Int))) = .ok (.int (q : Int)) :=
    scan_string_cast_i32_i32_of _ (scan_string_i32 q hq) (scan_string_norm 32 q (by omega))
  rw [Fragment.frag_evalExpr_cmp huc ha hb, hca, hcb]
  simp only [cmpOpToVal, STy.target]
  rw [scan_string_compare_lt _ _ (scan_string_i32 c.toNat (by have := c.toNat_lt; omega)) (scan_string_i32 q hq)]
  simp [Int.ofNat_lt]

theorem scan_string_cmp_u8_le (env : Env) (m : Mem) (a : SExpr) (c : UInt8) (q : Nat)
    (ha : evalExpr env m a = .ok (.int (c.toNat : Int))) (hty : a.ty = .u8)
    (hq : q < 2 ^ 31) :
    evalExpr env m (.cmp .le a (.num q .int)) =
      .ok (.int (if decide (c.toNat ≤ q) then 1 else 0)) := by
  have hb : evalExpr env m (.num q .int) = .ok (.int (q : Int)) := rfl
  have huc : STy.usualConversion a.ty (SExpr.num q .int).ty = some .int := by
    rw [hty]; rfl
  have hca : (castVal a.ty .int (.int (c.toNat : Int))) = .ok (.int (c.toNat : Int)) := by
    rw [hty]
    exact scan_string_cast_u8_i32_of _ (scan_string_u8 c) (scan_string_norm 32 c.toNat (by have := c.toNat_lt; omega))
  have hcb : (castVal (SExpr.num q .int).ty .int (.int (q : Int))) = .ok (.int (q : Int)) :=
    scan_string_cast_i32_i32_of _ (scan_string_i32 q hq) (scan_string_norm 32 q (by omega))
  rw [Fragment.frag_evalExpr_cmp huc ha hb, hca, hcb]
  simp only [cmpOpToVal, STy.target]
  rw [scan_string_compare_le _ _ (scan_string_i32 c.toNat (by have := c.toNat_lt; omega)) (scan_string_i32 q hq)]
  simp [Int.ofNat_le]

theorem scan_string_cmp_le_u8_const (env : Env) (m : Mem) (a : SExpr) (c : UInt8) (q : Nat)
    (ha : evalExpr env m a = .ok (.int (c.toNat : Int))) (hty : a.ty = .u8)
    (hq : q < 2 ^ 31) :
    evalExpr env m (.cmp .le (.num q .int) a) =
      .ok (.int (if decide (q ≤ c.toNat) then 1 else 0)) := by
  have hb : evalExpr env m (.num q .int) = .ok (.int (q : Int)) := rfl
  have huc : STy.usualConversion (SExpr.num q .int).ty a.ty = some .int := by
    rw [hty]; rfl
  have hca : (castVal (SExpr.num q .int).ty .int (.int (q : Int))) = .ok (.int (q : Int)) :=
    scan_string_cast_i32_i32_of _ (scan_string_i32 q hq) (scan_string_norm 32 q (by omega))
  have hcb : (castVal a.ty .int (.int (c.toNat : Int))) = .ok (.int (c.toNat : Int)) := by
    rw [hty]
    exact scan_string_cast_u8_i32_of _ (scan_string_u8 c) (scan_string_norm 32 c.toNat (by have := c.toNat_lt; omega))
  rw [Fragment.frag_evalExpr_cmp huc hb ha, hca, hcb]
  simp only [cmpOpToVal, STy.target]
  rw [scan_string_compare_le _ _ (scan_string_i32 q hq) (scan_string_i32 c.toNat (by have := c.toNat_lt; omega))]
  simp [Int.ofNat_le]

theorem scan_string_cmp_lt_u64_var (env : Env) (m : Mem) (i n : Nat)
    (hi : env "i" = some (.int (i : Int))) (hn : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalExpr env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) =
      .ok (.int (if decide (i < n) then 1 else 0)) := by
  have ha : evalExpr env m (.var "i" .u64) = .ok (.int (i : Int)) := by simp [evalExpr, hi]
  have hb : evalExpr env m (.var "n" .u64) = .ok (.int (n : Int)) := by simp [evalExpr, hn]
  have huc : STy.usualConversion (SExpr.var "i" .u64).ty (SExpr.var "n" .u64).ty = some .u64 := rfl
  have hca : (castVal (SExpr.var "i" .u64).ty .u64 (.int (i : Int))) = .ok (.int (i : Int)) :=
    scan_string_cast_u64_u64_of _ (scan_string_u64 i hi64) (scan_string_norm 64 i hi64)
  have hcb : (castVal (SExpr.var "n" .u64).ty .u64 (.int (n : Int))) = .ok (.int (n : Int)) :=
    scan_string_cast_u64_u64_of _ (scan_string_u64 n hn64) (scan_string_norm 64 n hn64)
  rw [Fragment.frag_evalExpr_cmp huc ha hb, hca, hcb]
  simp only [cmpOpToVal, STy.target]
  rw [scan_string_compare_u64_lt _ _ (scan_string_u64 i hi64) (scan_string_u64 n hn64)]
  simp [Int.ofNat_lt]

theorem scan_string_cmp_bad_zero (env : Env) (m : Mem) (bd : Nat)
    (hbad : env "bad" = some (.int (bd : Int))) (hbd : bd < 2 ^ 64) :
    evalExpr env m (.cmp .eq (.var "bad" .u64) (.num 0 .int)) =
      .ok (.int (if decide (bd = 0) then 1 else 0)) := by
  have ha : evalExpr env m (.var "bad" .u64) = .ok (.int (bd : Int)) := by simp [evalExpr, hbad]
  have hb : evalExpr env m (.num 0 .int) = .ok (.int (0 : Int)) := rfl
  have huc : STy.usualConversion (SExpr.var "bad" .u64).ty (SExpr.num 0 .int).ty = some .u64 := rfl
  have hca : (castVal (SExpr.var "bad" .u64).ty .u64 (.int (bd : Int))) = .ok (.int (bd : Int)) :=
    scan_string_cast_u64_u64_of _ (scan_string_u64 bd hbd) (scan_string_norm 64 bd hbd)
  have hcb : (castVal (SExpr.num 0 .int).ty .u64 (.int (0 : Int))) = .ok (.int (0 : Int)) :=
    scan_string_cast_i32_u64_of _ (scan_string_i32 0 (by decide)) (scan_string_norm 64 0 (by decide))
  rw [Fragment.frag_evalExpr_cmp huc ha hb, hca, hcb]
  simp only [cmpOpToVal, STy.target]
  rw [scan_string_compare_u64_eq]
  simp

@[simp] theorem scan_string_truthy_one : Val.truthy (.int 1) = .ok true := rfl
@[simp] theorem scan_string_truthy_zero : Val.truthy (.int 0) = .ok false := rfl

/-! Condition combinators -/

theorem scan_string_cond_and {env : Env} {m : Mem} {a b : SExpr} {x y : Bool}
    (ha : evalCond env m a = .ok x) (hb : evalCond env m b = .ok y) :
    evalCond env m (.land a b) = .ok (x && y) := by
  obtain ⟨va, hva, htva⟩ : ∃ va, evalExpr env m a = .ok va ∧ Val.truthy va = .ok x := by
    unfold evalCond at ha
    cases h : evalExpr env m a with
    | error f => simp [h] at ha
    | ok va => exact ⟨va, rfl, by simpa [h] using ha⟩
  obtain ⟨vb, hvb, htvb⟩ : ∃ vb, evalExpr env m b = .ok vb ∧ Val.truthy vb = .ok y := by
    unfold evalCond at hb
    cases h : evalExpr env m b with
    | error f => simp [h] at hb
    | ok vb => exact ⟨vb, rfl, by simpa [h] using hb⟩
  cases x <;> cases y <;>
    simp [evalCond, evalExpr, hva, htva, hvb, htvb] <;> rfl

theorem scan_string_cond_or {env : Env} {m : Mem} {a b : SExpr} {x y : Bool}
    (ha : evalCond env m a = .ok x) (hb : evalCond env m b = .ok y) :
    evalCond env m (.lor a b) = .ok (x || y) := by
  obtain ⟨va, hva, htva⟩ : ∃ va, evalExpr env m a = .ok va ∧ Val.truthy va = .ok x := by
    unfold evalCond at ha
    cases h : evalExpr env m a with
    | error f => simp [h] at ha
    | ok va => exact ⟨va, rfl, by simpa [h] using ha⟩
  obtain ⟨vb, hvb, htvb⟩ : ∃ vb, evalExpr env m b = .ok vb ∧ Val.truthy vb = .ok y := by
    unfold evalCond at hb
    cases h : evalExpr env m b with
    | error f => simp [h] at hb
    | ok vb => exact ⟨vb, rfl, by simpa [h] using hb⟩
  cases x <;> cases y <;>
    simp [evalCond, evalExpr, hva, htva, hvb, htvb] <;> rfl



/-! ## The emitted loop body and its conditions -/

def scan_stringEq (e : SExpr) (q : Nat) : SExpr := .cmp .eq e (.num q .int)
def scan_stringNe (e : SExpr) (q : Nat) : SExpr := .cmp .ne e (.num q .int)
def scan_stringLtq (e : SExpr) (q : Nat) : SExpr := .cmp .lt e (.num q .int)
def scan_stringLe (e : SExpr) (q : Nat) : SExpr := .cmp .le e (.num q .int)
def scan_stringLeK (q : Nat) (e : SExpr) : SExpr := .cmp .le (.num q .int) e

def scan_stringHex (e : SExpr) : SExpr :=
  .lor (.lor (.land (scan_stringLeK 48 e) (scan_stringLe e 57))
              (.land (scan_stringLeK 65 e) (scan_stringLe e 70)))
        (.land (scan_stringLeK 97 e) (scan_stringLe e 102))

def scan_stringCBound (q : Nat) : SExpr :=
  .cmp .lt (.arith .add (.var "i" .u64) (.num q .int) .u64) (.var "n" .u64)

def scan_stringCQuote : SExpr := scan_stringEq scan_stringBI0 34
def scan_stringCBack : SExpr := scan_stringEq scan_stringBI0 92
def scan_stringCU : SExpr := scan_stringEq (scan_stringBI 1) 117
def scan_stringCSimple : SExpr :=
  .lor (.lor (.lor (.lor (.lor (.lor (.lor (scan_stringEq (scan_stringBI 1) 34) (scan_stringEq (scan_stringBI 1) 92))
    (scan_stringEq (scan_stringBI 1) 47)) (scan_stringEq (scan_stringBI 1) 98)) (scan_stringEq (scan_stringBI 1) 102))
    (scan_stringEq (scan_stringBI 1) 110)) (scan_stringEq (scan_stringBI 1) 114)) (scan_stringEq (scan_stringBI 1) 116)
def scan_stringCUnicode : SExpr :=
  .land (.land (.land (.land (scan_stringCBound 5) (scan_stringHex (scan_stringBI 2))) (scan_stringHex (scan_stringBI 3)))
    (scan_stringHex (scan_stringBI 4))) (scan_stringHex (scan_stringBI 5))
def scan_stringCControl : SExpr := scan_stringLtq scan_stringBI0 32
def scan_stringCAscii : SExpr := scan_stringLtq scan_stringBI0 128
def scan_stringC2Bound : SExpr := scan_stringCBound 1
def scan_stringCLow : SExpr := scan_stringLtq scan_stringBI0 194
def scan_stringC224 : SExpr := scan_stringLtq scan_stringBI0 224
def scan_stringCUtf8_2 : SExpr :=
  .land (.land (scan_stringCBound 1) (scan_stringLeK 128 (scan_stringBI 1))) (scan_stringLe (scan_stringBI 1) 191)
def scan_stringC3Bound : SExpr := scan_stringCBound 2
def scan_stringC240 : SExpr := scan_stringLtq scan_stringBI0 240
def scan_stringCUtf8_3 : SExpr :=
  .land (.land (.land (.land (.land (.land (scan_stringCBound 2) (scan_stringLeK 128 (scan_stringBI 1)))
    (scan_stringLe (scan_stringBI 1) 191)) (scan_stringLeK 128 (scan_stringBI 2))) (scan_stringLe (scan_stringBI 2) 191))
    (.lor (scan_stringNe scan_stringBI0 224) (scan_stringLeK 160 (scan_stringBI 1))))
    (.lor (scan_stringNe scan_stringBI0 237) (scan_stringLe (scan_stringBI 1) 159))
def scan_stringC245 : SExpr := scan_stringLtq scan_stringBI0 245
def scan_stringCUtf8_4 : SExpr :=
  .land (.land (.land (.land (.land (.land (.land (.land (scan_stringCBound 3)
    (scan_stringLeK 128 (scan_stringBI 1))) (scan_stringLe (scan_stringBI 1) 191)) (scan_stringLeK 128 (scan_stringBI 2)))
    (scan_stringLe (scan_stringBI 2) 191)) (scan_stringLeK 128 (scan_stringBI 3))) (scan_stringLe (scan_stringBI 3) 191))
    (.lor (scan_stringNe scan_stringBI0 240) (scan_stringLeK 144 (scan_stringBI 1))))
    (.lor (scan_stringNe scan_stringBI0 244) (scan_stringLe (scan_stringBI 1) 143))
def scan_stringCBad2 : SExpr := scan_stringEq (.var "bad" .u64) 2

def scan_stringIncI (q : Nat) : SStmt :=
  .assign (.var "i" .u64) (.arith .add (.var "i" .u64) (.num q .int) .u64)

def scan_stringSetBad : SStmt :=
  .seq (.assign (.var "bad" .u64) (.num 1 .int)) (.assign (.var "i" .u64) (.num 0 .int))

def scan_stringSetAccept : SStmt :=
  .seq (.assign (.var "bad" .u64) (.num 2 .int)) (scan_stringIncI 1)

def scan_stringBodyLoop : SStmt :=
  .ite scan_stringCQuote scan_stringSetAccept
    (.ite scan_stringCBack
      (.ite (scan_stringCBound 1)
        (.ite scan_stringCSimple (scan_stringIncI 2)
          (.ite scan_stringCU
            (.ite scan_stringCUnicode (scan_stringIncI 6) scan_stringSetBad) scan_stringSetBad)) scan_stringSetBad)
      (.ite scan_stringCControl scan_stringSetBad
        (.ite scan_stringCAscii (scan_stringIncI 1)
          (.ite scan_stringCLow scan_stringSetBad
            (.ite scan_stringC224
              (.ite scan_stringCUtf8_2 (scan_stringIncI 2) scan_stringSetBad)
              (.ite scan_stringC240
                (.ite scan_stringCUtf8_3 (scan_stringIncI 3) scan_stringSetBad)
                (.ite scan_stringC245
                  (.ite scan_stringCUtf8_4 (scan_stringIncI 4) scan_stringSetBad) scan_stringSetBad)))))))

def scan_stringCond : SExpr :=
  .land (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.cmp .eq (.var "bad" .u64) (.num 0 .int))

def scan_stringRest : SStmt :=
  .seq (.ite scan_stringCBad2 (.ret (some (.var "i" .u64))) .skip) (.ret (some (.num 0 .int)))

/-- The loop invariant: index `start + 1 + j` into the string, `bad = 0`, and the
consumed prefix agrees with `scanAhead`. -/
def scan_stringInv (bs : List UInt8) (b o start n : Nat) (m0 : Mem) (j : Nat)
    (env : Env) (m : Mem) : Prop :=
  m = m0 ∧ bs.length = n ∧ start < n ∧ n < 2 ^ 64 ∧ n + 6 < 2 ^ 64 ∧
  (∃ blk, m.blocks b = some blk ∧ o + n ≤ blk.size) ∧
  (Assertion.bytes b o bs).holds m ∧
  env "p" = some (.ptr b o) ∧
  env "start" = some (.int (start : Int)) ∧
  env "n" = some (.int (n : Int)) ∧
  env "i" = some (.int ((start + 1 + j : Nat) : Int)) ∧
  env "bad" = some (.int 0) ∧
  j ≤ (bs.drop (start + 1)).length ∧
  scanAhead (bs.drop (start + 1)) =
    (scanAhead ((bs.drop (start + 1)).drop j)).map (fun k => j + k)

def scan_stringBody : SStmt :=
  .seq (.decl "i" .u64 (.arith .add (.var "start" .u64) (.num 1 .int) .u64))
    (.seq (.decl "bad" .u64 (.num 0 .int)) (.seq (.loop scan_stringCond scan_stringBodyLoop) scan_stringRest))

theorem scan_string_body_eq : bodyOf shippedProgram "scan_string" = scan_stringBody := by
  rfl

theorem scan_string_scanAhead_nil : scanAhead [] = none := rfl

/-! ## Reading the head byte and its successors -/

theorem scan_string_read_head (env : Env) (m : Mem) (bs : List UInt8) (b o n i : Nat)
    (c : UInt8) (blk : Alloc)
    (hp : env "p" = some (.ptr b o)) (hi : env "i" = some (.int (i : Int)))
    (hi64 : i < 2 ^ 64)
    (hblk : m.blocks b = some blk) (hsized : o + n ≤ blk.size) (hlen : bs.length = n)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hin : i < n) (hget : bs.get? i = some c) :
    evalExpr env m scan_stringBI0 = .ok (.int (c.toNat : Int)) := by
  have hcell : m.cell? b (o + i) = some (.byte c) := by
    have h1 := hbytes i (by omega)
    have h2 : bs.get ⟨i, by omega⟩ = c := by
      have hg : bs.get? i = some (bs.get ⟨i, by omega⟩) := List.getElem?_eq_getElem (by omega)
      rw [hg] at hget; exact Option.some.inj hget
    rwa [h2] at h1
  exact scan_string_eval_byte_i0 env m b o i c blk hp hi hi64 hblk (by omega) hcell

theorem scan_string_read_off (env : Env) (m : Mem) (bs : List UInt8) (b o n i k : Nat)
    (c : UInt8) (blk : Alloc)
    (hp : env "p" = some (.ptr b o)) (hi : env "i" = some (.int (i : Int)))
    (hi64 : i < 2 ^ 64) (hk31 : k < 2 ^ 31) (hik : i + k < 2 ^ 64)
    (hblk : m.blocks b = some blk) (hsized : o + n ≤ blk.size) (hlen : bs.length = n)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hin : i + k < n) (hget : bs.get? (i + k) = some c) :
    evalExpr env m (scan_stringBI k) = .ok (.int (c.toNat : Int)) := by
  have hcell : m.cell? b (o + (i + k)) = some (.byte c) := by
    have h1 := hbytes (i + k) (by omega)
    have h2 : bs.get ⟨i + k, by omega⟩ = c := by
      have hg : bs.get? (i + k) = some (bs.get ⟨i + k, by omega⟩) := List.getElem?_eq_getElem (by omega)
      rw [hg] at hget; exact Option.some.inj hget
    rwa [h2] at h1
  exact scan_string_eval_byte_add env m b o i k c blk hp hi hi64 hk31 hik hblk (by omega) hcell

/-! ## Condition evaluation for the emitted expressions -/

theorem scan_string_cond_u8_eq (env : Env) (m : Mem) (e : SExpr) (c : UInt8) (q : Nat)
    (h : evalExpr env m e = .ok (.int (c.toNat : Int))) (hty : e.ty = .u8)
    (hq : q < 2 ^ 31) :
    evalCond env m (scan_stringEq e q) = .ok (decide (c.toNat = q)) :=
  scan_string_cond_of_eval (scan_string_cmp_u8_eq env m e c q h hty hq)

theorem scan_string_cond_u8_ne (env : Env) (m : Mem) (e : SExpr) (c : UInt8) (q : Nat)
    (h : evalExpr env m e = .ok (.int (c.toNat : Int))) (hty : e.ty = .u8)
    (hq : q < 2 ^ 31) :
    evalCond env m (scan_stringNe e q) = .ok (decide (c.toNat ≠ q)) :=
  scan_string_cond_of_eval (scan_string_cmp_u8_ne env m e c q h hty hq)

theorem scan_string_cond_u8_lt (env : Env) (m : Mem) (e : SExpr) (c : UInt8) (q : Nat)
    (h : evalExpr env m e = .ok (.int (c.toNat : Int))) (hty : e.ty = .u8)
    (hq : q < 2 ^ 31) :
    evalCond env m (scan_stringLtq e q) = .ok (decide (c.toNat < q)) :=
  scan_string_cond_of_eval (scan_string_cmp_u8_lt env m e c q h hty hq)

theorem scan_string_cond_u8_le (env : Env) (m : Mem) (e : SExpr) (c : UInt8) (q : Nat)
    (h : evalExpr env m e = .ok (.int (c.toNat : Int))) (hty : e.ty = .u8)
    (hq : q < 2 ^ 31) :
    evalCond env m (scan_stringLe e q) = .ok (decide (c.toNat ≤ q)) :=
  scan_string_cond_of_eval (scan_string_cmp_u8_le env m e c q h hty hq)

theorem scan_string_cond_u8_leK (env : Env) (m : Mem) (e : SExpr) (c : UInt8) (q : Nat)
    (h : evalExpr env m e = .ok (.int (c.toNat : Int))) (hty : e.ty = .u8)
    (hq : q < 2 ^ 31) :
    evalCond env m (scan_stringLeK q e) = .ok (decide (q ≤ c.toNat)) :=
  scan_string_cond_of_eval (scan_string_cmp_le_u8_const env m e c q h hty hq)

theorem scan_string_cmp_u64_eq_const (env : Env) (m : Mem) (a : SExpr) (j q : Nat)
    (ha : evalExpr env m a = .ok (.int (j : Int))) (hty : a.ty = .u64)
    (hj64 : j < 2 ^ 64) (hq : q < 2 ^ 31) :
    evalExpr env m (.cmp .eq a (.num q .int)) =
      .ok (.int (if decide (j = q) then 1 else 0)) := by
  have hb : evalExpr env m (.num q .int) = .ok (.int (q : Int)) := rfl
  have huc : STy.usualConversion a.ty (SExpr.num q .int).ty = some .u64 := by
    rw [hty]; rfl
  have hca : (castVal a.ty .u64 (.int (j : Int))) = .ok (.int (j : Int)) := by
    rw [hty]; exact scan_string_cast_u64_u64_of _ (scan_string_u64 j hj64) (scan_string_norm 64 j hj64)
  have hcb : (castVal (SExpr.num q .int).ty .u64 (.int (q : Int))) = .ok (.int (q : Int)) :=
    scan_string_cast_i32_u64_of _ (scan_string_i32 q hq) (scan_string_norm 64 q (by omega))
  rw [Fragment.frag_evalExpr_cmp huc ha hb, hca, hcb]
  simp only [cmpOpToVal, STy.target]
  rw [scan_string_compare_u64_eq]
  simp [Int.ofNat_inj]

theorem scan_string_cmp_u64_lt_expr (env : Env) (m : Mem) (a b : SExpr) (j k : Nat)
    (ha : evalExpr env m a = .ok (.int (j : Int))) (htya : a.ty = .u64)
    (hb : evalExpr env m b = .ok (.int (k : Int))) (htyb : b.ty = .u64)
    (hj64 : j < 2 ^ 64) (hk64 : k < 2 ^ 64) :
    evalExpr env m (.cmp .lt a b) =
      .ok (.int (if decide (j < k) then 1 else 0)) := by
  have huc : STy.usualConversion a.ty b.ty = some .u64 := by
    rw [htya, htyb]; rfl
  have hca : (castVal a.ty .u64 (.int (j : Int))) = .ok (.int (j : Int)) := by
    rw [htya]; exact scan_string_cast_u64_u64_of _ (scan_string_u64 j hj64) (scan_string_norm 64 j hj64)
  have hcb : (castVal b.ty .u64 (.int (k : Int))) = .ok (.int (k : Int)) := by
    rw [htyb]; exact scan_string_cast_u64_u64_of _ (scan_string_u64 k hk64) (scan_string_norm 64 k hk64)
  rw [Fragment.frag_evalExpr_cmp huc ha hb, hca, hcb]
  simp only [cmpOpToVal, STy.target]
  rw [scan_string_compare_u64_lt _ _ (scan_string_u64 j hj64) (scan_string_u64 k hk64)]
  simp [Int.ofNat_lt]

theorem scan_string_cond_bound (env : Env) (m : Mem) (i n q : Nat)
    (hi : env "i" = some (.int (i : Int))) (hn : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hq31 : q < 2 ^ 31) (hik : i + q < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalCond env m (scan_stringCBound q) = .ok (decide (i + q < n)) := by
  have h1 : evalExpr env m (.arith .add (.var "i" .u64) (.num q .int) .u64) =
      .ok (.int ((i + q : Nat) : Int)) := scan_string_eval_add env m i q hi hi64 hq31 hik
  have h2 : evalExpr env m (.var "n" .u64) = .ok (.int (n : Int)) := by simp [evalExpr, hn]
  exact scan_string_cond_of_eval (scan_string_cmp_u64_lt_expr env m _ _ (i + q) n h1 rfl h2 rfl
    (by omega) hn64)

theorem scan_string_cond_u64_eq (env : Env) (m : Mem) (a : SExpr) (j q : Nat)
    (ha : evalExpr env m a = .ok (.int (j : Int))) (hty : a.ty = .u64)
    (hj64 : j < 2 ^ 64) (hq : q < 2 ^ 31) :
    evalCond env m (.cmp .eq a (.num q .int)) = .ok (decide (j = q)) :=
  scan_string_cond_of_eval (scan_string_cmp_u64_eq_const env m a j q ha hty hj64 hq)

theorem scan_string_cond_bad_zero (env : Env) (m : Mem) (bd : Nat)
    (hbad : env "bad" = some (.int (bd : Int))) (hbd : bd < 2 ^ 64) :
    evalCond env m (.cmp .eq (.var "bad" .u64) (.num 0 .int)) = .ok (decide (bd = 0)) :=
  scan_string_cond_of_eval (scan_string_cmp_bad_zero env m bd hbad hbd)

theorem scan_string_cond_loop (env : Env) (m : Mem) (i n bd : Nat)
    (hi : env "i" = some (.int (i : Int))) (hn : env "n" = some (.int (n : Int)))
    (hbad : env "bad" = some (.int (bd : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) (hbd : bd < 2 ^ 64) :
    evalCond env m scan_stringCond = .ok (decide (i < n) && decide (bd = 0)) := by
  have h1 : evalCond env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (decide (i < n)) := by
    have a : evalExpr env m (.var "i" .u64) = .ok (.int (i : Int)) := by simp [evalExpr, hi]
    have b : evalExpr env m (.var "n" .u64) = .ok (.int (n : Int)) := by simp [evalExpr, hn]
    exact scan_string_cond_of_eval (scan_string_cmp_u64_lt_expr env m _ _ i n a rfl b rfl hi64 hn64)
  have h2 : evalCond env m (.cmp .eq (.var "bad" .u64) (.num 0 .int)) = .ok (decide (bd = 0)) :=
    scan_string_cond_bad_zero env m bd hbad hbd
  exact scan_string_cond_and h1 h2

theorem scan_string_cond_bad2 (env : Env) (m : Mem) (bd : Nat)
    (hbad : env "bad" = some (.int (bd : Int))) (hbd : bd < 2 ^ 64) :
    evalCond env m scan_stringCBad2 = .ok (decide (bd = 2)) := by
  have ha : evalExpr env m (.var "bad" .u64) = .ok (.int (bd : Int)) := by simp [evalExpr, hbad]
  exact scan_string_cond_of_eval (scan_string_cmp_u64_eq_const env m (.var "bad" .u64) bd 2 ha rfl hbd (by decide))

/-! ## The loop body step -/

/-- A successful step re-establishes the invariant after consuming `j' > j` bytes. -/
def scan_stringCont (bs : List UInt8) (b o start n : Nat) (m : Mem) (k : SCont)
    (j : Nat) (env : Env) : Prop :=
  ∃ (nn : Nat) (j' : Nat) (env' : Env),
    SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
        .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ nn
      (.step ⟨env', m, shippedProgram, .u64, scan_stringBodyLoop,
        .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) ∧
    j < j' ∧ scan_stringInv bs b o start n m j' env' m ∧
    j' < (bs.drop (start + 1)).length

/-- The body accepts: the loop exits with `bad = 2` and the tail returns `i`. -/
def scan_stringAccept (bs : List UInt8) (start : Nat) (m : Mem) (k : SCont)
    (j : Nat) (env : Env) : Prop :=
  ∃ (nn : Nat) (env' : Env),
    SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
        .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ nn
      (.step ⟨env', m, shippedProgram, .u64, .ret (some (.var "i" .u64)),
        .seq (.ret (some (.num 0 .int))) k⟩) ∧
    env' "i" = some (.int ((start + 1 + (j + 1) : Nat) : Int)) ∧
    scanAhead (bs.drop (start + 1)) = some (j + 1)

/-- The body refuses: the loop exits with `bad = 1` and the tail returns zero. -/
def scan_stringRefuse (bs : List UInt8) (start : Nat) (m : Mem) (k : SCont)
    (env : Env) : Prop :=
  ∃ (nn : Nat) (env' : Env),
    SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
        .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ nn
      (.step ⟨env', m, shippedProgram, .u64, .ret (some (.num 0 .int)), k⟩) ∧
    scanAhead (bs.drop (start + 1)) = none

/-! ## Step helpers for the arm endings -/

theorem scan_string_tail_accept (m : Mem) (k : SCont) (env : Env)
    (hbad : env "bad" = some (.int 2)) :
    SRunN ⟨env, m, shippedProgram, .u64, scan_stringRest, k⟩ 2
      (.step ⟨env, m, shippedProgram, .u64, .ret (some (.var "i" .u64)),
        .seq (.ret (some (.num 0 .int))) k⟩) := by
  have hc : evalCond env m scan_stringCBad2 = .ok true := by
    have h := scan_string_cond_bad2 env m 2 hbad (by decide)
    simpa using h
  exact SRunN.step (SStep.seqStep)
    (SRunN.step (SStep.iteTrue hc) (SRunN.zero _))

theorem scan_string_tail_refuse (m : Mem) (k : SCont) (env : Env)
    (hbad : env "bad" = some (.int 1)) :
    SRunN ⟨env, m, shippedProgram, .u64, scan_stringRest, k⟩ 3
      (.step ⟨env, m, shippedProgram, .u64, .ret (some (.num 0 .int)), k⟩) := by
  have hc : evalCond env m scan_stringCBad2 = .ok false := by
    have h := scan_string_cond_bad2 env m 1 hbad (by decide)
    simpa using h
  exact SRunN.step (SStep.seqStep)
    (SRunN.step (SStep.iteFalse hc)
      (SRunN.step (SStep.skipStep SResume.seq) (SRunN.zero _)))

/-- Running `bad = 1; i = 0` then leaving the loop and returning zero. -/
theorem scan_string_setBad_run (bs : List UInt8) (start n : Nat) (m : Mem) (k : SCont)
    (env : Env) (hn : env "n" = some (.int (n : Int))) (hn64 : n < 2 ^ 64) :
    ∃ (nn : Nat) (env' : Env),
      SRunN ⟨env, m, shippedProgram, .u64, scan_stringSetBad,
          .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ nn
        (.step ⟨env', m, shippedProgram, .u64, .ret (some (.num 0 .int)), k⟩) := by
  let env2 : Env := Env.update (Env.update env "bad" (.int 1)) "i" (.int 0)
  have hbad1 : env2 "bad" = some (.int 1) := by simp [env2, Env.update]
  have hi0 : env2 "i" = some (.int 0) := by simp [env2, Env.update]
  have hn' : env2 "n" = some (.int (n : Int)) := by simp [env2, Env.update, hn]
  have hcond2 : evalCond env2 m scan_stringCond = .ok false := by
    have h := scan_string_cond_loop env2 m 0 n 1 hi0 hn' hbad1 (by decide) hn64 (by decide)
    simpa using h
  have hb2 : evalCond env2 m scan_stringCBad2 = .ok false := by
    have h := scan_string_cond_bad2 env2 m 1 hbad1 (by decide)
    simpa using h
  refine ⟨6, env2, ?_⟩
  exact SRunN.step (SStep.seqStep)
    (SRunN.step (SStep.assignLocal (v := .int 1) (v' := .int 1) rfl
        (scan_string_cast_i32_u64_of 1 (scan_string_i32 1 (by decide)) (scan_string_norm 64 1 (by decide)))
        SResume.seq)
      (SRunN.step (SStep.assignLocal (v := .int 0) (v' := .int 0) rfl
          (scan_string_cast_i32_u64_of 0 (scan_string_i32 0 (by decide)) (scan_string_norm 64 0 (by decide)))
          (SResume.loopFalse hcond2 SResume.seq))
        (SRunN.step (SStep.seqStep)
          (SRunN.step (SStep.iteFalse hb2)
            (SRunN.step (SStep.skipStep SResume.seq) (SRunN.zero _))))))

/-! ## Decomposing left-nested conjunctions -/

theorem scan_string_and3_true {a b c : Bool} (h : ((a && b) && c) = true) :
    a = true ∧ b = true ∧ c = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, by simpa using h.2⟩

theorem scan_string_and5_true {a b c d e : Bool} (h : (((((a && b) && c) && d) && e)) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem scan_string_and7_true {a b c d e f g : Bool}
    (h : (((((((a && b) && c) && d) && e) && f) && g)) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true ∧ g = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem scan_string_and9_true {a b c d e f g h i : Bool}
    (hconj : (((((((((a && b) && c) && d) && e) && f) && g) && h) && i)) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true ∧
      g = true ∧ h = true ∧ i = true := by
  simp only [Bool.and_eq_true] at hconj
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩, hh⟩, hi⟩ := hconj
  exact ⟨ha, hb, hc, hd, he, hf, hg, hh, hi⟩

/-- Re-establish the invariant after advancing by `q`. -/
theorem scan_string_inv_inc (bs : List UInt8) (b o start n : Nat) (m0 : Mem)
    (j q : Nat) (env : Env) (m : Mem)
    (hI : scan_stringInv bs b o start n m0 j env m)
    (hjqle : j + q ≤ (bs.drop (start + 1)).length)
    (hmap : scanAhead (bs.drop (start + 1)) =
      (scanAhead ((bs.drop (start + 1)).drop (j + q))).map (fun k => (j + q) + k)) :
    scan_stringInv bs b o start n m0 (j + q)
      (Env.update env "i" (.int ((start + 1 + (j + q) : Nat) : Int))) m := by
  obtain ⟨hm, hlen, hstart, hn64, hn66, hblk, hbytes, hp, hstarte, hne, hie, hbade,
    hle, _⟩ := hI
  refine ⟨hm, hlen, hstart, hn64, hn66, hblk, hbytes, ?_, ?_, ?_, ?_, ?_, hjqle, hmap⟩
  · simp [Env.update, hp]
  · simp [Env.update, hstarte]
  · simp [Env.update, hne]
  · simp [Env.update]
  · simp [Env.update, hbade]

/-- The assignment `i = i + q` re-enters the loop body when `i + q < n`. -/
theorem scan_string_inc_cont (bs : List UInt8) (b o start n : Nat) (m0 : Mem) (k : SCont)
    (j q : Nat) (env : Env) (m : Mem)
    (hI : scan_stringInv bs b o start n m0 j env m)
    (hq31 : q < 2 ^ 31) (hk : start + 1 + (j + q) < 2 ^ 64)
    (hik : start + 1 + (j + q) < n)
    (hjqle : j + q ≤ (bs.drop (start + 1)).length)
    (hmap : scanAhead (bs.drop (start + 1)) =
      (scanAhead ((bs.drop (start + 1)).drop (j + q))).map (fun k => (j + q) + k)) :
    ∃ env' : Env,
      SStep ⟨env, m, shippedProgram, .u64, scan_stringIncI q,
          .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩
        (.step ⟨env', m, shippedProgram, .u64, scan_stringBodyLoop,
          .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) ∧
      scan_stringInv bs b o start n m0 (j + q) env' m := by
  obtain ⟨hm, hlen, hstart, hn64, hn66, hblk, hbytes, hp, hstarte, hne, hie, hbade,
    hle, hmap0⟩ := hI
  have hi64 : start + 1 + j < 2 ^ 64 := by omega
  have hev : evalExpr env m (.arith .add (.var "i" .u64) (.num q .int) .u64) =
      .ok (.int (((start + 1 + j) + q : Nat) : Int)) :=
    scan_string_eval_add env m (start + 1 + j) q hie hi64 hq31 (by omega)
  have hev' : evalExpr env m (.arith .add (.var "i" .u64) (.num q .int) .u64) =
      .ok (.int ((start + 1 + (j + q) : Nat) : Int)) := by
    simpa [show ((start + 1 + j) + q : Nat) = (start + 1 + (j + q) : Nat) from by omega] using hev
  have hcast : Val.cast .u64 .u64 (.int ((start + 1 + (j + q) : Nat) : Int)) =
      .ok (.int ((start + 1 + (j + q) : Nat) : Int)) :=
    scan_string_cast_u64_u64_of _ (scan_string_u64 (start + 1 + (j + q)) (by omega))
      (scan_string_norm 64 (start + 1 + (j + q)) (by omega))
  let env' : Env := Env.update env "i" (.int ((start + 1 + (j + q) : Nat) : Int))
  have hbad' : env' "bad" = some (.int 0) := by simp [env', Env.update, hbade]
  have hi' : env' "i" = some (.int ((start + 1 + (j + q) : Nat) : Int)) := by
    simp [env', Env.update]
  have hn' : env' "n" = some (.int (n : Int)) := by simp [env', Env.update, hne]
  have hcond : evalCond env' m scan_stringCond = .ok true := by
    have h := scan_string_cond_loop env' m (start + 1 + (j + q)) n 0 hi' hn' hbad'
      (by omega) hn64 (by decide)
    simpa [hik] using h
  refine ⟨env', SStep.assignLocal (v := .int ((start + 1 + (j + q) : Nat) : Int))
    (v' := .int ((start + 1 + (j + q) : Nat) : Int)) hev' hcast
    (SResume.loopTrue hcond), ?_⟩
  exact scan_string_inv_inc bs b o start n m0 j q env m ⟨hm, hlen, hstart, hn64, hn66, hblk,
    hbytes, hp, hstarte, hne, hie, hbade, hle, hmap0⟩ hjqle hmap

/-- The assignment `i = i + q` leaves the loop when `i + q = n`, and the tail
returns zero. -/
theorem scan_string_inc_exit (bs : List UInt8) (b o start n : Nat) (m0 : Mem) (k : SCont)
    (j q : Nat) (env : Env) (m : Mem)
    (hI : scan_stringInv bs b o start n m0 j env m)
    (hq31 : q < 2 ^ 31) (heq : start + 1 + (j + q) = n) :
    ∃ (nn : Nat) (env' : Env),
      SRunN ⟨env, m, shippedProgram, .u64, scan_stringIncI q,
          .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ nn
        (.step ⟨env', m, shippedProgram, .u64, .ret (some (.num 0 .int)), k⟩) := by
  obtain ⟨hm, hlen, hstart, hn64, hn66, hblk, hbytes, hp, hstarte, hne, hie, hbade,
    hle, hmap0⟩ := hI
  have hi64 : start + 1 + j < 2 ^ 64 := by omega
  have hev : evalExpr env m (.arith .add (.var "i" .u64) (.num q .int) .u64) =
      .ok (.int (((start + 1 + j) + q : Nat) : Int)) :=
    scan_string_eval_add env m (start + 1 + j) q hie hi64 hq31 (by omega)
  have hev' : evalExpr env m (.arith .add (.var "i" .u64) (.num q .int) .u64) =
      .ok (.int ((start + 1 + (j + q) : Nat) : Int)) := by
    simpa [show ((start + 1 + j) + q : Nat) = (start + 1 + (j + q) : Nat) from by omega] using hev
  have hcast : Val.cast .u64 .u64 (.int ((start + 1 + (j + q) : Nat) : Int)) =
      .ok (.int ((start + 1 + (j + q) : Nat) : Int)) :=
    scan_string_cast_u64_u64_of _ (scan_string_u64 (start + 1 + (j + q)) (by omega))
      (scan_string_norm 64 (start + 1 + (j + q)) (by omega))
  let env' : Env := Env.update env "i" (.int ((start + 1 + (j + q) : Nat) : Int))
  have hbad' : env' "bad" = some (.int 0) := by simp [env', Env.update, hbade]
  have hi' : env' "i" = some (.int ((start + 1 + (j + q) : Nat) : Int)) := by
    simp [env', Env.update]
  have hn' : env' "n" = some (.int (n : Int)) := by simp [env', Env.update, hne]
  have hcond : evalCond env' m scan_stringCond = .ok false := by
    have h := scan_string_cond_loop env' m (start + 1 + (j + q)) n 0 hi' hn' hbad'
      (by omega) hn64 (by decide)
    simpa [heq] using h
  have hb2 : evalCond env' m scan_stringCBad2 = .ok false := by
    have h := scan_string_cond_bad2 env' m 0 hbad' (by decide)
    simpa using h
  refine ⟨4, env', ?_⟩
  exact SRunN.step (SStep.assignLocal (v := .int ((start + 1 + (j + q) : Nat) : Int))
      (v' := .int ((start + 1 + (j + q) : Nat) : Int)) hev' hcast
      (SResume.loopFalse hcond SResume.seq))
    (SRunN.step (SStep.seqStep)
      (SRunN.step (SStep.iteFalse hb2)
        (SRunN.step (SStep.skipStep SResume.seq) (SRunN.zero _))))

/-! ## Assembling the three outcomes from partial runs -/

theorem scan_string_refuse_of (bs : List UInt8) (start n : Nat) (m : Mem) (k : SCont)
    (env : Env) (nn0 : Nat)
    (hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
        .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ nn0
      (.step ⟨env, m, shippedProgram, .u64, scan_stringSetBad,
        .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩))
    (hn : env "n" = some (.int (n : Int))) (hn64 : n < 2 ^ 64)
    (hnone : scanAhead (bs.drop (start + 1)) = none) :
    scan_stringRefuse bs start m k env := by
  obtain ⟨nn1, env', hrun1⟩ := scan_string_setBad_run bs start n m k env hn hn64
  exact ⟨_, env', sRunN_append hrun hrun1, hnone⟩

theorem scan_string_cont_of (bs : List UInt8) (b o start n : Nat) (m : Mem) (k : SCont)
    (j q : Nat) (env : Env) (nn0 : Nat) (hqpos : 0 < q)
    (hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
        .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ nn0
      (.step ⟨env, m, shippedProgram, .u64, scan_stringIncI q,
        .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩))
    (hstep : ∃ env' : Env,
      SStep ⟨env, m, shippedProgram, .u64, scan_stringIncI q,
          .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩
        (.step ⟨env', m, shippedProgram, .u64, scan_stringBodyLoop,
          .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) ∧
      scan_stringInv bs b o start n m (j + q) env' m)
    (hjlt : j + q < (bs.drop (start + 1)).length) :
    scan_stringCont bs b o start n m k j env := by
  obtain ⟨env', hstep', hinv⟩ := hstep
  exact ⟨nn0 + 1, j + q, env', sRunN_append hrun (SRunN.step hstep' (SRunN.zero _)),
    by omega, hinv, hjlt⟩

theorem scan_string_exit_of (bs : List UInt8) (b o start n : Nat) (m : Mem) (k : SCont)
    (j q : Nat) (env : Env) (nn0 : Nat) (hq31 : q < 2 ^ 31)
    (hI : scan_stringInv bs b o start n m j env m)
    (hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
        .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ nn0
      (.step ⟨env, m, shippedProgram, .u64, scan_stringIncI q,
        .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩))
    (heq : start + 1 + (j + q) = n)
    (hnone : scanAhead (bs.drop (start + 1)) = none) :
    scan_stringRefuse bs start m k env := by
  obtain ⟨nn1, env', hrun1⟩ :=
    scan_string_inc_exit bs b o start n m k j q env m hI hq31 heq
  exact ⟨_, env', sRunN_append hrun hrun1, hnone⟩

/-! ## Evaluating the compound arm conditions -/

theorem scan_string_cond_and_false_left {env : Env} {m : Mem} {a b : SExpr}
    (ha : evalCond env m a = .ok false) :
    evalCond env m (.land a b) = .ok false := by
  unfold evalCond at ha ⊢
  cases h : evalExpr env m a with
  | error f => simp [h] at ha
  | ok va =>
    have ht : Val.truthy va = .ok false := by simpa [h] using ha
    simp [evalExpr, h, ht]

theorem scan_string_cond_simple (env : Env) (m : Mem) (c : UInt8)
    (h : evalExpr env m (scan_stringBI 1) = .ok (.int (c.toNat : Int)))
    (hty : (scan_stringBI 1).ty = .u8) :
    evalCond env m scan_stringCSimple = .ok (isSimpleEscape c) := by
  have h1 := scan_string_cond_u8_eq env m (scan_stringBI 1) c 34 h hty (by decide)
  have h2 := scan_string_cond_u8_eq env m (scan_stringBI 1) c 92 h hty (by decide)
  have h3 := scan_string_cond_u8_eq env m (scan_stringBI 1) c 47 h hty (by decide)
  have h4 := scan_string_cond_u8_eq env m (scan_stringBI 1) c 98 h hty (by decide)
  have h5 := scan_string_cond_u8_eq env m (scan_stringBI 1) c 102 h hty (by decide)
  have h6 := scan_string_cond_u8_eq env m (scan_stringBI 1) c 110 h hty (by decide)
  have h7 := scan_string_cond_u8_eq env m (scan_stringBI 1) c 114 h hty (by decide)
  have h8 := scan_string_cond_u8_eq env m (scan_stringBI 1) c 116 h hty (by decide)
  have e2 := scan_string_cond_or h1 h2
  have e3 := scan_string_cond_or e2 h3
  have e4 := scan_string_cond_or e3 h4
  have e5 := scan_string_cond_or e4 h5
  have e6 := scan_string_cond_or e5 h6
  have e7 := scan_string_cond_or e6 h7
  have e8 := scan_string_cond_or e7 h8
  simpa [scan_stringCSimple, isSimpleEscape] using e8

theorem scan_string_cond_hex_at (env : Env) (m : Mem) (k : Nat) (c : UInt8)
    (h : evalExpr env m (scan_stringBI k) = .ok (.int (c.toNat : Int)))
    (hty : (scan_stringBI k).ty = .u8) :
    evalCond env m (scan_stringHex (scan_stringBI k)) = .ok (isHexDigit c) := by
  have h1 := scan_string_cond_u8_leK env m (scan_stringBI k) c 48 h hty (by decide)
  have h2 := scan_string_cond_u8_le env m (scan_stringBI k) c 57 h hty (by decide)
  have h3 := scan_string_cond_u8_leK env m (scan_stringBI k) c 65 h hty (by decide)
  have h4 := scan_string_cond_u8_le env m (scan_stringBI k) c 70 h hty (by decide)
  have h5 := scan_string_cond_u8_leK env m (scan_stringBI k) c 97 h hty (by decide)
  have h6 := scan_string_cond_u8_le env m (scan_stringBI k) c 102 h hty (by decide)
  have a := scan_string_cond_and h1 h2
  have b := scan_string_cond_and h3 h4
  have d := scan_string_cond_and h5 h6
  have ab := scan_string_cond_or a b
  have abd := scan_string_cond_or ab d
  simpa [scan_stringHex, isHexDigit] using abd

theorem scan_string_cond_cont_at (env : Env) (m : Mem) (k : Nat) (c : UInt8)
    (h : evalExpr env m (scan_stringBI k) = .ok (.int (c.toNat : Int)))
    (hty : (scan_stringBI k).ty = .u8) :
    evalCond env m (.land (scan_stringLeK 128 (scan_stringBI k)) (scan_stringLe (scan_stringBI k) 191)) = .ok (isCont c) := by
  have h1 := scan_string_cond_u8_leK env m (scan_stringBI k) c 128 h hty (by decide)
  have h2 := scan_string_cond_u8_le env m (scan_stringBI k) c 191 h hty (by decide)
  have a := scan_string_cond_and h1 h2
  simpa [isCont] using a

theorem scan_string_cond_unicode (env : Env) (m : Mem) (i n : Nat) (d1 d2 d3 d4 : UInt8)
    (hi : env "i" = some (.int (i : Int))) (hn : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hik : i + 5 < 2 ^ 64) (hn64 : n < 2 ^ 64)
    (h1 : evalExpr env m (scan_stringBI 2) = .ok (.int (d1.toNat : Int)))
    (h2 : evalExpr env m (scan_stringBI 3) = .ok (.int (d2.toNat : Int)))
    (h3 : evalExpr env m (scan_stringBI 4) = .ok (.int (d3.toNat : Int)))
    (h4 : evalExpr env m (scan_stringBI 5) = .ok (.int (d4.toNat : Int))) :
    evalCond env m scan_stringCUnicode =
      .ok ((((decide (i + 5 < n) && isHexDigit d1) && isHexDigit d2) &&
        isHexDigit d3) && isHexDigit d4) := by
  have hb := scan_string_cond_bound env m i n 5 hi hn hi64 (by decide) hik hn64
  have hq1 := scan_string_cond_hex_at env m 2 d1 h1 rfl
  have hq2 := scan_string_cond_hex_at env m 3 d2 h2 rfl
  have hq3 := scan_string_cond_hex_at env m 4 d3 h3 rfl
  have hq4 := scan_string_cond_hex_at env m 5 d4 h4 rfl
  have a := scan_string_cond_and hb hq1
  have b := scan_string_cond_and a hq2
  have cc := scan_string_cond_and b hq3
  have dd := scan_string_cond_and cc hq4
  simpa [scan_stringCUnicode] using dd

def scan_stringS3a (c c1 : UInt8) : Bool := decide (c.toNat ≠ 224) || decide (160 ≤ c1.toNat)
def scan_stringS3b (c c1 : UInt8) : Bool := decide (c.toNat ≠ 237) || decide (c1.toNat ≤ 159)
def scan_stringS4a (c c1 : UInt8) : Bool := decide (c.toNat ≠ 240) || decide (144 ≤ c1.toNat)
def scan_stringS4b (c c1 : UInt8) : Bool := decide (c.toNat ≠ 244) || decide (c1.toNat ≤ 143)

def scan_stringQ3 (c c1 c2 : UInt8) : Bool := isCont c1 && (isCont c2 && second3Ok c c1)

def scan_stringQ4 (c c1 c2 c3 : UInt8) : Bool := isCont c1 && (isCont c2 && (isCont c3 && second4Ok c c1))

def scan_stringL3 (bnd a1 c1 a2 c2 s3a s3b : Bool) : Bool :=
  ((((((bnd && a1) && c1) && a2) && c2) && s3a) && s3b)

def scan_stringL4 (bnd a1 c1 a2 c2 a3 c3 sa sb : Bool) : Bool :=
  ((((((((bnd && a1) && c1) && a2) && c2) && a3) && c3) && sa) && sb)

def scan_stringB2 (i n : Nat) (c1 : UInt8) : Bool :=
  (decide (i + 1 < n) && decide (128 ≤ c1.toNat)) && decide (c1.toNat ≤ 191)

def scan_stringB3 (i n : Nat) (c c1 c2 : UInt8) : Bool :=
  scan_stringL3 (decide (i + 2 < n)) (decide (128 ≤ c1.toNat)) (decide (c1.toNat ≤ 191))
    (decide (128 ≤ c2.toNat)) (decide (c2.toNat ≤ 191))
    (decide (c.toNat ≠ 224) || decide (160 ≤ c1.toNat))
    (decide (c.toNat ≠ 237) || decide (c1.toNat ≤ 159))

def scan_stringB4 (i n : Nat) (c c1 c2 c3 : UInt8) : Bool :=
  scan_stringL4 (decide (i + 3 < n)) (decide (128 ≤ c1.toNat)) (decide (c1.toNat ≤ 191))
    (decide (128 ≤ c2.toNat)) (decide (c2.toNat ≤ 191)) (decide (128 ≤ c3.toNat))
    (decide (c3.toNat ≤ 191))
    (decide (c.toNat ≠ 240) || decide (144 ≤ c1.toNat))
    (decide (c.toNat ≠ 244) || decide (c1.toNat ≤ 143))

theorem scan_string_cond_utf8_2 (env : Env) (m : Mem) (i n : Nat) (c1 : UInt8)
    (hi : env "i" = some (.int (i : Int))) (hn : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hik : i + 1 < 2 ^ 64) (hn64 : n < 2 ^ 64)
    (h1 : evalExpr env m (scan_stringBI 1) = .ok (.int (c1.toNat : Int))) :
    evalCond env m scan_stringCUtf8_2 = .ok (scan_stringB2 i n c1) := by
  have hb := scan_string_cond_bound env m i n 1 hi hn hi64 (by decide) hik hn64
  have h1a := scan_string_cond_u8_leK env m (scan_stringBI 1) c1 128 h1 rfl (by decide)
  have h1b := scan_string_cond_u8_le env m (scan_stringBI 1) c1 191 h1 rfl (by decide)
  have a := scan_string_cond_and hb h1a
  have b := scan_string_cond_and a h1b
  simpa [scan_stringCUtf8_2, scan_stringB2] using b

theorem scan_string_conj4_assoc (a b c d : Bool) :
    (((a && b) && c) && d) = (a && (b && (c && d))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem scan_string_conj6_assoc (a b c d e f : Bool) :
    (((((a && b) && c) && d) && e) && f) = ((a && b) && ((c && d) && (e && f))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem scan_string_conj8_assoc (a b c d e f g hh : Bool) :
    (((((((a && b) && c) && d) && e) && f) && g) && hh) =
      ((a && b) && ((c && d) && ((e && f) && (g && hh)))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> cases hh <;> rfl

theorem scan_string_conj4_false {a b c d : Bool} (hconj : (((a && b) && c) && d) = false) :
    (a && (b && (c && d))) = false := by
  rw [scan_string_conj4_assoc a b c d] at hconj
  exact hconj

theorem scan_string_conj6_false {a b c d e f : Bool}
    (hconj : ((((((a && b) && c) && d) && e) && f)) = false) :
    ((a && b) && ((c && d) && (e && f))) = false := by
  rw [scan_string_conj6_assoc a b c d e f] at hconj
  exact hconj

theorem scan_string_conj8_false {a b c d e f g hh : Bool}
    (hconj : ((((((((a && b) && c) && d) && e) && f) && g) && hh)) = false) :
    ((a && b) && ((c && d) && ((e && f) && (g && hh)))) = false := by
  rw [scan_string_conj8_assoc a b c d e f g hh] at hconj
  exact hconj

theorem scan_string_cond_second3a (env : Env) (m : Mem) (c c1 : UInt8)
    (h : evalExpr env m scan_stringBI0 = .ok (.int (c.toNat : Int)))
    (h1 : evalExpr env m (scan_stringBI 1) = .ok (.int (c1.toNat : Int))) :
    evalCond env m (.lor (scan_stringNe scan_stringBI0 224) (scan_stringLeK 160 (scan_stringBI 1))) =
      .ok (decide (c.toNat ≠ 224) || decide (160 ≤ c1.toNat)) :=
  scan_string_cond_or (scan_string_cond_u8_ne env m scan_stringBI0 c 224 h rfl (by decide))
    (scan_string_cond_u8_leK env m (scan_stringBI 1) c1 160 h1 rfl (by decide))

theorem scan_string_cond_second3b (env : Env) (m : Mem) (c c1 : UInt8)
    (h : evalExpr env m scan_stringBI0 = .ok (.int (c.toNat : Int)))
    (h1 : evalExpr env m (scan_stringBI 1) = .ok (.int (c1.toNat : Int))) :
    evalCond env m (.lor (scan_stringNe scan_stringBI0 237) (scan_stringLe (scan_stringBI 1) 159)) =
      .ok (decide (c.toNat ≠ 237) || decide (c1.toNat ≤ 159)) :=
  scan_string_cond_or (scan_string_cond_u8_ne env m scan_stringBI0 c 237 h rfl (by decide))
    (scan_string_cond_u8_le env m (scan_stringBI 1) c1 159 h1 rfl (by decide))

theorem scan_string_cond_second4a (env : Env) (m : Mem) (c c1 : UInt8)
    (h : evalExpr env m scan_stringBI0 = .ok (.int (c.toNat : Int)))
    (h1 : evalExpr env m (scan_stringBI 1) = .ok (.int (c1.toNat : Int))) :
    evalCond env m (.lor (scan_stringNe scan_stringBI0 240) (scan_stringLeK 144 (scan_stringBI 1))) =
      .ok (decide (c.toNat ≠ 240) || decide (144 ≤ c1.toNat)) :=
  scan_string_cond_or (scan_string_cond_u8_ne env m scan_stringBI0 c 240 h rfl (by decide))
    (scan_string_cond_u8_leK env m (scan_stringBI 1) c1 144 h1 rfl (by decide))

theorem scan_string_cond_second4b (env : Env) (m : Mem) (c c1 : UInt8)
    (h : evalExpr env m scan_stringBI0 = .ok (.int (c.toNat : Int)))
    (h1 : evalExpr env m (scan_stringBI 1) = .ok (.int (c1.toNat : Int))) :
    evalCond env m (.lor (scan_stringNe scan_stringBI0 244) (scan_stringLe (scan_stringBI 1) 143)) =
      .ok (decide (c.toNat ≠ 244) || decide (c1.toNat ≤ 143)) :=
  scan_string_cond_or (scan_string_cond_u8_ne env m scan_stringBI0 c 244 h rfl (by decide))
    (scan_string_cond_u8_le env m (scan_stringBI 1) c1 143 h1 rfl (by decide))

theorem scan_string_cond_utf8_3 (env : Env) (m : Mem) (i n : Nat) (c c1 c2 : UInt8)
    (hi : env "i" = some (.int (i : Int))) (hn : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hik : i + 2 < 2 ^ 64) (hn64 : n < 2 ^ 64)
    (h0 : evalExpr env m scan_stringBI0 = .ok (.int (c.toNat : Int)))
    (h1 : evalExpr env m (scan_stringBI 1) = .ok (.int (c1.toNat : Int)))
    (h2 : evalExpr env m (scan_stringBI 2) = .ok (.int (c2.toNat : Int))) :
    evalCond env m scan_stringCUtf8_3 = .ok (scan_stringB3 i n c c1 c2) := by
  have hb := scan_string_cond_bound env m i n 2 hi hn hi64 (by decide) hik hn64
  have hc1a := scan_string_cond_u8_leK env m (scan_stringBI 1) c1 128 h1 rfl (by decide)
  have hc1b := scan_string_cond_u8_le env m (scan_stringBI 1) c1 191 h1 rfl (by decide)
  have hc2a := scan_string_cond_u8_leK env m (scan_stringBI 2) c2 128 h2 rfl (by decide)
  have hc2b := scan_string_cond_u8_le env m (scan_stringBI 2) c2 191 h2 rfl (by decide)
  have hs3a := scan_string_cond_second3a env m c c1 h0 h1
  have hs3b := scan_string_cond_second3b env m c c1 h0 h1
  have a := scan_string_cond_and hb hc1a
  have b := scan_string_cond_and a hc1b
  have cc := scan_string_cond_and b hc2a
  have dd := scan_string_cond_and cc hc2b
  have ee := scan_string_cond_and dd hs3a
  have ff := scan_string_cond_and ee hs3b
  simpa [scan_stringCUtf8_3, scan_stringB3, scan_stringL3] using ff

theorem scan_string_cond_utf8_4 (env : Env) (m : Mem) (i n : Nat) (c c1 c2 c3 : UInt8)
    (hi : env "i" = some (.int (i : Int))) (hn : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hik : i + 3 < 2 ^ 64) (hn64 : n < 2 ^ 64)
    (h0 : evalExpr env m scan_stringBI0 = .ok (.int (c.toNat : Int)))
    (h1 : evalExpr env m (scan_stringBI 1) = .ok (.int (c1.toNat : Int)))
    (h2 : evalExpr env m (scan_stringBI 2) = .ok (.int (c2.toNat : Int)))
    (h3 : evalExpr env m (scan_stringBI 3) = .ok (.int (c3.toNat : Int))) :
    evalCond env m scan_stringCUtf8_4 = .ok (scan_stringB4 i n c c1 c2 c3) := by
  have hb := scan_string_cond_bound env m i n 3 hi hn hi64 (by decide) hik hn64
  have hc1a := scan_string_cond_u8_leK env m (scan_stringBI 1) c1 128 h1 rfl (by decide)
  have hc1b := scan_string_cond_u8_le env m (scan_stringBI 1) c1 191 h1 rfl (by decide)
  have hc2a := scan_string_cond_u8_leK env m (scan_stringBI 2) c2 128 h2 rfl (by decide)
  have hc2b := scan_string_cond_u8_le env m (scan_stringBI 2) c2 191 h2 rfl (by decide)
  have hc3a := scan_string_cond_u8_leK env m (scan_stringBI 3) c3 128 h3 rfl (by decide)
  have hc3b := scan_string_cond_u8_le env m (scan_stringBI 3) c3 191 h3 rfl (by decide)
  have hsa := scan_string_cond_second4a env m c c1 h0 h1
  have hsb := scan_string_cond_second4b env m c c1 h0 h1
  have a := scan_string_cond_and hb hc1a
  have b := scan_string_cond_and a hc1b
  have cc := scan_string_cond_and b hc2a
  have dd := scan_string_cond_and cc hc2b
  have ee := scan_string_cond_and dd hc3a
  have ff := scan_string_cond_and ee hc3b
  have gg := scan_string_cond_and ff hsa
  have hh2 := scan_string_cond_and gg hsb
  simpa [scan_stringCUtf8_4, scan_stringB4, scan_stringL4] using hh2

/-! ## The loop body runs -/

set_option maxHeartbeats 2000000

theorem scan_string_body_step (bs : List UInt8) (b o start n : Nat) (m : Mem) (k : SCont)
    (j : Nat) (env : Env)
    (hI : scan_stringInv bs b o start n m j env m)
    (hj : j < (bs.drop (start + 1)).length) :
    scan_stringCont bs b o start n m k j env ∨ scan_stringAccept bs start m k j env ∨
      scan_stringRefuse bs start m k env := by
  obtain ⟨hm, hlen, hstart, hn64, hn66, hblk0, hbytes, hp, hstarte, hne, hie, hbade, hle, hmap⟩ := hI
  obtain ⟨blk, hblk, hsized⟩ := hblk0
  let i : Nat := start + 1 + j
  have hie' : env "i" = some (.int (i : Int)) := hie
  have htlen : (bs.drop (start + 1)).length = n - (start + 1) := by
    rw [List.length_drop, hlen]
  have hin : i < n := by have := hj; rw [htlen] at this; omega
  have hi64 : i < 2 ^ 64 := by omega
  have hi6 : i + 6 < 2 ^ 64 := by omega
  have hj1 : j + 1 ≤ (bs.drop (start + 1)).length := by omega
  let c := (bs.drop (start + 1)).get ⟨j, hj⟩
  have hcons : (bs.drop (start + 1)).drop j =
      c :: (bs.drop (start + 1)).drop (j + 1) :=
    List.drop_eq_getElem_cons hj
  have hmap0 : scanAhead (bs.drop (start + 1)) =
      (scanAhead (c :: (bs.drop (start + 1)).drop (j + 1))).map (fun k => j + k) := by
    have h := hmap
    rw [hcons] at h
    exact h
  have hbs_c : bs.get? i = some c := by
    have h1 : (bs.drop (start + 1)).get? j = some c :=
      List.getElem?_eq_getElem hj
    have h2 : (bs.drop (start + 1)).get? j = bs.get? i :=
      List.getElem?_drop (xs := bs) (i := start + 1) (j := j)
    rw [h2] at h1
    exact h1
  have hrhead : evalExpr env m scan_stringBI0 = .ok (.int (c.toNat : Int)) :=
    scan_string_read_head env m bs b o n i c blk hp hie' hi64 hblk hsized hlen hbytes hin hbs_c
  have hqEv : evalCond env m scan_stringCQuote = .ok (decide (c.toNat = 34)) :=
    scan_string_cond_u8_eq env m scan_stringBI0 c 34 hrhead rfl (by decide)
  cases hq : decide (c.toNat = 34) with
  | true =>
      -- accepted string: `bad = 2`, `i = i + 1`, then return `i`
      have hqT : evalCond env m scan_stringCQuote = .ok true := by simpa [hq] using hqEv
      have hqs : isQuote c = true := by simpa [isQuote, hq]
      have hev : evalExpr env m (.arith .add (.var "i" .u64) (.num 1 .int) .u64) =
          .ok (.int ((i + 1 : Nat) : Int)) := scan_string_eval_add env m i 1 hie' hi64 (by decide) (by omega)
      have hcast : Val.cast .u64 .u64 (.int ((i + 1 : Nat) : Int)) =
          .ok (.int ((i + 1 : Nat) : Int)) :=
        scan_string_cast_u64_u64_of _ (scan_string_u64 (i + 1) (by omega)) (scan_string_norm 64 (i + 1) (by omega))
      let envA : Env := Env.update (Env.update env "bad" (.int 2)) "i" (.int ((i + 1 : Nat) : Int))
      have hbadA : envA "bad" = some (.int 2) := by simp [envA, Env.update]
      have hiA : envA "i" = some (.int ((start + 1 + (j + 1) : Nat) : Int)) := by
        have hcastI : ((i + 1 : Nat) : Int) = ((start + 1 + (j + 1) : Nat) : Int) := rfl
        simp [envA, Env.update, hcastI]
      have hnA : envA "n" = some (.int (n : Int)) := by simp [envA, Env.update, hne]
      have hcondA : evalCond envA m scan_stringCond = .ok false := by
        have h := scan_string_cond_loop envA m (i + 1) n 2 hiA hnA hbadA (by omega) hn64 (by decide)
        simpa using h
      have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
            .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 4
          (.step ⟨envA, m, shippedProgram, .u64, scan_stringRest, k⟩) :=
        SRunN.step (SStep.iteTrue hqT)
          (SRunN.step (SStep.seqStep)
            (SRunN.step
              (SStep.assignLocal (v := .int 2) (v' := .int 2) rfl
                (scan_string_cast_i32_u64_of 2 (scan_string_i32 2 (by decide)) (scan_string_norm 64 2 (by decide)))
                SResume.seq)
              (SRunN.step
                (SStep.assignLocal (v := .int ((i + 1 : Nat) : Int)) (v' := .int ((i + 1 : Nat) : Int))
                  hev hcast (SResume.loopFalse hcondA SResume.seq))
                (SRunN.zero _))))
      have hsome : scanAhead (bs.drop (start + 1)) = some (j + 1) := by
        have h := hmap0
        rw [scanAhead_quote c ((bs.drop (start + 1)).drop (j + 1)) hqs] at h
        simpa using h
      refine Or.inr (Or.inl ⟨6, envA, ?_, hiA, hsome⟩)
      exact sRunN_append hrun (scan_string_tail_accept m k envA hbadA)
  | false =>
      have hqF : evalCond env m scan_stringCQuote = .ok false := by simpa [hq] using hqEv
      have hqs : isQuote c = false := by simpa [isQuote, hq]
      have hbEv : evalCond env m scan_stringCBack = .ok (decide (c.toNat = 92)) :=
        scan_string_cond_u8_eq env m scan_stringBI0 c 92 hrhead rfl (by decide)
      cases hbk : decide (c.toNat = 92) with
      | true =>
          have hbkT : evalCond env m scan_stringCBack = .ok true := by simpa [hbk] using hbEv
          have hbs : isBackslash c = true := by simpa [isBackslash, hbk]
          have hbev : evalCond env m (scan_stringCBound 1) = .ok (decide (i + 1 < n)) :=
            scan_string_cond_bound env m i n 1 hie' hne hi64 (by decide) (by omega) hn64
          cases hb1 : decide (i + 1 < n) with
          | false =>
              have hb1F : evalCond env m (scan_stringCBound 1) = .ok false := by simpa [hb1] using hbev
              have hrest0 : (bs.drop (start + 1)).drop (j + 1) = [] := by
                apply List.drop_eq_nil_of_le
                rw [htlen]
                have := of_decide_eq_false hb1
                omega
              have harm : scanAhead (c :: (bs.drop (start + 1)).drop (j + 1)) = none := by
                rw [hrest0]
                exact scanAhead_escape_end c hqs hbs
              have hnone : scanAhead (bs.drop (start + 1)) = none := by
                have h := hmap0; rw [harm] at h; simpa using h
              have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                    .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 3
                  (.step ⟨env, m, shippedProgram, .u64, scan_stringSetBad,
                    .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                SRunN.step (SStep.iteFalse hqF)
                  (SRunN.step (SStep.iteTrue hbkT)
                    (SRunN.step (SStep.iteFalse hb1F) (SRunN.zero _)))
              exact Or.inr (Or.inr (scan_string_refuse_of bs start n m k env 3 hrun hne hn64 hnone))
          | true =>
              have hb1T : evalCond env m (scan_stringCBound 1) = .ok true := by simpa [hb1] using hbev
              have hlt1 : i + 1 < n := of_decide_eq_true hb1
              have hj2 : j + 1 < (bs.drop (start + 1)).length := by rw [htlen]; omega
              let e1 := (bs.drop (start + 1)).get ⟨j + 1, hj2⟩
              have hcons1 : (bs.drop (start + 1)).drop (j + 1) =
                  e1 :: (bs.drop (start + 1)).drop (j + 2) :=
                List.drop_eq_getElem_cons hj2
              have hmap1 : scanAhead (bs.drop (start + 1)) =
                  (scanAhead (c :: e1 :: (bs.drop (start + 1)).drop (j + 2))).map
                    (fun k => j + k) := by
                have h := hmap0
                rw [hcons1] at h
                exact h
              have hbs_e1 : bs.get? (i + 1) = some e1 := by
                have h1 : (bs.drop (start + 1)).get? (j + 1) = some e1 :=
                  List.getElem?_eq_getElem hj2
                have h2 : (bs.drop (start + 1)).get? (j + 1) = bs.get? (i + 1) :=
                  List.getElem?_drop (xs := bs) (i := start + 1) (j := j + 1)
                rw [h2] at h1; exact h1
              have hre1 : evalExpr env m (scan_stringBI 1) = .ok (.int (e1.toNat : Int)) :=
                scan_string_read_off env m bs b o n i 1 e1 blk hp hie' hi64 (by decide) (by omega)
                  hblk hsized hlen hbytes (by omega) hbs_e1
              have hsimple := scan_string_cond_simple env m e1 hre1 rfl
              cases hs : isSimpleEscape e1 with
              | true =>
                  have hsT : evalCond env m scan_stringCSimple = .ok true := by simpa [hs] using hsimple
                  have hmapnew : scanAhead (bs.drop (start + 1)) =
                      (scanAhead ((bs.drop (start + 1)).drop (j + 2))).map
                        (fun k => (j + 2) + k) := by
                    have h := hmap1
                    rw [scanAhead_escape_simple c e1 ((bs.drop (start + 1)).drop (j + 2)) hqs hbs hs,
                      Sealean.Examples.Option.map_add_comp] at h
                    simpa using h
                  have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
            .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 4
                      (.step ⟨env, m, shippedProgram, .u64, scan_stringIncI 2,
                        .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                    SRunN.step (SStep.iteFalse hqF)
                      (SRunN.step (SStep.iteTrue hbkT)
                        (SRunN.step (SStep.iteTrue hb1T)
                          (SRunN.step (SStep.iteTrue hsT) (SRunN.zero _))))
                  by_cases hik2 : i + 2 < n
                  · have hstep := scan_string_inc_cont bs b o start n m k j 2 env m
                      ⟨rfl, hlen, hstart, hn64, hn66, ⟨blk, hblk, hsized⟩, hbytes, hp,
                        hstarte, hne, hie, hbade, hle, hmap⟩
                      (by decide) (by omega) hik2 (by omega) hmapnew
                    exact Or.inl (scan_string_cont_of bs b o start n m k j 2 env 4 (by decide) hrun hstep (by rw [htlen]; omega))
                  · have heq : start + 1 + (j + 2) = n := by omega
                    have hnone : scanAhead (bs.drop (start + 1)) = none := by
                      have hd : (bs.drop (start + 1)).drop (j + 2) = [] := by
                        apply List.drop_eq_nil_of_le; rw [htlen]; omega
                      have h := hmapnew; rw [hd] at h
                      simpa [scan_string_scanAhead_nil] using h
                    exact Or.inr (Or.inr (scan_string_exit_of bs b o start n m k j 2 env 4 (by decide)
                      ⟨rfl, hlen, hstart, hn64, hn66, ⟨blk, hblk, hsized⟩, hbytes, hp,
                        hstarte, hne, hie, hbade, hle, hmap⟩ hrun heq hnone))
              | false =>
                  have hsF : evalCond env m scan_stringCSimple = .ok false := by simpa [hs] using hsimple
                  have huev : evalCond env m scan_stringCU = .ok (decide (e1.toNat = 117)) :=
                    scan_string_cond_u8_eq env m (scan_stringBI 1) e1 117 hre1 rfl (by decide)
                  cases hu : decide (e1.toNat = 117) with
                  | false =>
                      have huF : evalCond env m scan_stringCU = .ok false := by simpa [hu] using huev
                      have harm : scanAhead (c :: e1 :: (bs.drop (start + 1)).drop (j + 2)) = none :=
                        scanAhead_escape_bad c e1 ((bs.drop (start + 1)).drop (j + 2)) hqs hbs hs hu
                      have hnone : scanAhead (bs.drop (start + 1)) = none := by
                        have h := hmap1; rw [harm] at h; simpa using h
                      have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                            .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 5
                          (.step ⟨env, m, shippedProgram, .u64, scan_stringSetBad,
                            .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                        SRunN.step (SStep.iteFalse hqF)
                          (SRunN.step (SStep.iteTrue hbkT)
                            (SRunN.step (SStep.iteTrue hb1T)
                              (SRunN.step (SStep.iteFalse hsF)
                                (SRunN.step (SStep.iteFalse huF) (SRunN.zero _)))))
                      exact Or.inr (Or.inr (scan_string_refuse_of bs start n m k env 5 hrun hne hn64 hnone))
                  | true =>
                      have huT : evalCond env m scan_stringCU = .ok true := by simpa [hu] using huev
                      by_cases hb5 : decide (i + 5 < n)
                      · have hb5T : decide (i + 5 < n) = true := hb5
                        have hlt5 : i + 5 < n := of_decide_eq_true hb5T
                        have hj3 : j + 2 < (bs.drop (start + 1)).length := by rw [htlen]; omega
                        have hj4 : j + 3 < (bs.drop (start + 1)).length := by rw [htlen]; omega
                        have hj5 : j + 4 < (bs.drop (start + 1)).length := by rw [htlen]; omega
                        have hj6 : j + 5 < (bs.drop (start + 1)).length := by rw [htlen]; omega
                        let d1 := (bs.drop (start + 1)).get ⟨j + 2, hj3⟩
                        let d2 := (bs.drop (start + 1)).get ⟨j + 3, hj4⟩
                        let d3 := (bs.drop (start + 1)).get ⟨j + 4, hj5⟩
                        let d4 := (bs.drop (start + 1)).get ⟨j + 5, hj6⟩
                        have hd1g : bs.get? (i + 2) = some d1 := by
                          have h1 : (bs.drop (start + 1)).get? (j + 2) = some d1 :=
                            List.getElem?_eq_getElem hj3
                          have h2 : (bs.drop (start + 1)).get? (j + 2) = bs.get? (i + 2) :=
                            List.getElem?_drop (xs := bs) (i := start + 1) (j := j + 2)
                          rw [h2] at h1; exact h1
                        have hd2g : bs.get? (i + 3) = some d2 := by
                          have h1 : (bs.drop (start + 1)).get? (j + 3) = some d2 :=
                            List.getElem?_eq_getElem hj4
                          have h2 : (bs.drop (start + 1)).get? (j + 3) = bs.get? (i + 3) :=
                            List.getElem?_drop (xs := bs) (i := start + 1) (j := j + 3)
                          rw [h2] at h1; exact h1
                        have hd3g : bs.get? (i + 4) = some d3 := by
                          have h1 : (bs.drop (start + 1)).get? (j + 4) = some d3 :=
                            List.getElem?_eq_getElem hj5
                          have h2 : (bs.drop (start + 1)).get? (j + 4) = bs.get? (i + 4) :=
                            List.getElem?_drop (xs := bs) (i := start + 1) (j := j + 4)
                          rw [h2] at h1; exact h1
                        have hd4g : bs.get? (i + 5) = some d4 := by
                          have h1 : (bs.drop (start + 1)).get? (j + 5) = some d4 :=
                            List.getElem?_eq_getElem hj6
                          have h2 : (bs.drop (start + 1)).get? (j + 5) = bs.get? (i + 5) :=
                            List.getElem?_drop (xs := bs) (i := start + 1) (j := j + 5)
                          rw [h2] at h1; exact h1
                        have hr1 : evalExpr env m (scan_stringBI 2) = .ok (.int (d1.toNat : Int)) :=
                          scan_string_read_off env m bs b o n i 2 d1 blk hp hie' hi64 (by decide)
                            (by omega) hblk hsized hlen hbytes (by omega) hd1g
                        have hr2 : evalExpr env m (scan_stringBI 3) = .ok (.int (d2.toNat : Int)) :=
                          scan_string_read_off env m bs b o n i 3 d2 blk hp hie' hi64 (by decide)
                            (by omega) hblk hsized hlen hbytes (by omega) hd2g
                        have hr3 : evalExpr env m (scan_stringBI 4) = .ok (.int (d3.toNat : Int)) :=
                          scan_string_read_off env m bs b o n i 4 d3 blk hp hie' hi64 (by decide)
                            (by omega) hblk hsized hlen hbytes (by omega) hd3g
                        have hr4 : evalExpr env m (scan_stringBI 5) = .ok (.int (d4.toNat : Int)) :=
                          scan_string_read_off env m bs b o n i 5 d4 blk hp hie' hi64 (by decide)
                            (by omega) hblk hsized hlen hbytes (by omega) hd4g
                        have hU := scan_string_cond_unicode env m i n d1 d2 d3 d4 hie' hne hi64
                          (by omega) hn64 hr1 hr2 hr3 hr4
                        have hdrop4 : (bs.drop (start + 1)).drop (j + 2) =
                            d1 :: d2 :: d3 :: d4 :: (bs.drop (start + 1)).drop (j + 6) := by
                          rw [show (bs.drop (start + 1)).drop (j + 2) =
                              d1 :: (bs.drop (start + 1)).drop (j + 3) from
                            List.drop_eq_getElem_cons hj3]
                          rw [show (bs.drop (start + 1)).drop (j + 3) =
                              d2 :: (bs.drop (start + 1)).drop (j + 4) from
                            List.drop_eq_getElem_cons hj4]
                          rw [show (bs.drop (start + 1)).drop (j + 4) =
                              d3 :: (bs.drop (start + 1)).drop (j + 5) from
                            List.drop_eq_getElem_cons hj5]
                          rw [show (bs.drop (start + 1)).drop (j + 5) =
                              d4 :: (bs.drop (start + 1)).drop (j + 6) from
                            List.drop_eq_getElem_cons hj6]
                        cases hUv : ((((decide (i + 5 < n) && isHexDigit d1) && isHexDigit d2) &&
                            isHexDigit d3) && isHexDigit d4) with
                        | true =>
                            obtain ⟨hb5t, hd1t, hd2t, hd3t, hd4t⟩ := scan_string_and5_true hUv
                            have hUT : evalCond env m scan_stringCUnicode = .ok true := by
                              simpa [hUv] using hU
                            have hmap2 : scanAhead (bs.drop (start + 1)) =
                                (scanAhead ((bs.drop (start + 1)).drop (j + 6))).map
                                  (fun k => (j + 6) + k) := by
                              have h := hmap1
                              rw [hdrop4, scanAhead_unicode c e1 d1 d2 d3 d4
                                ((bs.drop (start + 1)).drop (j + 6)) hqs hbs hu hd1t hd2t hd3t hd4t,
                                Sealean.Examples.Option.map_add_comp] at h
                              simpa using h
                            have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                                  .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 6
                                (.step ⟨env, m, shippedProgram, .u64, scan_stringIncI 6,
                                  .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                              SRunN.step (SStep.iteFalse hqF)
                                (SRunN.step (SStep.iteTrue hbkT)
                                  (SRunN.step (SStep.iteTrue hb1T)
                                    (SRunN.step (SStep.iteFalse hsF)
                                      (SRunN.step (SStep.iteTrue huT)
                                        (SRunN.step (SStep.iteTrue hUT) (SRunN.zero _))))))
                            by_cases hik6 : i + 6 < n
                            · have hstep := scan_string_inc_cont bs b o start n m k j 6 env m
                                ⟨rfl, hlen, hstart, hn64, hn66, ⟨blk, hblk, hsized⟩, hbytes, hp,
                                  hstarte, hne, hie, hbade, hle, hmap⟩
                                (by decide) (by omega) hik6 (by omega) hmap2
                              exact Or.inl (scan_string_cont_of bs b o start n m k j 6 env 6 (by decide) hrun hstep (by rw [htlen]; omega))
                            · have heq : start + 1 + (j + 6) = n := by omega
                              have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                have hd : (bs.drop (start + 1)).drop (j + 6) = [] := by
                                  apply List.drop_eq_nil_of_le; rw [htlen]; omega
                                have h := hmap2; rw [hd] at h
                                simpa [scan_string_scanAhead_nil] using h
                              exact Or.inr (Or.inr (scan_string_exit_of bs b o start n m k j 6 env 6 (by decide)
                                ⟨rfl, hlen, hstart, hn64, hn66, ⟨blk, hblk, hsized⟩, hbytes, hp,
                                  hstarte, hne, hie, hbade, hle, hmap⟩ hrun heq hnone))
                        | false =>
                            have hleft : (((isHexDigit d1 && isHexDigit d2) && isHexDigit d3) &&
                                isHexDigit d4) = false := by
                              simpa [hb5T] using hUv
                            have hQ : (isHexDigit d1 && (isHexDigit d2 && (isHexDigit d3 &&
                                isHexDigit d4))) = false := scan_string_conj4_false hleft
                            have hcondF : evalCond env m scan_stringCUnicode = .ok false := by
                              simpa [hUv] using hU
                            have harm : scanAhead (c :: e1 :: d1 :: d2 :: d3 :: d4 ::
                                (bs.drop (start + 1)).drop (j + 6)) = none :=
                              scanAhead_unicode_bad c e1 d1 d2 d3 d4
                                ((bs.drop (start + 1)).drop (j + 6)) hqs hbs hu hQ
                            have hnone : scanAhead (bs.drop (start + 1)) = none := by
                              have h := hmap1; rw [hdrop4, harm] at h; simpa using h
                            have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                                  .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 6
                                (.step ⟨env, m, shippedProgram, .u64, scan_stringSetBad,
                                  .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                              SRunN.step (SStep.iteFalse hqF)
                                (SRunN.step (SStep.iteTrue hbkT)
                                  (SRunN.step (SStep.iteTrue hb1T)
                                    (SRunN.step (SStep.iteFalse hsF)
                                      (SRunN.step (SStep.iteTrue huT)
                                        (SRunN.step (SStep.iteFalse hcondF) (SRunN.zero _))))))
                            exact Or.inr (Or.inr (scan_string_refuse_of bs start n m k env 6 hrun hne hn64 hnone))

                      · have hb5f : decide (i + 5 < n) = false := by simpa using hb5
                        have hb5ev : evalCond env m (scan_stringCBound 5) = .ok (decide (i + 5 < n)) :=
                          scan_string_cond_bound env m i n 5 hie' hne hi64 (by decide) (by omega) hn64
                        have hb5F : evalCond env m (scan_stringCBound 5) = .ok false := by
                          simpa [hb5f] using hb5ev
                        have hcondF : evalCond env m scan_stringCUnicode = .ok false := by
                          have a : evalCond env m (.land (scan_stringCBound 5) (scan_stringHex (scan_stringBI 2))) = .ok false :=
                            scan_string_cond_and_false_left hb5F
                          have bb : evalCond env m (.land (.land (scan_stringCBound 5) (scan_stringHex (scan_stringBI 2))) (scan_stringHex (scan_stringBI 3))) = .ok false :=
                            scan_string_cond_and_false_left a
                          have cc : evalCond env m (.land (.land (.land (scan_stringCBound 5) (scan_stringHex (scan_stringBI 2))) (scan_stringHex (scan_stringBI 3))) (scan_stringHex (scan_stringBI 4))) = .ok false :=
                            scan_string_cond_and_false_left bb
                          have dd : evalCond env m (.land (.land (.land (.land (scan_stringCBound 5) (scan_stringHex (scan_stringBI 2))) (scan_stringHex (scan_stringBI 3))) (scan_stringHex (scan_stringBI 4))) (scan_stringHex (scan_stringBI 5))) = .ok false :=
                            scan_string_cond_and_false_left cc
                          simpa [scan_stringCUnicode] using dd
                        have hnone : scanAhead (bs.drop (start + 1)) = none := by
                          have hl : ((bs.drop (start + 1)).drop (j + 2)).length < 4 := by
                            rw [List.length_drop, htlen]
                            have := of_decide_eq_false hb5f; omega
                          have harm := scanAhead_unicode_truncated c e1
                            ((bs.drop (start + 1)).drop (j + 2)) hqs hbs hu hl
                          have h := hmap1; rw [harm] at h; simpa using h
                        have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                              .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 6
                            (.step ⟨env, m, shippedProgram, .u64, scan_stringSetBad,
                              .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                          SRunN.step (SStep.iteFalse hqF)
                            (SRunN.step (SStep.iteTrue hbkT)
                              (SRunN.step (SStep.iteTrue hb1T)
                                (SRunN.step (SStep.iteFalse hsF)
                                  (SRunN.step (SStep.iteTrue huT)
                                    (SRunN.step (SStep.iteFalse hcondF) (SRunN.zero _))))))
                        exact Or.inr (Or.inr (scan_string_refuse_of bs start n m k env 6 hrun hne hn64 hnone))
      | false =>
          have hbF : evalCond env m scan_stringCBack = .ok false := by simpa [hbk] using hbEv
          have hbs : isBackslash c = false := by simpa [isBackslash, hbk]
          -- the plain byte classes: control, ASCII, and the UTF-8 arms
          have hctEv : evalCond env m scan_stringCControl = .ok (decide (c.toNat < 32)) :=
            scan_string_cond_u8_lt env m scan_stringBI0 c 32 hrhead rfl (by decide)
          cases hct : decide (c.toNat < 32) with
          | true =>
              have hctT : evalCond env m scan_stringCControl = .ok true := by simpa [hct] using hctEv
              have hctrl : isControl c = true := by simpa [isControl, hct]
              have harm : scanAhead (c :: (bs.drop (start + 1)).drop (j + 1)) = none :=
                scanAhead_control c ((bs.drop (start + 1)).drop (j + 1)) hqs hbs hctrl
              have hnone : scanAhead (bs.drop (start + 1)) = none := by
                have h := hmap0; rw [harm] at h; simpa using h
              have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                    .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 3
                  (.step ⟨env, m, shippedProgram, .u64, scan_stringSetBad, .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                SRunN.step (SStep.iteFalse hqF)
                  (SRunN.step (SStep.iteFalse hbF)
                    (SRunN.step (SStep.iteTrue hctT) (SRunN.zero _)))
              exact Or.inr (Or.inr (scan_string_refuse_of bs start n m k env 3 hrun hne hn64 hnone))
          | false =>
              have hctF : evalCond env m scan_stringCControl = .ok false := by simpa [hct] using hctEv
              have hctrl : isControl c = false := by simpa [isControl, hct]
              have hasEv : evalCond env m scan_stringCAscii = .ok (decide (c.toNat < 128)) :=
                scan_string_cond_u8_lt env m scan_stringBI0 c 128 hrhead rfl (by decide)
              cases has : decide (c.toNat < 128) with
              | true =>
                  have hasT : evalCond env m scan_stringCAscii = .ok true := by simpa [has] using hasEv
                  have hasc : isAscii c = true := by simpa [isAscii, has]
                  have harm : scanAhead (c :: (bs.drop (start + 1)).drop (j + 1)) =
                      (scanAhead ((bs.drop (start + 1)).drop (j + 1))).map (1 + ·) :=
                    scanAhead_raw c ((bs.drop (start + 1)).drop (j + 1)) hqs hbs hctrl hasc
                  have hmapnew : scanAhead (bs.drop (start + 1)) =
                      (scanAhead ((bs.drop (start + 1)).drop (j + 1))).map (fun k => (j + 1) + k) := by
                    have h := hmap0
                    rw [harm, Sealean.Examples.Option.map_add_comp] at h
                    simpa using h
                  have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
            .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 4
                      (.step ⟨env, m, shippedProgram, .u64, scan_stringIncI 1, .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                    SRunN.step (SStep.iteFalse hqF)
                      (SRunN.step (SStep.iteFalse hbF)
                        (SRunN.step (SStep.iteFalse hctF)
                          (SRunN.step (SStep.iteTrue hasT) (SRunN.zero _))))
                  by_cases hlt : i + 1 < n
                  · have hstep := scan_string_inc_cont bs b o start n m k j 1 env m
                      ⟨rfl, hlen, hstart, hn64, hn66, ⟨blk, hblk, hsized⟩, hbytes, hp, hstarte,
                        hne, hie, hbade, hle, hmap⟩ (by decide) (by omega) hlt (by omega) hmapnew
                    exact Or.inl (scan_string_cont_of bs b o start n m k j 1 env 4 (by decide) hrun hstep (by rw [htlen]; omega))
                  · have heq : start + 1 + (j + 1) = n := by omega
                    have hnone : scanAhead (bs.drop (start + 1)) = none := by
                      have hd : (bs.drop (start + 1)).drop (j + 1) = [] := by
                        apply List.drop_eq_nil_of_le
                        rw [htlen]; omega
                      have h := hmapnew; rw [hd] at h; simpa [scan_string_scanAhead_nil] using h
                    exact Or.inr (Or.inr (scan_string_exit_of bs b o start n m k j 1 env 4 (by decide)
                      ⟨rfl, hlen, hstart, hn64, hn66, ⟨blk, hblk, hsized⟩, hbytes, hp, hstarte,
                        hne, hie, hbade, hle, hmap⟩ hrun heq hnone))
              | false =>
                  have hasF : evalCond env m scan_stringCAscii = .ok false := by simpa [has] using hasEv
                  have hasc : isAscii c = false := by simpa [isAscii, has]
                  have hlowEv : evalCond env m scan_stringCLow = .ok (decide (c.toNat < 194)) :=
                    scan_string_cond_u8_lt env m scan_stringBI0 c 194 hrhead rfl (by decide)
                  cases hl : decide (c.toNat < 194) with
                  | true =>
                      have hlT : evalCond env m scan_stringCLow = .ok true := by simpa [hl] using hlowEv
                      have hC2 : decide (c.toNat < 0xC2) = true := by simpa using hl
                      have harm : scanAhead (c :: (bs.drop (start + 1)).drop (j + 1)) = none :=
                        scanAhead_utf8_bad_low c ((bs.drop (start + 1)).drop (j + 1)) hqs hbs hctrl hasc hC2
                      have hnone : scanAhead (bs.drop (start + 1)) = none := by
                        have h := hmap0; rw [harm] at h; simpa using h
                      have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                            .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 5
                          (.step ⟨env, m, shippedProgram, .u64, scan_stringSetBad,
                            .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                        SRunN.step (SStep.iteFalse hqF)
                          (SRunN.step (SStep.iteFalse hbF)
                            (SRunN.step (SStep.iteFalse hctF)
                              (SRunN.step (SStep.iteFalse hasF)
                                (SRunN.step (SStep.iteTrue hlT) (SRunN.zero _)))))
                      exact Or.inr (Or.inr (scan_string_refuse_of bs start n m k env 5 hrun hne hn64 hnone))
                  | false =>
                      have hlF : evalCond env m scan_stringCLow = .ok false := by simpa [hl] using hlowEv
                      have hC2F : decide (c.toNat < 0xC2) = false := by simpa using hl
                      have h224Ev : evalCond env m scan_stringC224 = .ok (decide (c.toNat < 224)) :=
                        scan_string_cond_u8_lt env m scan_stringBI0 c 224 hrhead rfl (by decide)
                      cases h224 : decide (c.toNat < 224) with
                      | true =>
                          have h224T : evalCond env m scan_stringC224 = .ok true := by simpa [h224] using h224Ev
                          have hE0 : decide (c.toNat < 0xE0) = true := by simpa using h224
                          by_cases hb2 : decide (i + 1 < n)
                          · have hb2t : decide (i + 1 < n) = true := hb2
                            have hlt1 : i + 1 < n := of_decide_eq_true hb2t
                            have hj2 : j + 1 < (bs.drop (start + 1)).length := by rw [htlen]; omega
                            let c1 := (bs.drop (start + 1)).get ⟨j + 1, hj2⟩
                            have hcons1 : (bs.drop (start + 1)).drop (j + 1) =
                                c1 :: (bs.drop (start + 1)).drop (j + 2) :=
                              List.drop_eq_getElem_cons hj2
                            have hmap1 : scanAhead (bs.drop (start + 1)) =
                                (scanAhead (c :: c1 :: (bs.drop (start + 1)).drop (j + 2))).map
                                  (fun k => j + k) := by
                              have h := hmap0; rw [hcons1] at h; exact h
                            have hbs_c1 : bs.get? (i + 1) = some c1 := by
                              have h1 : (bs.drop (start + 1)).get? (j + 1) = some c1 :=
                                List.getElem?_eq_getElem hj2
                              have h2 : (bs.drop (start + 1)).get? (j + 1) = bs.get? (i + 1) :=
                                List.getElem?_drop (xs := bs) (i := start + 1) (j := j + 1)
                              rw [h2] at h1; exact h1
                            have hr1 : evalExpr env m (scan_stringBI 1) = .ok (.int (c1.toNat : Int)) :=
                              scan_string_read_off env m bs b o n i 1 c1 blk hp hie' hi64 (by decide)
                                (by omega) hblk hsized hlen hbytes (by omega) hbs_c1
                            have hU2 := scan_string_cond_utf8_2 env m i n c1 hie' hne hi64 (by omega) hn64 hr1
                            have hcondF2 : evalCond env m scan_stringCUtf8_2 = .ok (scan_stringB2 i n c1) := hU2
                            cases hcv : scan_stringB2 i n c1 with
                            | true =>
                                have hcondT : evalCond env m scan_stringCUtf8_2 = .ok true := by
                                  rw [hcondF2]
                                  exact congrArg Except.ok hcv
                                have hcv' := hcv
                                simp only [scan_stringB2, Bool.and_eq_true] at hcv'
                                obtain ⟨⟨_, hc1a⟩, hc1b⟩ := hcv'
                                have hcontT : isCont c1 = true := by simp [isCont, hc1a, hc1b]
                                have hmapnew : scanAhead (bs.drop (start + 1)) =
                                    (scanAhead ((bs.drop (start + 1)).drop (j + 2))).map
                                      (fun k => (j + 2) + k) := by
                                  have h := hmap1
                                  rw [scanAhead_utf8_2 c c1 ((bs.drop (start + 1)).drop (j + 2))
                                    hqs hbs hctrl hasc hC2F hE0] at h
                                  simp only [hcontT, ite_true] at h
                                  rw [Sealean.Examples.Option.map_add_comp] at h
                                  simpa using h
                                have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                                      .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 7
                                    (.step ⟨env, m, shippedProgram, .u64, scan_stringIncI 2,
                                      .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                                  SRunN.step (SStep.iteFalse hqF)
                                    (SRunN.step (SStep.iteFalse hbF)
                                      (SRunN.step (SStep.iteFalse hctF)
                                        (SRunN.step (SStep.iteFalse hasF)
                                          (SRunN.step (SStep.iteFalse hlF)
                                            (SRunN.step (SStep.iteTrue h224T)
                                              (SRunN.step (SStep.iteTrue hcondT) (SRunN.zero _)))))))
                                by_cases hik2 : i + 2 < n
                                · have hstep := scan_string_inc_cont bs b o start n m k j 2 env m
                                    ⟨rfl, hlen, hstart, hn64, hn66, ⟨blk, hblk, hsized⟩, hbytes, hp,
                                      hstarte, hne, hie, hbade, hle, hmap⟩
                                    (by decide) (by omega) hik2 (by omega) hmapnew
                                  exact Or.inl (scan_string_cont_of bs b o start n m k j 2 env 7 (by decide) hrun hstep (by rw [htlen]; omega))
                                · have heq : start + 1 + (j + 2) = n := by omega
                                  have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                    have hd : (bs.drop (start + 1)).drop (j + 2) = [] := by
                                      apply List.drop_eq_nil_of_le; rw [htlen]; omega
                                    have h := hmapnew; rw [hd] at h
                                    simpa [scan_string_scanAhead_nil] using h
                                  exact Or.inr (Or.inr (scan_string_exit_of bs b o start n m k j 2 env 7 (by decide)
                                    ⟨rfl, hlen, hstart, hn64, hn66, ⟨blk, hblk, hsized⟩, hbytes, hp,
                                      hstarte, hne, hie, hbade, hle, hmap⟩ hrun heq hnone))
                            | false =>
                                have hcondF' : evalCond env m scan_stringCUtf8_2 = .ok false := by
                                  rw [hcondF2]
                                  exact congrArg Except.ok hcv
                                have hcontF : isCont c1 = false := by
                                  have hp : (decide (128 ≤ c1.toNat) && decide (c1.toNat ≤ 191)) = false := by
                                    have hcv'' := hcv
                                    simp only [scan_stringB2, hb2t, Bool.true_and] at hcv''
                                    exact hcv''
                                  simpa [isCont] using hp
                                have harm : scanAhead (c :: c1 :: (bs.drop (start + 1)).drop (j + 2)) =
                                    none := by
                                  rw [scanAhead_utf8_2 c c1 ((bs.drop (start + 1)).drop (j + 2))
                                    hqs hbs hctrl hasc hC2F hE0]
                                  simp [hcontF]
                                have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                  have h := hmap1; rw [harm] at h; simpa using h
                                have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                                      .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 7
                                    (.step ⟨env, m, shippedProgram, .u64, scan_stringSetBad,
                                      .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                                  SRunN.step (SStep.iteFalse hqF)
                                    (SRunN.step (SStep.iteFalse hbF)
                                      (SRunN.step (SStep.iteFalse hctF)
                                        (SRunN.step (SStep.iteFalse hasF)
                                          (SRunN.step (SStep.iteFalse hlF)
                                            (SRunN.step (SStep.iteTrue h224T)
                                              (SRunN.step (SStep.iteFalse hcondF') (SRunN.zero _)))))))
                                exact Or.inr (Or.inr (scan_string_refuse_of bs start n m k env 7 hrun hne hn64 hnone))
                          · have hb2f : decide (i + 1 < n) = false := by simpa using hb2
                            have hb2ev : evalCond env m (scan_stringCBound 1) = .ok (decide (i + 1 < n)) :=
                              scan_string_cond_bound env m i n 1 hie' hne hi64 (by decide) (by omega) hn64
                            have hb2F : evalCond env m (scan_stringCBound 1) = .ok false := by
                              simpa [hb2f] using hb2ev
                            have hcondF : evalCond env m scan_stringCUtf8_2 = .ok false := by
                              have a : evalCond env m (.land (scan_stringCBound 1) (scan_stringLeK 128 (scan_stringBI 1))) =
                                  .ok false := scan_string_cond_and_false_left hb2F
                              have b : evalCond env m (.land (.land (scan_stringCBound 1) (scan_stringLeK 128 (scan_stringBI 1)))
                                  (scan_stringLe (scan_stringBI 1) 191)) = .ok false := scan_string_cond_and_false_left a
                              simpa [scan_stringCUtf8_2, scan_stringB2] using b
                            have hrest0 : (bs.drop (start + 1)).drop (j + 1) = [] := by
                              apply List.drop_eq_nil_of_le; rw [htlen]
                              have := of_decide_eq_false hb2f; omega
                            have harm : scanAhead (c :: (bs.drop (start + 1)).drop (j + 1)) = none := by
                              rw [hrest0]
                              exact scanAhead_utf8_2_truncated c hqs hbs hctrl hasc hC2F hE0
                            have hnone : scanAhead (bs.drop (start + 1)) = none := by
                              have h := hmap0; rw [harm] at h; simpa using h
                            have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                                  .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 7
                                (.step ⟨env, m, shippedProgram, .u64, scan_stringSetBad,
                                  .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                              SRunN.step (SStep.iteFalse hqF)
                                (SRunN.step (SStep.iteFalse hbF)
                                  (SRunN.step (SStep.iteFalse hctF)
                                    (SRunN.step (SStep.iteFalse hasF)
                                      (SRunN.step (SStep.iteFalse hlF)
                                        (SRunN.step (SStep.iteTrue h224T)
                                          (SRunN.step (SStep.iteFalse hcondF) (SRunN.zero _)))))))
                            exact Or.inr (Or.inr (scan_string_refuse_of bs start n m k env 7 hrun hne hn64 hnone))
                      | false =>
                          have h224F : evalCond env m scan_stringC224 = .ok false := by simpa [h224] using h224Ev
                          have hE0F : decide (c.toNat < 0xE0) = false := by simpa using h224
                          have h240Ev : evalCond env m scan_stringC240 = .ok (decide (c.toNat < 240)) :=
                            scan_string_cond_u8_lt env m scan_stringBI0 c 240 hrhead rfl (by decide)
                          cases h240 : decide (c.toNat < 240) with
                          | true =>
                              have h240T : evalCond env m scan_stringC240 = .ok true := by simpa [h240] using h240Ev
                              have hF0 : decide (c.toNat < 0xF0) = true := by simpa using h240
                              by_cases hb3 : decide (i + 2 < n)
                              · have hb3t : decide (i + 2 < n) = true := hb3
                                have hlt2 : i + 2 < n := of_decide_eq_true hb3t
                                have hj2 : j + 1 < (bs.drop (start + 1)).length := by rw [htlen]; omega
                                have hj3 : j + 2 < (bs.drop (start + 1)).length := by rw [htlen]; omega
                                let c1 := (bs.drop (start + 1)).get ⟨j + 1, hj2⟩
                                let c2 := (bs.drop (start + 1)).get ⟨j + 2, hj3⟩
                                have hcons2 : (bs.drop (start + 1)).drop j =
                                    c :: c1 :: c2 :: (bs.drop (start + 1)).drop (j + 3) := by
                                  rw [hcons]
                                  rw [show (bs.drop (start + 1)).drop (j + 1) =
                                      c1 :: (bs.drop (start + 1)).drop (j + 2) from
                                    List.drop_eq_getElem_cons hj2]
                                  rw [show (bs.drop (start + 1)).drop (j + 2) =
                                      c2 :: (bs.drop (start + 1)).drop (j + 3) from
                                    List.drop_eq_getElem_cons hj3]
                                have hmap3 : scanAhead (bs.drop (start + 1)) =
                                    (scanAhead (c :: c1 :: c2 :: (bs.drop (start + 1)).drop (j + 3))).map
                                      (fun k => j + k) := by
                                  have h := hmap
                                  rw [hcons2] at h; exact h
                                have hbs_c1 : bs.get? (i + 1) = some c1 := by
                                  have h1 : (bs.drop (start + 1)).get? (j + 1) = some c1 :=
                                    List.getElem?_eq_getElem hj2
                                  have h2 : (bs.drop (start + 1)).get? (j + 1) = bs.get? (i + 1) :=
                                    List.getElem?_drop (xs := bs) (i := start + 1) (j := j + 1)
                                  rw [h2] at h1; exact h1
                                have hbs_c2 : bs.get? (i + 2) = some c2 := by
                                  have h1 : (bs.drop (start + 1)).get? (j + 2) = some c2 :=
                                    List.getElem?_eq_getElem hj3
                                  have h2 : (bs.drop (start + 1)).get? (j + 2) = bs.get? (i + 2) :=
                                    List.getElem?_drop (xs := bs) (i := start + 1) (j := j + 2)
                                  rw [h2] at h1; exact h1
                                have hr1 : evalExpr env m (scan_stringBI 1) = .ok (.int (c1.toNat : Int)) :=
                                  scan_string_read_off env m bs b o n i 1 c1 blk hp hie' hi64 (by decide)
                                    (by omega) hblk hsized hlen hbytes (by omega) hbs_c1
                                have hr2 : evalExpr env m (scan_stringBI 2) = .ok (.int (c2.toNat : Int)) :=
                                  scan_string_read_off env m bs b o n i 2 c2 blk hp hie' hi64 (by decide)
                                    (by omega) hblk hsized hlen hbytes (by omega) hbs_c2
                                have hU3 := scan_string_cond_utf8_3 env m i n c c1 c2 hie' hne hi64
                                  (by omega) hn64 hrhead hr1 hr2
                                cases hcv : scan_stringB3 i n c c1 c2 with
                                | true =>
                                    have hcv' := hcv
                                    simp only [scan_stringB3, scan_stringL3, Bool.and_eq_true] at hcv'
                                    obtain ⟨⟨⟨⟨⟨⟨hbnd, hc1a⟩, hc1b⟩, hc2a⟩, hc2b⟩, hs3a⟩, hs3b⟩ := hcv' 
                                    have hcondT : evalCond env m scan_stringCUtf8_3 = .ok true := by
                                      rw [hU3]; simpa [scan_stringB3] using congrArg (fun b => (Except.ok b : Except Fault Bool)) hcv
                                    have hQ3 : scan_stringQ3 c c1 c2 = true := by
                                      simp_all [scan_stringQ3, isCont, second3Ok]
                                    have hQ3u : (isCont c1 && (isCont c2 && second3Ok c c1)) = true := by
                                      simpa [scan_stringQ3] using hQ3
                                    have hmapnew : scanAhead (bs.drop (start + 1)) =
                                        (scanAhead ((bs.drop (start + 1)).drop (j + 3))).map
                                          (fun k => (j + 3) + k) := by
                                      have h := hmap3
                                      rw [scanAhead_utf8_3 c c1 c2 ((bs.drop (start + 1)).drop (j + 3))
                                        hqs hbs hctrl hasc hC2F hE0F hF0] at h
                                      simp only [hQ3u, ite_true] at h
                                      rw [Sealean.Examples.Option.map_add_comp] at h
                                      simpa using h
                                    have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                                          .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 8
                                        (.step ⟨env, m, shippedProgram, .u64, scan_stringIncI 3,
                                          .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                                      SRunN.step (SStep.iteFalse hqF)
                                        (SRunN.step (SStep.iteFalse hbF)
                                          (SRunN.step (SStep.iteFalse hctF)
                                            (SRunN.step (SStep.iteFalse hasF)
                                              (SRunN.step (SStep.iteFalse hlF)
                                                (SRunN.step (SStep.iteFalse h224F)
                                                  (SRunN.step (SStep.iteTrue h240T)
                                                    (SRunN.step (SStep.iteTrue hcondT) (SRunN.zero _))))))))
                                    by_cases hik3 : i + 3 < n
                                    · have hstep := scan_string_inc_cont bs b o start n m k j 3 env m
                                        ⟨rfl, hlen, hstart, hn64, hn66, ⟨blk, hblk, hsized⟩, hbytes, hp,
                                          hstarte, hne, hie, hbade, hle, hmap⟩
                                        (by decide) (by omega) hik3 (by omega) hmapnew
                                      exact Or.inl (scan_string_cont_of bs b o start n m k j 3 env 8 (by decide) hrun hstep (by rw [htlen]; omega))
                                    · have heq : start + 1 + (j + 3) = n := by omega
                                      have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                        have hd : (bs.drop (start + 1)).drop (j + 3) = [] := by
                                          apply List.drop_eq_nil_of_le; rw [htlen]; omega
                                        have h := hmapnew; rw [hd] at h
                                        simpa [scan_string_scanAhead_nil] using h
                                      exact Or.inr (Or.inr (scan_string_exit_of bs b o start n m k j 3 env 8 (by decide)
                                        ⟨rfl, hlen, hstart, hn64, hn66, ⟨blk, hblk, hsized⟩, hbytes, hp,
                                          hstarte, hne, hie, hbade, hle, hmap⟩ hrun heq hnone))
                                | false =>
                                    have hleft6 : (((((((decide (128 ≤ c1.toNat) && decide (c1.toNat ≤ 191)) &&
                                        decide (128 ≤ c2.toNat)) && decide (c2.toNat ≤ 191)) &&
                                        scan_stringS3a c c1) && scan_stringS3b c c1))) = false := by
                                      have hcv' := hcv
                                      simp only [scan_stringB3, scan_stringL3, hb3t, Bool.true_and] at hcv'
                                      exact hcv' 
                                    have hQ3' : (isCont c1 && (isCont c2 && second3Ok c c1)) = false := by
                                      simpa only [isCont, second3Ok, scan_stringS3a, scan_stringS3b] using
                                        scan_string_conj6_false hleft6
                                    have hcondF : evalCond env m scan_stringCUtf8_3 = .ok false := by
                                      rw [hU3]; simpa [scan_stringB3] using congrArg (fun b => (Except.ok b : Except Fault Bool)) hcv
                                    have harm : scanAhead (c :: c1 :: c2 ::
                                        (bs.drop (start + 1)).drop (j + 3)) = none := by
                                      rw [scanAhead_utf8_3 c c1 c2 ((bs.drop (start + 1)).drop (j + 3))
                                        hqs hbs hctrl hasc hC2F hE0F hF0]
                                      simp [hQ3']
                                    have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                      have h := hmap3; rw [harm] at h; simpa using h
                                    have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                                          .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 8
                                        (.step ⟨env, m, shippedProgram, .u64, scan_stringSetBad,
                                          .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                                      SRunN.step (SStep.iteFalse hqF)
                                        (SRunN.step (SStep.iteFalse hbF)
                                          (SRunN.step (SStep.iteFalse hctF)
                                            (SRunN.step (SStep.iteFalse hasF)
                                              (SRunN.step (SStep.iteFalse hlF)
                                                (SRunN.step (SStep.iteFalse h224F)
                                                  (SRunN.step (SStep.iteTrue h240T)
                                                    (SRunN.step (SStep.iteFalse hcondF) (SRunN.zero _))))))))
                                    exact Or.inr (Or.inr (scan_string_refuse_of bs start n m k env 8 hrun hne hn64 hnone))
                              · have hb3f : decide (i + 2 < n) = false := by simpa using hb3
                                have hb3ev : evalCond env m (scan_stringCBound 2) = .ok (decide (i + 2 < n)) :=
                                  scan_string_cond_bound env m i n 2 hie' hne hi64 (by decide) (by omega) hn64
                                have hb3F : evalCond env m (scan_stringCBound 2) = .ok false := by
                                  simpa [hb3f] using hb3ev
                                have hcondF : evalCond env m scan_stringCUtf8_3 = .ok false := by
                                  have a : evalCond env m (.land (scan_stringCBound 2) (scan_stringLeK 128 (scan_stringBI 1))) =
                                      .ok false := scan_string_cond_and_false_left hb3F
                                  have b : evalCond env m (.land (.land (scan_stringCBound 2) (scan_stringLeK 128 (scan_stringBI 1)))
                                      (scan_stringLe (scan_stringBI 1) 191)) = .ok false := scan_string_cond_and_false_left a
                                  have cc : evalCond env m (.land (.land (.land (scan_stringCBound 2)
                                      (scan_stringLeK 128 (scan_stringBI 1))) (scan_stringLe (scan_stringBI 1) 191))
                                      (scan_stringLeK 128 (scan_stringBI 2))) = .ok false := scan_string_cond_and_false_left b
                                  have dd : evalCond env m (.land (.land (.land (.land (scan_stringCBound 2)
                                      (scan_stringLeK 128 (scan_stringBI 1))) (scan_stringLe (scan_stringBI 1) 191))
                                      (scan_stringLeK 128 (scan_stringBI 2))) (scan_stringLe (scan_stringBI 2) 191)) = .ok false :=
                                    scan_string_cond_and_false_left cc
                                  have ee : evalCond env m (.land (.land (.land (.land (.land (scan_stringCBound 2)
                                      (scan_stringLeK 128 (scan_stringBI 1))) (scan_stringLe (scan_stringBI 1) 191))
                                      (scan_stringLeK 128 (scan_stringBI 2))) (scan_stringLe (scan_stringBI 2) 191))
                                      (.lor (scan_stringNe scan_stringBI0 224) (scan_stringLeK 160 (scan_stringBI 1)))) = .ok false :=
                                    scan_string_cond_and_false_left dd
                                  have ff : evalCond env m (.land (.land (.land (.land (.land (.land (scan_stringCBound 2)
                                      (scan_stringLeK 128 (scan_stringBI 1))) (scan_stringLe (scan_stringBI 1) 191))
                                      (scan_stringLeK 128 (scan_stringBI 2))) (scan_stringLe (scan_stringBI 2) 191))
                                      (.lor (scan_stringNe scan_stringBI0 224) (scan_stringLeK 160 (scan_stringBI 1))))
                                      (.lor (scan_stringNe scan_stringBI0 237) (scan_stringLe (scan_stringBI 1) 159))) = .ok false :=
                                    scan_string_cond_and_false_left ee
                                  simpa [scan_stringCUtf8_3] using ff
                                have hl : ((bs.drop (start + 1)).drop (j + 1)).length < 2 := by
                                  rw [List.length_drop, htlen]
                                  have := of_decide_eq_false hb3f; omega
                                have harm : scanAhead (c :: (bs.drop (start + 1)).drop (j + 1)) = none :=
                                  scanAhead_utf8_3_truncated c ((bs.drop (start + 1)).drop (j + 1))
                                    hl hqs hbs hctrl hasc hC2F hE0F hF0
                                have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                  have h := hmap0; rw [harm] at h; simpa using h
                                have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                                      .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 8
                                    (.step ⟨env, m, shippedProgram, .u64, scan_stringSetBad,
                                      .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                                  SRunN.step (SStep.iteFalse hqF)
                                    (SRunN.step (SStep.iteFalse hbF)
                                      (SRunN.step (SStep.iteFalse hctF)
                                        (SRunN.step (SStep.iteFalse hasF)
                                          (SRunN.step (SStep.iteFalse hlF)
                                            (SRunN.step (SStep.iteFalse h224F)
                                              (SRunN.step (SStep.iteTrue h240T)
                                                (SRunN.step (SStep.iteFalse hcondF) (SRunN.zero _))))))))
                                exact Or.inr (Or.inr (scan_string_refuse_of bs start n m k env 8 hrun hne hn64 hnone))
                          | false =>
                              have h240F : evalCond env m scan_stringC240 = .ok false := by simpa [h240] using h240Ev
                              have hF0F : decide (c.toNat < 0xF0) = false := by simpa using h240
                              have h245Ev : evalCond env m scan_stringC245 = .ok (decide (c.toNat < 245)) :=
                                scan_string_cond_u8_lt env m scan_stringBI0 c 245 hrhead rfl (by decide)
                              cases h245 : decide (c.toNat < 245) with
                              | true =>
                                  have h245T : evalCond env m scan_stringC245 = .ok true := by simpa [h245] using h245Ev
                                  have hF5 : decide (c.toNat < 0xF5) = true := by simpa using h245
                                  by_cases hb4 : decide (i + 3 < n)
                                  · have hb4t : decide (i + 3 < n) = true := hb4
                                    have hlt3 : i + 3 < n := of_decide_eq_true hb4t
                                    have hj2 : j + 1 < (bs.drop (start + 1)).length := by rw [htlen]; omega
                                    have hj3 : j + 2 < (bs.drop (start + 1)).length := by rw [htlen]; omega
                                    have hj4 : j + 3 < (bs.drop (start + 1)).length := by rw [htlen]; omega
                                    let c1 := (bs.drop (start + 1)).get ⟨j + 1, hj2⟩
                                    let c2 := (bs.drop (start + 1)).get ⟨j + 2, hj3⟩
                                    let c3 := (bs.drop (start + 1)).get ⟨j + 3, hj4⟩
                                    have hcons3 : (bs.drop (start + 1)).drop j =
                                        c :: c1 :: c2 :: c3 :: (bs.drop (start + 1)).drop (j + 4) := by
                                      rw [hcons]
                                      rw [show (bs.drop (start + 1)).drop (j + 1) =
                                          c1 :: (bs.drop (start + 1)).drop (j + 2) from
                                        List.drop_eq_getElem_cons hj2]
                                      rw [show (bs.drop (start + 1)).drop (j + 2) =
                                          c2 :: (bs.drop (start + 1)).drop (j + 3) from
                                        List.drop_eq_getElem_cons hj3]
                                      rw [show (bs.drop (start + 1)).drop (j + 3) =
                                          c3 :: (bs.drop (start + 1)).drop (j + 4) from
                                        List.drop_eq_getElem_cons hj4]
                                    have hmap4 : scanAhead (bs.drop (start + 1)) =
                                        (scanAhead (c :: c1 :: c2 :: c3 ::
                                          (bs.drop (start + 1)).drop (j + 4))).map (fun k => j + k) := by
                                      have h := hmap
                                      rw [hcons3] at h; exact h
                                    have hbs_c1 : bs.get? (i + 1) = some c1 := by
                                      have h1 : (bs.drop (start + 1)).get? (j + 1) = some c1 :=
                                        List.getElem?_eq_getElem hj2
                                      have h2 : (bs.drop (start + 1)).get? (j + 1) = bs.get? (i + 1) :=
                                        List.getElem?_drop (xs := bs) (i := start + 1) (j := j + 1)
                                      rw [h2] at h1; exact h1
                                    have hbs_c2 : bs.get? (i + 2) = some c2 := by
                                      have h1 : (bs.drop (start + 1)).get? (j + 2) = some c2 :=
                                        List.getElem?_eq_getElem hj3
                                      have h2 : (bs.drop (start + 1)).get? (j + 2) = bs.get? (i + 2) :=
                                        List.getElem?_drop (xs := bs) (i := start + 1) (j := j + 2)
                                      rw [h2] at h1; exact h1
                                    have hbs_c3 : bs.get? (i + 3) = some c3 := by
                                      have h1 : (bs.drop (start + 1)).get? (j + 3) = some c3 :=
                                        List.getElem?_eq_getElem hj4
                                      have h2 : (bs.drop (start + 1)).get? (j + 3) = bs.get? (i + 3) :=
                                        List.getElem?_drop (xs := bs) (i := start + 1) (j := j + 3)
                                      rw [h2] at h1; exact h1
                                    have hr1 : evalExpr env m (scan_stringBI 1) = .ok (.int (c1.toNat : Int)) :=
                                      scan_string_read_off env m bs b o n i 1 c1 blk hp hie' hi64 (by decide)
                                        (by omega) hblk hsized hlen hbytes (by omega) hbs_c1
                                    have hr2 : evalExpr env m (scan_stringBI 2) = .ok (.int (c2.toNat : Int)) :=
                                      scan_string_read_off env m bs b o n i 2 c2 blk hp hie' hi64 (by decide)
                                        (by omega) hblk hsized hlen hbytes (by omega) hbs_c2
                                    have hr3 : evalExpr env m (scan_stringBI 3) = .ok (.int (c3.toNat : Int)) :=
                                      scan_string_read_off env m bs b o n i 3 c3 blk hp hie' hi64 (by decide)
                                        (by omega) hblk hsized hlen hbytes (by omega) hbs_c3
                                    have hU4 := scan_string_cond_utf8_4 env m i n c c1 c2 c3 hie' hne hi64
                                      (by omega) hn64 hrhead hr1 hr2 hr3
                                    cases hcv : scan_stringL4 (decide (i + 3 < n)) (decide (128 ≤ c1.toNat))
                                        (decide (c1.toNat ≤ 191)) (decide (128 ≤ c2.toNat))
                                        (decide (c2.toNat ≤ 191)) (decide (128 ≤ c3.toNat))
                                        (decide (c3.toNat ≤ 191))
                                        (decide (c.toNat ≠ 240) || decide (144 ≤ c1.toNat))
                                        (decide (c.toNat ≠ 244) || decide (c1.toNat ≤ 143)) with
                                    | true =>
                                        have hcv' := hcv
                                        simp only [scan_stringB4, scan_stringL4, Bool.and_eq_true] at hcv'
                                        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hbnd, hc1a⟩, hc1b⟩, hc2a⟩, hc2b⟩, hc3a⟩, hc3b⟩, hsa⟩, hsb⟩ := hcv' 
                                        have hcondT : evalCond env m scan_stringCUtf8_4 = .ok true := by
                                          rw [hU4]; simpa [scan_stringB4] using congrArg (fun b => (Except.ok b : Except Fault Bool)) hcv
                                        have hQ4 : scan_stringQ4 c c1 c2 c3 = true := by
                                          simp_all [scan_stringQ4, isCont, second4Ok]
                                        have hQ4u : (isCont c1 && (isCont c2 && (isCont c3 && second4Ok c c1))) = true := by
                                          simpa [scan_stringQ4] using hQ4
                                        have hmapnew : scanAhead (bs.drop (start + 1)) =
                                            (scanAhead ((bs.drop (start + 1)).drop (j + 4))).map
                                              (fun k => (j + 4) + k) := by
                                          have h := hmap4
                                          rw [scanAhead_utf8_4 c c1 c2 c3
                                            ((bs.drop (start + 1)).drop (j + 4))
                                            hqs hbs hctrl hasc hC2F hE0F hF0F hF5] at h
                                          simp only [hQ4u, ite_true] at h
                                          rw [Sealean.Examples.Option.map_add_comp] at h
                                          simpa using h
                                        have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                                              .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 9
                                            (.step ⟨env, m, shippedProgram, .u64, scan_stringIncI 4,
                                              .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                                          SRunN.step (SStep.iteFalse hqF)
                                            (SRunN.step (SStep.iteFalse hbF)
                                              (SRunN.step (SStep.iteFalse hctF)
                                                (SRunN.step (SStep.iteFalse hasF)
                                                  (SRunN.step (SStep.iteFalse hlF)
                                                    (SRunN.step (SStep.iteFalse h224F)
                                                      (SRunN.step (SStep.iteFalse h240F)
                                                        (SRunN.step (SStep.iteTrue h245T)
                                                          (SRunN.step (SStep.iteTrue hcondT) (SRunN.zero _)))))))))
                                        by_cases hik4 : i + 4 < n
                                        · have hstep := scan_string_inc_cont bs b o start n m k j 4 env m
                                            ⟨rfl, hlen, hstart, hn64, hn66, ⟨blk, hblk, hsized⟩, hbytes, hp,
                                              hstarte, hne, hie, hbade, hle, hmap⟩
                                            (by decide) (by omega) hik4 (by omega) hmapnew
                                          exact Or.inl (scan_string_cont_of bs b o start n m k j 4 env 9 (by decide) hrun hstep (by rw [htlen]; omega))
                                        · have heq : start + 1 + (j + 4) = n := by omega
                                          have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                            have hd : (bs.drop (start + 1)).drop (j + 4) = [] := by
                                              apply List.drop_eq_nil_of_le; rw [htlen]; omega
                                            have h := hmapnew; rw [hd] at h
                                            simpa [scan_string_scanAhead_nil] using h
                                          exact Or.inr (Or.inr (scan_string_exit_of bs b o start n m k j 4 env 9 (by decide)
                                            ⟨rfl, hlen, hstart, hn64, hn66, ⟨blk, hblk, hsized⟩, hbytes, hp,
                                              hstarte, hne, hie, hbade, hle, hmap⟩ hrun heq hnone))
                                    | false =>
                                        have hleft8 : (((((((((decide (128 ≤ c1.toNat) && decide (c1.toNat ≤ 191)) &&
                                            decide (128 ≤ c2.toNat)) && decide (c2.toNat ≤ 191)) &&
                                            decide (128 ≤ c3.toNat)) && decide (c3.toNat ≤ 191)) &&
                                            scan_stringS4a c c1) && scan_stringS4b c c1))) = false := by
                                          have hcv' := hcv
                                          simp only [scan_stringB4, scan_stringL4, hb4t, Bool.true_and] at hcv'
                                          exact hcv' 
                                        have hQ4' : (isCont c1 && (isCont c2 && (isCont c3 && second4Ok c c1))) = false := by
                                          simpa only [isCont, second4Ok, scan_stringS4a, scan_stringS4b] using
                                            scan_string_conj8_false hleft8
                                        have hcondF : evalCond env m scan_stringCUtf8_4 = .ok false := by
                                          rw [hU4]; simpa [scan_stringB4] using congrArg (fun b => (Except.ok b : Except Fault Bool)) hcv
                                        have harm : scanAhead (c :: c1 :: c2 :: c3 ::
                                            (bs.drop (start + 1)).drop (j + 4)) = none := by
                                          rw [scanAhead_utf8_4 c c1 c2 c3
                                            ((bs.drop (start + 1)).drop (j + 4))
                                            hqs hbs hctrl hasc hC2F hE0F hF0F hF5]
                                          simp [hQ4']
                                        have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                          have h := hmap4; rw [harm] at h; simpa using h
                                        have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                                              .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 9
                                            (.step ⟨env, m, shippedProgram, .u64, scan_stringSetBad,
                                              .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                                          SRunN.step (SStep.iteFalse hqF)
                                            (SRunN.step (SStep.iteFalse hbF)
                                              (SRunN.step (SStep.iteFalse hctF)
                                                (SRunN.step (SStep.iteFalse hasF)
                                                  (SRunN.step (SStep.iteFalse hlF)
                                                    (SRunN.step (SStep.iteFalse h224F)
                                                      (SRunN.step (SStep.iteFalse h240F)
                                                        (SRunN.step (SStep.iteTrue h245T)
                                                          (SRunN.step (SStep.iteFalse hcondF) (SRunN.zero _)))))))))
                                        exact Or.inr (Or.inr (scan_string_refuse_of bs start n m k env 9 hrun hne hn64 hnone))
                                  · have hb4f : decide (i + 3 < n) = false := by simpa using hb4
                                    have hb4ev : evalCond env m (scan_stringCBound 3) = .ok (decide (i + 3 < n)) :=
                                      scan_string_cond_bound env m i n 3 hie' hne hi64 (by decide) (by omega) hn64
                                    have hb4F : evalCond env m (scan_stringCBound 3) = .ok false := by
                                      simpa [hb4f] using hb4ev
                                    have hcondF : evalCond env m scan_stringCUtf8_4 = .ok false := by
                                      have a : evalCond env m (.land (scan_stringCBound 3) (scan_stringLeK 128 (scan_stringBI 1))) =
                                          .ok false := scan_string_cond_and_false_left hb4F
                                      have b : evalCond env m (.land (.land (scan_stringCBound 3) (scan_stringLeK 128 (scan_stringBI 1)))
                                          (scan_stringLe (scan_stringBI 1) 191)) = .ok false := scan_string_cond_and_false_left a
                                      have cc : evalCond env m (.land (.land (.land (scan_stringCBound 3)
                                          (scan_stringLeK 128 (scan_stringBI 1))) (scan_stringLe (scan_stringBI 1) 191))
                                          (scan_stringLeK 128 (scan_stringBI 2))) = .ok false := scan_string_cond_and_false_left b
                                      have dd : evalCond env m (.land (.land (.land (.land (scan_stringCBound 3)
                                          (scan_stringLeK 128 (scan_stringBI 1))) (scan_stringLe (scan_stringBI 1) 191))
                                          (scan_stringLeK 128 (scan_stringBI 2))) (scan_stringLe (scan_stringBI 2) 191)) = .ok false :=
                                        scan_string_cond_and_false_left cc
                                      have ee : evalCond env m (.land (.land (.land (.land (.land (scan_stringCBound 3)
                                          (scan_stringLeK 128 (scan_stringBI 1))) (scan_stringLe (scan_stringBI 1) 191))
                                          (scan_stringLeK 128 (scan_stringBI 2))) (scan_stringLe (scan_stringBI 2) 191))
                                          (scan_stringLeK 128 (scan_stringBI 3))) = .ok false := scan_string_cond_and_false_left dd
                                      have ff : evalCond env m (.land (.land (.land (.land (.land (.land
                                          (scan_stringCBound 3) (scan_stringLeK 128 (scan_stringBI 1))) (scan_stringLe (scan_stringBI 1) 191))
                                          (scan_stringLeK 128 (scan_stringBI 2))) (scan_stringLe (scan_stringBI 2) 191))
                                          (scan_stringLeK 128 (scan_stringBI 3))) (scan_stringLe (scan_stringBI 3) 191)) = .ok false :=
                                        scan_string_cond_and_false_left ee
                                      have gg : evalCond env m (.land (.land (.land (.land (.land (.land (.land
                                          (scan_stringCBound 3) (scan_stringLeK 128 (scan_stringBI 1))) (scan_stringLe (scan_stringBI 1) 191))
                                          (scan_stringLeK 128 (scan_stringBI 2))) (scan_stringLe (scan_stringBI 2) 191))
                                          (scan_stringLeK 128 (scan_stringBI 3))) (scan_stringLe (scan_stringBI 3) 191))
                                          (.lor (scan_stringNe scan_stringBI0 240) (scan_stringLeK 144 (scan_stringBI 1)))) = .ok false :=
                                        scan_string_cond_and_false_left ff
                                      have hh4 : evalCond env m (.land (.land (.land (.land (.land (.land (.land (.land
                                          (scan_stringCBound 3) (scan_stringLeK 128 (scan_stringBI 1))) (scan_stringLe (scan_stringBI 1) 191))
                                          (scan_stringLeK 128 (scan_stringBI 2))) (scan_stringLe (scan_stringBI 2) 191))
                                          (scan_stringLeK 128 (scan_stringBI 3))) (scan_stringLe (scan_stringBI 3) 191))
                                          (.lor (scan_stringNe scan_stringBI0 240) (scan_stringLeK 144 (scan_stringBI 1))))
                                          (.lor (scan_stringNe scan_stringBI0 244) (scan_stringLe (scan_stringBI 1) 143))) = .ok false :=
                                        scan_string_cond_and_false_left gg
                                      simpa [scan_stringCUtf8_4] using hh4
                                    have hl : ((bs.drop (start + 1)).drop (j + 1)).length < 3 := by
                                      rw [List.length_drop, htlen]
                                      have := of_decide_eq_false hb4f; omega
                                    have harm : scanAhead (c :: (bs.drop (start + 1)).drop (j + 1)) = none :=
                                      scanAhead_utf8_4_truncated c ((bs.drop (start + 1)).drop (j + 1))
                                        hl hqs hbs hctrl hasc hC2F hE0F hF0F hF5
                                    have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                      have h := hmap0; rw [harm] at h; simpa using h
                                    have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                                          .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 9
                                        (.step ⟨env, m, shippedProgram, .u64, scan_stringSetBad,
                                          .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                                      SRunN.step (SStep.iteFalse hqF)
                                        (SRunN.step (SStep.iteFalse hbF)
                                          (SRunN.step (SStep.iteFalse hctF)
                                            (SRunN.step (SStep.iteFalse hasF)
                                              (SRunN.step (SStep.iteFalse hlF)
                                                (SRunN.step (SStep.iteFalse h224F)
                                                  (SRunN.step (SStep.iteFalse h240F)
                                                    (SRunN.step (SStep.iteTrue h245T)
                                                      (SRunN.step (SStep.iteFalse hcondF) (SRunN.zero _)))))))))
                                    exact Or.inr (Or.inr (scan_string_refuse_of bs start n m k env 9 hrun hne hn64 hnone))
                              | false =>
                                  have h245F : evalCond env m scan_stringC245 = .ok false := by simpa [h245] using h245Ev
                                  have hF5F : decide (c.toNat < 0xF5) = false := by simpa using h245
                                  have harm : scanAhead (c :: (bs.drop (start + 1)).drop (j + 1)) = none :=
                                    scanAhead_utf8_bad_high c ((bs.drop (start + 1)).drop (j + 1))
                                      hqs hbs hctrl hasc hC2F hE0F hF0F hF5F
                                  have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                    have h := hmap0; rw [harm] at h; simpa using h
                                  have hrun : SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
                                        .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ 8
                                      (.step ⟨env, m, shippedProgram, .u64, scan_stringSetBad,
                                        .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
                                    SRunN.step (SStep.iteFalse hqF)
                                      (SRunN.step (SStep.iteFalse hbF)
                                        (SRunN.step (SStep.iteFalse hctF)
                                          (SRunN.step (SStep.iteFalse hasF)
                                            (SRunN.step (SStep.iteFalse hlF)
                                              (SRunN.step (SStep.iteFalse h224F)
                                                (SRunN.step (SStep.iteFalse h240F)
                                                  (SRunN.step (SStep.iteFalse h245F) (SRunN.zero _))))))))
                                  exact Or.inr (Or.inr (scan_string_refuse_of bs start n m k env 8 hrun hne hn64 hnone))


/-! ## Running the loop from the body entry -/

theorem scan_string_loop_body (bs : List UInt8) (b o start n : Nat) (m : Mem) (k : SCont) :
    ∀ (M j : Nat) (env : Env), (bs.drop (start + 1)).length - j = M →
      j < (bs.drop (start + 1)).length →
      scan_stringInv bs b o start n m j env m →
      (∃ (nn : Nat) (env' : Env) (kk : Nat),
          scanAhead (bs.drop (start + 1)) = some kk ∧
          SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
              .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ nn
            (.step ⟨env', m, shippedProgram, .u64, .ret (some (.var "i" .u64)),
              .seq (.ret (some (.num 0 .int))) k⟩) ∧
          env' "i" = some (.int ((start + 1 + kk : Nat) : Int)) ∧
          start + 1 + kk ≤ n) ∨
      (∃ (nn : Nat) (env' : Env),
          scanAhead (bs.drop (start + 1)) = none ∧
          SRunN ⟨env, m, shippedProgram, .u64, scan_stringBodyLoop,
              .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩ nn
            (.step ⟨env', m, shippedProgram, .u64, .ret (some (.num 0 .int)), k⟩)) := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
  intro j env hM hj hI
  rcases scan_string_body_step bs b o start n m k j env hI hj with hcont | hacc | href
  · obtain ⟨nn, j', env', hrun, hjlt, hI', hj'lt⟩ := hcont
    have hM' : (bs.drop (start + 1)).length - j' < M := by omega
    rcases ih ((bs.drop (start + 1)).length - j') hM' j' env' rfl hj'lt hI' with
      ⟨nn', env'', kk, hsome, hrun', hi', hkb⟩ | ⟨nn', env'', hnone, hrun'⟩
    · exact Or.inl ⟨_, env'', kk, hsome, sRunN_append hrun hrun', hi', hkb⟩
    · exact Or.inr ⟨_, env'', hnone, sRunN_append hrun hrun'⟩
  · obtain ⟨nn, env', hrun, hi', hsome⟩ := hacc
    have hkb : start + 1 + (j + 1) ≤ n := by
      obtain ⟨_, hlen', _, _, _, _, _, _, _, _, _, _, _, _⟩ := hI
      have htlen : (bs.drop (start + 1)).length = n - (start + 1) := by
        rw [List.length_drop, hlen']
      omega
    exact Or.inl ⟨_, env', j + 1, hsome, hrun, hi', hkb⟩
  · obtain ⟨nn, env', hrun, hnone⟩ := href
    exact Or.inr ⟨_, env', hnone, hrun⟩

/-! ## The universal `scan_string` run -/

theorem scan_string_run_universal :
    ∀ (bs : List UInt8) (args : List Val) (m : Mem) (k : SCont), scanPre bs args m →
      ∃ (f : SFunc) (v : Val) (m' : Mem),
        shippedProgram.lookup "scan_string" = some f ∧
          scanPost bs args m v m' ∧ BodyRun shippedProgram f args m k v m' := by
  intro bs args m k hpre
  obtain ⟨b, o, start, n, hargs, hlen, hstart, hn64, hn66, hblk, hbytes, hq⟩ := hpre
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "scan_string" = some g := ⟨_, rfl⟩
  have hparams : fn.params = [("p", .ptr .u8), ("start", .u64), ("n", .u64)] := by
    have h : (shippedProgram.lookup "scan_string").map (fun f => f.params) =
        some [("p", .ptr .u8), ("start", .u64), ("n", .u64)] := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "scan_string").map (fun f => f.ret) = some .u64 := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "scan_string" := by simp [bodyOf, hfn]
  let env0 : Env := bindParams fn.params args
  have hp0 : env0 "p" = some (.ptr b o) := by simp [env0, hargs, hparams, bindParams]
  have hst0 : env0 "start" = some (.int (start : Int)) := by
    simp [env0, hargs, hparams, bindParams]
  have hn0 : env0 "n" = some (.int (n : Int)) := by
    simp [env0, hargs, hparams, bindParams]
  have hi0 : env0 "i" = none := by simp [env0, hargs, hparams, bindParams]
  have hstart64 : start < 2 ^ 64 := by omega
  have hn1 : start + 1 < 2 ^ 64 := by omega
  have he1 : evalExpr env0 m (.arith .add (.var "start" .u64) (.num 1 .int) .u64) =
      .ok (.int ((start + 1 : Nat) : Int)) :=
    scan_string_eval_add_var env0 m "start" start 1 hst0 hstart64 (by decide) (by omega)
  have hc1 : Val.cast .u64 .u64 (.int ((start + 1 : Nat) : Int)) =
      .ok (.int ((start + 1 : Nat) : Int)) :=
    scan_string_cast_u64_u64_of _ (scan_string_u64 (start + 1) hn1) (scan_string_norm 64 (start + 1) hn1)
  have he0 : evalExpr env0 m (.num 0 .int) = .ok (.int 0) := rfl
  have hc0 : Val.cast .i32 .u64 (.int 0) = .ok (.int 0) :=
    scan_string_cast_i32_u64_of 0 (scan_string_i32 0 (by decide)) (scan_string_norm 64 0 (by decide))
  let env2 : Env := Env.update (Env.update env0 "i" (.int ((start + 1 : Nat) : Int))) "bad" (.int 0)
  have htlen : (bs.drop (start + 1)).length = n - (start + 1) := by
    rw [List.length_drop, hlen]
  have hie0 : env2 "i" = some (.int ((start + 1 + 0 : Nat) : Int)) := by
    simp [env2, Env.update]
  have hbad0 : env2 "bad" = some (.int 0) := by simp [env2, Env.update]
  have hp2 : env2 "p" = some (.ptr b o) := by simp [env2, Env.update, hp0]
  have hst2 : env2 "start" = some (.int (start : Int)) := by simp [env2, Env.update, hst0]
  have hn2 : env2 "n" = some (.int (n : Int)) := by simp [env2, Env.update, hn0]
  have hmap0 : scanAhead (bs.drop (start + 1)) =
      (scanAhead ((bs.drop (start + 1)).drop 0)).map (fun k => 0 + k) := by
    rw [List.drop_zero]
    cases scanAhead (bs.drop (start + 1)) <;> simp
  have hInv0 : scan_stringInv bs b o start n m 0 env2 m :=
    ⟨rfl, hlen, hstart, hn64, hn66, hblk, hbytes, hp2, hst2, hn2, hie0, hbad0, by omega, hmap0⟩
  have hinit : SRunN ⟨env0, m, shippedProgram, .u64, scan_stringBody, k⟩ 5
      (.step ⟨env2, m, shippedProgram, .u64, .loop scan_stringCond scan_stringBodyLoop, .seq scan_stringRest k⟩) :=
    SRunN.step SStep.seqStep
      (SRunN.step (SStep.declOk he1 hc1 SResume.seq)
        (SRunN.step SStep.seqStep
          (SRunN.step (SStep.declOk he0 hc0 SResume.seq)
            (SRunN.step SStep.seqStep (SRunN.zero _)))))
  by_cases hlt0 : start + 1 < n
  · have h0lt : 0 < (bs.drop (start + 1)).length := by rw [htlen]; omega
    have hcond0 : evalCond env2 m scan_stringCond = .ok true := by
      have h := scan_string_cond_loop env2 m (start + 1 + 0) n 0 hie0 hn2 hbad0
        (by omega) hn64 (by decide)
      have : start + 1 + 0 < n := by omega
      simpa [this] using h
    have hstep0 : SStep ⟨env2, m, shippedProgram, .u64,
          .loop scan_stringCond scan_stringBodyLoop, .seq scan_stringRest k⟩
        (.step ⟨env2, m, shippedProgram, .u64, scan_stringBodyLoop,
          .loop scan_stringCond scan_stringBodyLoop (.seq scan_stringRest k)⟩) :=
      SStep.loopEnter (SResume.loopTrue hcond0)
    rcases scan_string_loop_body bs b o start n m k (bs.drop (start + 1)).length 0 env2
        rfl h0lt hInv0 with ⟨nn, env', kk, hsome, hrun, hi', hkb⟩ | ⟨nn, env', hnone, hrun⟩
    · refine ⟨fn, .int ((start + 1 + kk : Nat) : Int), m, hfn,
        ⟨b, o, start, n, hargs, hlen, Or.inl ⟨kk, hsome, rfl, rfl⟩⟩, ?_⟩
      have hrunEx : ∃ nnAll : Nat,
          SRunN ⟨bindParams fn.params args, m, shippedProgram, fn.ret, fn.body, k⟩ nnAll
            (.step ⟨env', m, shippedProgram, fn.ret, .ret (some (.var "i" .u64)),
              .seq (.ret (some (.num 0 .int))) k⟩) :=
        ⟨_, by
          rw [hret, hbody, scan_string_body_eq]
          exact sRunN_append hinit (sRunN_append (SRunN.step hstep0 (SRunN.zero _)) hrun)⟩
      obtain ⟨nnAll, hrunAll⟩ := hrunEx
      refine BodyRun_of_ret (f := fn) (args := args) (m := m) (k := k)
        (e := .var "i" .u64) (env' := env') (m' := m) (x := start + 1 + kk)
        (kw := .seq (.ret (some (.num 0 .int))) k) hrunAll ?_ ?_ ?_
      · exact fun h => SResumeRet.seq h
      · rw [evalExpr, hi']
      · have hlt : start + 1 + kk < 2 ^ 64 := by omega
        rw [hret]
        exact scan_string_cast_u64_u64_of _ (scan_string_u64 _ hlt) (scan_string_norm 64 _ hlt)
    · refine ⟨fn, .int 0, m, hfn,
        ⟨b, o, start, n, hargs, hlen, Or.inr ⟨hnone, rfl, rfl⟩⟩, ?_⟩
      have hrunEx : ∃ nnAll : Nat,
          SRunN ⟨bindParams fn.params args, m, shippedProgram, fn.ret, fn.body, k⟩ nnAll
            (.step ⟨env', m, shippedProgram, fn.ret, .ret (some (.num 0 .int)), k⟩) :=
        ⟨_, by
          rw [hret, hbody, scan_string_body_eq]
          exact sRunN_append hinit (sRunN_append (SRunN.step hstep0 (SRunN.zero _)) hrun)⟩
      obtain ⟨nnAll, hrunAll⟩ := hrunEx
      refine BodyRun_of_ret (f := fn) (args := args) (m := m) (k := k)
        (e := .num 0 .int) (env' := env') (m' := m) (x := 0) (kw := k) hrunAll ?_ ?_ ?_
      · exact fun h => h
      · rfl
      · rw [hret]
        exact scan_string_cast_i32_u64_of 0 (scan_string_i32 0 (by decide)) (scan_string_norm 64 0 (by decide))
  · -- the loop is never entered
    have hcondF : evalCond env2 m scan_stringCond = .ok false := by
      have h := scan_string_cond_loop env2 m (start + 1 + 0) n 0 hie0 hn2 hbad0
        (by omega) hn64 (by decide)
      have hnlt : ¬ (start + 1 + 0 < n) := by omega
      simpa [hnlt] using h
    have hb2F : evalCond env2 m scan_stringCBad2 = .ok false := by
      have h := scan_string_cond_bad2 env2 m 0 hbad0 (by decide)
      simpa using h
    have htail0 : (bs.drop (start + 1)).length = 0 := by rw [htlen]; omega
    have htailnil : (bs.drop (start + 1)) = [] := List.eq_nil_of_length_eq_zero htail0
    have hnone : scanAhead (bs.drop (start + 1)) = none := by
      rw [htailnil]; exact scan_string_scanAhead_nil
    have hrun0 : SRunN ⟨env2, m, shippedProgram, .u64, .loop scan_stringCond scan_stringBodyLoop,
          .seq scan_stringRest k⟩ 4
        (.step ⟨env2, m, shippedProgram, .u64, .ret (some (.num 0 .int)), k⟩) :=
      SRunN.step (SStep.loopEnter (SResume.loopFalse hcondF SResume.seq))
        (SRunN.step SStep.seqStep
          (SRunN.step (SStep.iteFalse hb2F)
            (SRunN.step (SStep.skipStep SResume.seq) (SRunN.zero _))))
    refine ⟨fn, .int 0, m, hfn,
      ⟨b, o, start, n, hargs, hlen, Or.inr ⟨hnone, rfl, rfl⟩⟩, ?_⟩
    have hrunEx : ∃ nnAll : Nat,
        SRunN ⟨bindParams fn.params args, m, shippedProgram, fn.ret, fn.body, k⟩ nnAll
          (.step ⟨env2, m, shippedProgram, fn.ret, .ret (some (.num 0 .int)), k⟩) :=
      ⟨_, by
        rw [hret, hbody, scan_string_body_eq]
        exact sRunN_append hinit hrun0⟩
    obtain ⟨nnAll, hrunAll⟩ := hrunEx
    refine BodyRun_of_ret (f := fn) (args := args) (m := m) (k := k)
      (e := .num 0 .int) (env' := env2) (m' := m) (x := 0) (kw := k) hrunAll ?_ ?_ ?_
    · exact fun h => h
    · rfl
    · rw [hret]
      exact scan_string_cast_i32_u64_of 0 (scan_string_i32 0 (by decide)) (scan_string_norm 64 0 (by decide))


end ScanStringUniversal

section RfcNumberUniversal

open Sealean.Json.Walk
open Sealean.Contracts

private theorem rfc_get?_cons_zero' (a : UInt8) (l : List UInt8) : (a :: l).get? 0 = some a := by
  simp [List.get?]

private theorem rfc_get?_cons_succ' (a : UInt8) (l : List UInt8) (n : Nat) :
    (a :: l).get? (n + 1) = l.get? n := by
  simp [List.get?]

attribute [local simp] rfc_get?_cons_zero' rfc_get?_cons_succ'

private theorem rfc_isDigitByte_true_iff (c : UInt8) :
    isDigitByte c = true ↔ isDigitNat c.toNat := by
  simp [isDigitByte, isDigitNat]

private theorem rfc_isScalarByte_true_nat (c : UInt8) :
    isScalarByte c = true ↔
      (c ≠ 0x22 ∧ c ≠ 0x2C ∧ c ≠ 0x3A ∧ c ≠ 0x5B ∧ c ≠ 0x5D ∧
        c ≠ 0x7B ∧ c ≠ 0x7D ∧ c ≠ 0x20 ∧ c ≠ 0x09 ∧ c ≠ 0x0A ∧ c ≠ 0x0D) := by
  simp [isScalarByte, Sealean.Json.Stage1.isSpace, Sealean.Json.Stage1.isDelim,
    Sealean.Json.Stage1.isQuote, Bool.not_eq_true, Bool.or_eq_false_iff,
    Bool.eq_false_iff, beq_iff_eq, and_assoc]

/-! ## `digitRun` -/

private theorem rfc_digitRun_cons_pos {c : UInt8} {cs : List UInt8}
    (h : isDigitByte c = true) :
    digitRun (c :: cs) = (c :: (digitRun cs).1, (digitRun cs).2) := by
  simp [digitRun, h]

private theorem rfc_digitRun_cons_neg {c : UInt8} {cs : List UInt8}
    (h : isDigitByte c = false) : digitRun (c :: cs) = ([], c :: cs) := by
  simp [digitRun, h]

private theorem rfc_digitRun_length (l : List UInt8) :
    l.length = (digitRun l).1.length + (digitRun l).2.length := by
  have h := (digitRun_spec l).1
  rw [show l.length = ((digitRun l).1 ++ (digitRun l).2).length from congrArg List.length h]
  rw [List.length_append]

private theorem rfc_digitRun_len_le (l : List UInt8) :
    (digitRun l).1.length ≤ l.length := by
  have h2 := rfc_digitRun_length l
  omega

private theorem rfc_digitRun_append_head {u t : List UInt8}
    (ht : ∀ c, t.get? 0 = some c → isDigitByte c = false) :
    digitRun (u ++ t) = ((digitRun u).1, (digitRun u).2 ++ t) := by
  induction u with
  | nil =>
      cases t with
      | nil => rfl
      | cons c cs =>
          have hc : isDigitByte c = false := ht c rfl
          rw [List.nil_append, rfc_digitRun_cons_neg hc]
          rfl
  | cons a as ih =>
      by_cases ha : isDigitByte a = true
      · rw [List.cons_append, rfc_digitRun_cons_pos ha, rfc_digitRun_cons_pos ha, ih]
      · have ha' : isDigitByte a = false := by simpa using ha
        rw [List.cons_append, rfc_digitRun_cons_neg ha', rfc_digitRun_cons_neg ha']
        rfl

/-! ## `takeWhile` and `runOf` -/

private theorem rfc_take_length_takeWhile (l : List UInt8) (p : UInt8 → Bool) :
    l.take (l.takeWhile p).length = l.takeWhile p := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      by_cases h : p a = true
      · rw [List.takeWhile_cons_of_pos h]
        rw [List.length_cons, List.take_succ_cons, ih]
      · rw [List.takeWhile_cons_of_neg h]
        rfl

private theorem rfc_takeWhile_stop {p : UInt8 → Bool} {l : List UInt8} {k : Nat} {c : UInt8}
    (hk : k = (l.takeWhile p).length) (h : l.get? k = some c) : p c = false := by
  have hsplit : l = l.takeWhile p ++ l.dropWhile p :=
    (List.takeWhile_append_dropWhile).symm
  rw [hsplit] at h
  simp only [List.get?] at h
  rw [List.getElem?_append_right (by omega)] at h
  have hzero : k - (l.takeWhile p).length = 0 := by omega
  rw [hzero] at h
  have hhead : (l.dropWhile p).head? = some c := by
    rw [List.head?_eq_getElem?]
    simpa [List.get?] using h
  have hstop := List.head?_dropWhile_not p l
  rw [hhead] at hstop
  exact hstop

private theorem rfc_runOf_eq_takeWhile (bs : List UInt8) (i : Nat) :
    runOf bs i = (bs.drop i).takeWhile isScalarByte := by
  unfold runOf scalarEnd
  rw [Nat.add_sub_cancel_left]
  exact rfc_take_length_takeWhile _ _

private theorem rfc_takeWhile_scalar (bs : List UInt8) (i : Nat) :
    ∀ c ∈ runOf bs i, isScalarByte c = true := by
  intro c hc
  rw [rfc_runOf_eq_takeWhile] at hc
  exact mem_takeWhile hc

private theorem rfc_drop_runOf_tail (bs : List UInt8) (i : Nat) :
    bs.drop i = runOf bs i ++ bs.drop (scalarEnd bs i) := by
  rw [← List.take_append_drop (scalarEnd bs i - i) (bs.drop i), runOf]
  congr 1
  rw [List.drop_drop]
  congr 1
  have hle : i ≤ scalarEnd bs i := by unfold scalarEnd; omega
  omega

private theorem rfc_tail_nonscalar_head (bs : List UInt8) (i : Nat) :
    ∀ c, (bs.drop (scalarEnd bs i)).get? 0 = some c → isScalarByte c = false := by
  intro c h
  have hlt : scalarEnd bs i < bs.length := by
    by_cases hle : bs.length ≤ scalarEnd bs i
    · rw [List.drop_eq_nil_of_le hle] at h
      exact absurd h (by intro hh; cases hh)
    · omega
  have hd : (bs.drop i).drop (scalarEnd bs i - i) = bs.drop (scalarEnd bs i) := by
    rw [List.drop_drop]
    congr 1
    have hle : i ≤ scalarEnd bs i := by unfold scalarEnd; omega
    omega
  have htake : (bs.drop i).get? (scalarEnd bs i - i) = some c := by
    have h' : ((bs.drop i).drop (scalarEnd bs i - i)).get? 0 = some c := by
      rw [hd]; exact h
    simp only [List.get?] at h' ⊢
    rw [List.getElem?_drop] at h'
    simpa using h'
  have hlen : scalarEnd bs i - i = ((bs.drop i).takeWhile isScalarByte).length := by
    unfold scalarEnd
    omega
  exact rfc_takeWhile_stop (p := isScalarByte) (l := bs.drop i) (k := scalarEnd bs i - i)
    (c := c) hlen htake

/-! ## `scanStop` -/

private theorem rfc_scanStop_digitRun {bs : List UInt8} {b o : Nat} {m : Mem}
    (hbytes : (Assertion.bytes b o bs).holds m) :
    ∀ s, s ≤ bs.length →
      scanStop (byteOf m b o) bs.length s = s + (digitRun (bs.drop s)).1.length := by
  have H : ∀ d, ∀ s, bs.length - s = d → s ≤ bs.length →
      scanStop (byteOf m b o) bs.length s = s + (digitRun (bs.drop s)).1.length := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
        intro s hd hs
        rw [scanStop_def]
        by_cases hcond : s < bs.length ∧ isDigitNat (byteOf m b o s)
        · rw [dif_pos hcond]
          have hcell := hbytes s hcond.1
          have hbo : byteOf m b o s = (bs[s]).toNat := by simp [byteOf, hcell]
          have hdig : isDigitByte (bs[s]) = true := by
            rw [rfc_isDigitByte_true_iff, ← hbo]
            exact hcond.2
          rw [List.drop_eq_getElem_cons hcond.1, rfc_digitRun_cons_pos hdig]
          rw [List.length_cons]
          have hrec := ih (bs.length - (s + 1)) (by omega) (s + 1) rfl (by omega)
          rw [hrec]
          omega
        · rw [dif_neg hcond]
          have hzero : (digitRun (bs.drop s)).1.length = 0 := by
            by_cases hlt : s < bs.length
            · have hcell := hbytes s hlt
              have hbo : byteOf m b o s = (bs[s]).toNat := by simp [byteOf, hcell]
              have hdig : isDigitByte (bs[s]) = false := by
                by_cases h' : isDigitByte (bs[s]) = true
                · exfalso
                  exact hcond ⟨hlt, by rw [hbo]; exact (rfc_isDigitByte_true_iff _).mp h'⟩
                · simpa using h' 
              rw [List.drop_eq_getElem_cons hlt, rfc_digitRun_cons_neg hdig]
              rfl
            · have hnil : bs.drop s = [] := List.drop_eq_nil_of_le (by omega)
              rw [hnil]
              rfl
          rw [hzero]
          omega
  intro s hs
  exact H (bs.length - s) s rfl hs


/-! ## The transcription's environment and body decomposition -/

private def rfc_cNumDigit (l : List UInt8) (k : Nat) : Bool :=
  match l.get? k with
  | some c => isDigitByte c
  | none => false

private def rfc_cNumRunEnd (l : List UInt8) (k : Nat) : Nat :=
  k + (digitRun (l.drop k)).1.length

private def rfc_cNumGuard (l : List UInt8) (k : Nat) : Option Nat :=
  match l.get? k with
  | some c => if isScalarByte c then none else some k
  | none => some k

private def rfc_cNumExpQ (l : List UInt8) : Nat :=
  if l.get? 1 = some 0x2B ∨ l.get? 1 = some 0x2D then 2 else 1

private def rfc_cNumExp (l : List UInt8) : Option Nat :=
  if l.get? 0 = some 0x65 ∨ l.get? 0 = some 0x45 then
    (if rfc_cNumDigit l (rfc_cNumExpQ l) then
      let e3 := rfc_cNumRunEnd l (rfc_cNumExpQ l)
      if e3 = 0 then none else rfc_cNumGuard l e3
    else none)
  else rfc_cNumGuard l 0

private def rfc_cNumTail (l : List UInt8) : Option Nat :=
  if l.get? 0 = some 0x2E then
    (if rfc_cNumDigit l 1 then
      let e2 := rfc_cNumRunEnd l 1
      if e2 = 0 then none
      else match rfc_cNumExp (l.drop e2) with
        | some k => some (e2 + k)
        | none => none
    else none)
  else rfc_cNumExp l

private def rfc_cNumEnd (l : List UInt8) : Option Nat :=
  let s := if l.get? 0 = some 0x2D then 1 else 0
  if rfc_cNumDigit l s then
    let e1 := rfc_cNumRunEnd l s
    if l.get? s = some 0x30 ∧ s + 1 < e1 then none
    else if e1 = 0 then none
    else match rfc_cNumTail (l.drop e1) with
      | some k => some (e1 + k)
      | none => none
  else none

/-- The value the transcription returns for the buffer tail `l` and cursor `i`. -/
private def rfc_cNumVal (l : List UInt8) (i : Nat) : Nat :=
  match rfc_cNumEnd l with
  | some k => i + k
  | none => 0

private def rfc_RfcExpTail (r : List UInt8) : Bool :=
  match expPart? r with
  | some r3 => r3.isEmpty
  | none => false

private def rfc_RfcNumberTail (r : List UInt8) : Bool :=
  match fracPart? r with
  | some r2 => rfc_RfcExpTail r2
  | none => false

/-! ### List facts -/

private theorem rfc_not_some_of_nonscalar {t : List UInt8} {v : UInt8}
    (ht : ∀ c, t.get? 0 = some c → isScalarByte c = false) (hv : isScalarByte v = true) :
    t.get? 0 ≠ some v := by
  intro h
  have hc := ht v h
  rw [hv] at hc
  exact Bool.noConfusion hc

private theorem rfc_not_digit_of_nonscalar {c : UInt8} (h : isScalarByte c = false) :
    isDigitByte c = false := by
  cases hb : isDigitByte c with
  | false => rfl
  | true =>
      have hs : isScalarByte c = true := isScalarByte_of_digit hb
      rw [h] at hs
      exact Bool.noConfusion hs

private theorem rfc_digitrun_rest_scalar {l : List UInt8}
    (hl : ∀ c ∈ l, isScalarByte c = true) :
    ∀ c ∈ (digitRun l).2, isScalarByte c = true := by
  intro c hc
  have hdec := (digitRun_spec l).1
  exact hl c (by rw [hdec]; exact List.mem_append_right _ hc)

private theorem rfc_digitrun_rest_scalar_cons {a : UInt8} {ds : List UInt8}
    (hr : ∀ y ∈ a :: ds, isScalarByte y = true) :
    ∀ y ∈ (digitRun ds).2, isScalarByte y = true := by
  intro y hy
  apply hr
  rw [(digitRun_spec ds).1]
  exact List.mem_cons_of_mem a (List.mem_append_right (digitRun ds).1 hy)

private theorem rfc_cNumDigit_at {x : List UInt8} {k : Nat} {c : UInt8}
    (h : x.get? k = some c) : rfc_cNumDigit x k = isDigitByte c := by
  simp [rfc_cNumDigit, h]

private theorem rfc_cNumDigit_t0_false {x : List UInt8} {k : Nat} {t : List UInt8}
    (hx : x.get? k = t.get? 0) (ht : ∀ c, t.get? 0 = some c → isScalarByte c = false) :
    rfc_cNumDigit x k = false := by
  cases h : t.get? 0 with
  | none => simpa [rfc_cNumDigit, hx, h]
  | some c => simpa [rfc_cNumDigit, hx, h] using rfc_not_digit_of_nonscalar (ht c h)

private theorem rfc_cNumGuard_none {l : List UInt8} {k : Nat} {c : UInt8}
    (h : l.get? k = some c) (hc : isScalarByte c = true) : rfc_cNumGuard l k = none := by
  simp [rfc_cNumGuard, h, hc]

private theorem rfc_cNumGuard_some {l : List UInt8} {k : Nat} (h : l.get? k = none) :
    rfc_cNumGuard l k = some k := by
  simp [rfc_cNumGuard, h]

private theorem rfc_cNumGuard_some' {l : List UInt8} {k : Nat} {c : UInt8}
    (h : l.get? k = some c) (hc : isScalarByte c = false) : rfc_cNumGuard l k = some k := by
  simp [rfc_cNumGuard, h, hc]

/-! ### Parser-shape helper lemmas -/

private theorem rfc_RfcExpTail_expPart {r r3 : List UInt8} (h : expPart? r = some r3) :
    rfc_RfcExpTail r = r3.isEmpty := by
  unfold rfc_RfcExpTail
  rw [h]

private theorem rfc_RfcExpTail_none {r : List UInt8} (h : expPart? r = none) :
    rfc_RfcExpTail r = false := by
  unfold rfc_RfcExpTail
  rw [h]

private theorem rfc_RfcNumberTail_fracPart {r r2 : List UInt8} (h : fracPart? r = some r2) :
    rfc_RfcNumberTail r = rfc_RfcExpTail r2 := by
  unfold rfc_RfcNumberTail
  rw [h]

private theorem rfc_RfcNumberTail_none {r : List UInt8} (h : fracPart? r = none) :
    rfc_RfcNumberTail r = false := by
  unfold rfc_RfcNumberTail
  rw [h]

private theorem rfc_expPart?_e_cons {c : UInt8} {u : List UInt8}
    (hc : (c == 0x65 || c == 0x45) = true) :
    expPart? (c :: u) =
      (let r := digitRun (dropExpSign u)
       if r.1.isEmpty then none else some r.2) := by
  rw [expPart?.eq_1, if_pos hc]

private theorem rfc_expPart?_not_e {c : UInt8} {u : List UInt8}
    (hc : (c == 0x65 || c == 0x45) = false) :
    expPart? (c :: u) = some (c :: u) := by
  rw [expPart?.eq_1, if_neg (by simpa using hc)]

/-! ### The exponent stage -/

private theorem rfc_cNumRunEnd_zero (y : List UInt8) :
    rfc_cNumRunEnd y 0 = (digitRun y).1.length := by
  unfold rfc_cNumRunEnd
  simp

private theorem rfc_cNumRunEnd_one (a : UInt8) (y : List UInt8) :
    rfc_cNumRunEnd (a :: y) 1 = 1 + (digitRun y).1.length := by
  unfold rfc_cNumRunEnd
  simp

private theorem rfc_cNumRunEnd_two (a b : UInt8) (y : List UInt8) :
    rfc_cNumRunEnd (a :: b :: y) 2 = 2 + (digitRun y).1.length := by
  unfold rfc_cNumRunEnd
  simp

private theorem rfc_get?_eq_drop_zero {x : List UInt8} {e : Nat} :
    x.get? e = (x.drop e).get? 0 := by
  simp only [List.get?]
  rw [List.getElem?_drop]
  simp

private theorem rfc_drop_digitRun (u t : List UInt8) :
    (u ++ t).drop (digitRun u).1.length = (digitRun u).2 ++ t := by
  have h : u = (digitRun u).1 ++ (digitRun u).2 := (digitRun_spec u).1
  have hp : digitRun ((digitRun u).1 ++ (digitRun u).2) = digitRun u := by rw [← h]
  rw [h, hp, List.append_assoc, List.drop_append_of_le_length (by omega),
    List.drop_length, List.nil_append]

private theorem rfc_drop_cons_digitRun (a : UInt8) (u t : List UInt8) :
    (a :: (u ++ t)).drop (1 + (digitRun u).1.length) = (digitRun u).2 ++ t := by
  rw [show 1 + (digitRun u).1.length = (digitRun u).1.length + 1 by omega]
  rw [List.drop_succ_cons]
  exact rfc_drop_digitRun u t

private theorem rfc_drop_cons2_digitRun (a b : UInt8) (u t : List UInt8) :
    (a :: b :: (u ++ t)).drop (2 + (digitRun u).1.length) = (digitRun u).2 ++ t := by
  rw [show 2 + (digitRun u).1.length = (1 + (digitRun u).1.length) + 1 by omega]
  rw [List.drop_succ_cons]
  exact rfc_drop_cons_digitRun b u t

private theorem rfc_cNumExp_spec {r t : List UInt8}
    (hr : ∀ c ∈ r, isScalarByte c = true)
    (ht : ∀ c, t.get? 0 = some c → isScalarByte c = false) :
    rfc_cNumExp (r ++ t) = if rfc_RfcExpTail r then some r.length else none := by
  rcases r with _ | ⟨c, cs⟩
  · have hne : ¬ ((([] : List UInt8) ++ t).get? 0 = some 0x65 ∨
        (([] : List UInt8) ++ t).get? 0 = some 0x45) := by
      rintro (h | h)
      · exact rfc_not_some_of_nonscalar ht isScalarByte_e h
      · exact rfc_not_some_of_nonscalar ht isScalarByte_E h
    rw [rfc_cNumExp, if_neg hne]
    have hR : rfc_RfcExpTail ([] : List UInt8) = true := by
      rw [rfc_RfcExpTail_expPart (r := []) (r3 := []) rfl]
      rfl
    rw [hR]
    change rfc_cNumGuard t 0 = some 0
    cases h0 : t.get? 0 with
    | none => exact rfc_cNumGuard_some h0
    | some d => exact rfc_cNumGuard_some' h0 (ht d h0)
  · have hx0 : (c :: cs ++ t).get? 0 = some c := rfl
    by_cases hc : c = 0x65 ∨ c = 0x45
    · have hbeq : (c == 0x65 || c == 0x45) = true := by
        rcases hc with h | h <;> subst h <;> rfl
      have hcond : ((c :: cs ++ t).get? 0 = some 0x65 ∨
          (c :: cs ++ t).get? 0 = some 0x45) := by
        rw [hx0]
        simpa using hc
      rw [rfc_cNumExp, if_pos hcond]
      have hpart0 := rfc_expPart?_e_cons (c := c) (u := cs) hbeq
      cases cs with
      | nil =>
          have hx1 : (c :: ([] : List UInt8) ++ t).get? 1 = t.get? 0 := by
            show ((c :: ([] : List UInt8)) ++ t).get? 1 = t.get? 0
            simp
          have hnosign : ¬ ((c :: ([] : List UInt8) ++ t).get? 1 = some 0x2B ∨
              (c :: ([] : List UInt8) ++ t).get? 1 = some 0x2D) := by
            rw [hx1]
            rintro (h | h)
            · exact rfc_not_some_of_nonscalar ht isScalarByte_plus h
            · exact rfc_not_some_of_nonscalar ht isScalarByte_minus h
          have hq : rfc_cNumExpQ (c :: ([] : List UInt8) ++ t) = 1 := by
            rw [rfc_cNumExpQ, if_neg hnosign]
          have hdig : rfc_cNumDigit (c :: ([] : List UInt8) ++ t) 1 = false :=
            rfc_cNumDigit_t0_false hx1 ht
          have hdn : ¬ (rfc_cNumDigit (c :: ([] : List UInt8) ++ t) 1 = true) := by
            rw [hdig]; decide
          have hpart : expPart? (c :: ([] : List UInt8)) = none := by
            rw [hpart0]
            simp [dropExpSign, digitRun]
          have hR := rfc_RfcExpTail_none hpart
          rw [hq, if_neg hdn, hR]
          rfl
      | cons d ds =>
          have hx1 : (c :: d :: ds ++ t).get? 1 = (d :: ds ++ t).get? 0 := rfl
          by_cases hsign : d = 0x2B ∨ d = 0x2D
          · have hx1' : (c :: d :: ds ++ t).get? 1 = some d := rfl
            have hcond2 : ((c :: d :: ds ++ t).get? 1 = some 0x2B ∨
                (c :: d :: ds ++ t).get? 1 = some 0x2D) := by
              rw [hx1']
              rcases hsign with h | h
              · left; rw [h]
              · right; rw [h]
            have hq : rfc_cNumExpQ (c :: d :: ds ++ t) = 2 := by
              rw [rfc_cNumExpQ, if_pos hcond2]
            have hdrop : dropExpSign (d :: ds) = ds := by
              rcases hsign with h | h <;> subst h <;> rfl
            cases ds with
            | nil =>
                have hx2 : (c :: d :: ([] : List UInt8) ++ t).get? 2 = t.get? 0 := by
                  show ((c :: d :: ([] : List UInt8)) ++ t).get? 2 = t.get? 0
                  simp
                have hdig : rfc_cNumDigit (c :: d :: ([] : List UInt8) ++ t) 2 = false :=
                  rfc_cNumDigit_t0_false hx2 ht
                have hdn : ¬ (rfc_cNumDigit (c :: d :: ([] : List UInt8) ++ t) 2 = true) := by
                  rw [hdig]; decide
                have hpart : expPart? (c :: d :: ([] : List UInt8)) = none := by
                  rw [hpart0, hdrop]
                  simp [digitRun]
                have hR := rfc_RfcExpTail_none hpart
                rw [hq, if_neg hdn, hR]
                rfl
            | cons d2 ds2 =>
                have hx2 : (c :: d :: d2 :: ds2 ++ t).get? 2 =
                    (d2 :: ds2 ++ t).get? 0 := rfl
                by_cases hd2 : isDigitByte d2 = true
                · have hdig : rfc_cNumDigit (c :: d :: d2 :: ds2 ++ t) 2 = true := by
                    rw [rfc_cNumDigit_at hx2]
                    exact hd2
                  have he3 : rfc_cNumRunEnd (c :: d :: d2 :: ds2 ++ t) 2 =
                      2 + (digitRun (d2 :: ds2)).1.length := by
                    rw [show c :: d :: d2 :: ds2 ++ t = c :: d :: ((d2 :: ds2) ++ t) by rfl]
                    rw [rfc_cNumRunEnd_two, rfc_digitRun_append_head (fun c h => rfc_not_digit_of_nonscalar (ht c h))]
                    try simp
                  have hpos : 2 + (digitRun (d2 :: ds2)).1.length ≠ 0 := by omega
                  have hpart : expPart? (c :: d :: d2 :: ds2) = some (digitRun (d2 :: ds2)).2 := by
                    rw [hpart0, hdrop, rfc_digitRun_cons_pos hd2]
                    simp
                  have hR := rfc_RfcExpTail_expPart hpart
                  rw [hq, if_pos hdig]
                  try dsimp only
                  rw [he3, if_neg hpos]
                  have hget : (c :: d :: d2 :: ds2 ++ t).get? (2 + (digitRun (d2 :: ds2)).1.length) =
                      ((digitRun (d2 :: ds2)).2 ++ t).get? 0 := by
                    rw [rfc_get?_eq_drop_zero]
                    rw [show c :: d :: d2 :: ds2 ++ t = c :: d :: ((d2 :: ds2) ++ t) by rfl]
                    rw [rfc_drop_cons2_digitRun c d (d2 :: ds2) t]
                  have hrlen : (c :: d :: d2 :: ds2).length =
                      2 + (digitRun (d2 :: ds2)).1.length + (digitRun (d2 :: ds2)).2.length := by
                    have hsplit := rfc_digitRun_length (d2 :: ds2)
                    show (d2 :: ds2).length + 1 + 1 = 2 + (digitRun (d2 :: ds2)).1.length + (digitRun (d2 :: ds2)).2.length
                    omega
                  rw [hR]
                  by_cases hemp : (digitRun (d2 :: ds2)).2 = []
                  · have hget' : (c :: d :: d2 :: ds2 ++ t).get? (2 + (digitRun (d2 :: ds2)).1.length) =
                        t.get? 0 := by
                      rw [hget, hemp]; rfl
                    have hguard : rfc_cNumGuard (c :: d :: d2 :: ds2 ++ t)
                        (2 + (digitRun (d2 :: ds2)).1.length) =
                        some (2 + (digitRun (d2 :: ds2)).1.length) := by
                      cases h0 : t.get? 0 with
                      | none => exact rfc_cNumGuard_some (by rw [hget']; exact h0)
                      | some e' =>
                          exact rfc_cNumGuard_some' (by rw [hget']; exact h0)
                            (ht e' h0)
                    rw [hguard, hemp]
                    simp [hrlen, hemp]
                  · have hmem : ∃ c3 cs3, (digitRun (d2 :: ds2)).2 = c3 :: cs3 := by
                      cases h : (digitRun (d2 :: ds2)).2 with
                      | nil => exact absurd h hemp
                      | cons c3 cs3 => exact ⟨c3, cs3, rfl⟩
                    obtain ⟨c3, cs3, hr3⟩ := hmem
                    have hget' : (c :: d :: d2 :: ds2 ++ t).get? (2 + (digitRun (d2 :: ds2)).1.length) =
                        some c3 := by
                      rw [hget, hr3]; rfl
                    have hc3 : isScalarByte c3 = true := by
                      have hmem2 : c3 ∈ (d2 :: ds2) := by
                        rw [(digitRun_spec (d2 :: ds2)).1, hr3]
                        exact List.mem_append_right _ (List.mem_cons_self ..)
                      exact hr c3
                        (List.mem_cons_of_mem c (List.mem_cons_of_mem d hmem2))
                    have hguard : rfc_cNumGuard (c :: d :: d2 :: ds2 ++ t)
                        (2 + (digitRun (d2 :: ds2)).1.length) = none :=
                      rfc_cNumGuard_none hget' hc3
                    have hempf : ((digitRun (d2 :: ds2)).2).isEmpty = false := by
                      cases h : (digitRun (d2 :: ds2)).2 with
                      | nil => exact absurd h hemp
                      | cons _ _ => rfl
                    rw [hguard, hempf]
                    rfl
                · have hd2' : isDigitByte d2 = false := by simpa using hd2
                  have hdig : rfc_cNumDigit (c :: d :: d2 :: ds2 ++ t) 2 = false := by
                    rw [rfc_cNumDigit_at hx2]
                    exact hd2'
                  have hdn : ¬ (rfc_cNumDigit (c :: d :: d2 :: ds2 ++ t) 2 = true) := by
                    rw [hdig]; decide
                  have hpart : expPart? (c :: d :: d2 :: ds2) = none := by
                    rw [hpart0, hdrop, rfc_digitRun_cons_neg hd2']
                    simp
                  have hR := rfc_RfcExpTail_none hpart
                  rw [hq, if_neg hdn, hR]
                  rfl
          · have hnosign : ¬ ((c :: d :: ds ++ t).get? 1 = some 0x2B ∨
                (c :: d :: ds ++ t).get? 1 = some 0x2D) := by
              rw [hx1]
              rintro (h | h)
              · exact hsign (Or.inl (by simpa using h))
              · exact hsign (Or.inr (by simpa using h))
            have hq : rfc_cNumExpQ (c :: d :: ds ++ t) = 1 := by
              rw [rfc_cNumExpQ, if_neg hnosign]
            have hdrop : dropExpSign (d :: ds) = d :: ds := by
              have hp : d ≠ 0x2B := fun h => hsign (Or.inl h)
              have hm : d ≠ 0x2D := fun h => hsign (Or.inr h)
              simp [dropExpSign, hp, hm]
            by_cases hd : isDigitByte d = true
            · have hdig : rfc_cNumDigit (c :: d :: ds ++ t) 1 = true := by
                rw [rfc_cNumDigit_at hx1]
                exact hd
              have he3 : rfc_cNumRunEnd (c :: d :: ds ++ t) 1 =
                  1 + (digitRun (d :: ds)).1.length := by
                rw [show c :: d :: ds ++ t = c :: ((d :: ds) ++ t) by rfl]
                rw [rfc_cNumRunEnd_one, rfc_digitRun_append_head (fun c h => rfc_not_digit_of_nonscalar (ht c h))]
                try simp
              have hpos : 1 + (digitRun (d :: ds)).1.length ≠ 0 := by omega
              have hpart : expPart? (c :: d :: ds) = some (digitRun (d :: ds)).2 := by
                rw [hpart0, hdrop, rfc_digitRun_cons_pos hd]
                simp
              have hR := rfc_RfcExpTail_expPart hpart
              rw [hq, if_pos hdig]
              try dsimp only
              rw [he3, if_neg hpos]
              have hget : (c :: d :: ds ++ t).get? (1 + (digitRun (d :: ds)).1.length) =
                  ((digitRun (d :: ds)).2 ++ t).get? 0 := by
                rw [rfc_get?_eq_drop_zero]
                rw [show c :: d :: ds ++ t = c :: ((d :: ds) ++ t) by rfl]
                rw [rfc_drop_cons_digitRun c (d :: ds) t]
              have hrlen : (c :: d :: ds).length =
                  1 + (digitRun (d :: ds)).1.length + (digitRun (d :: ds)).2.length := by
                have hsplit := rfc_digitRun_length (d :: ds)
                show (d :: ds).length + 1 = 1 + (digitRun (d :: ds)).1.length + (digitRun (d :: ds)).2.length
                omega
              rw [hR]
              by_cases hemp : (digitRun (d :: ds)).2 = []
              · have hget' : (c :: d :: ds ++ t).get? (1 + (digitRun (d :: ds)).1.length) =
                    t.get? 0 := by
                  rw [hget, hemp]; rfl
                have hguard : rfc_cNumGuard (c :: d :: ds ++ t)
                    (1 + (digitRun (d :: ds)).1.length) =
                    some (1 + (digitRun (d :: ds)).1.length) := by
                  cases h0 : t.get? 0 with
                  | none => exact rfc_cNumGuard_some (by rw [hget']; exact h0)
                  | some e' =>
                      exact rfc_cNumGuard_some' (by rw [hget']; exact h0)
                        (ht e' h0)
                rw [hguard, hemp]
                simp [hrlen, hemp]
              · have hmem : ∃ c3 cs3, (digitRun (d :: ds)).2 = c3 :: cs3 := by
                  cases h : (digitRun (d :: ds)).2 with
                  | nil => exact absurd h hemp
                  | cons c3 cs3 => exact ⟨c3, cs3, rfl⟩
                obtain ⟨c3, cs3, hr3⟩ := hmem
                have hget' : (c :: d :: ds ++ t).get? (1 + (digitRun (d :: ds)).1.length) =
                    some c3 := by
                  rw [hget, hr3]; rfl
                have hc3 : isScalarByte c3 = true := by
                  have hmem2 : c3 ∈ (d :: ds) := by
                    rw [(digitRun_spec (d :: ds)).1, hr3]
                    exact List.mem_append_right _ (List.mem_cons_self ..)
                  exact hr c3 (List.mem_cons_of_mem c hmem2)
                have hguard : rfc_cNumGuard (c :: d :: ds ++ t)
                    (1 + (digitRun (d :: ds)).1.length) = none :=
                  rfc_cNumGuard_none hget' hc3
                have hempf : ((digitRun (d :: ds)).2).isEmpty = false := by
                  cases h : (digitRun (d :: ds)).2 with
                  | nil => exact absurd h hemp
                  | cons _ _ => rfl
                rw [hguard, hempf]
                rfl
            · have hd' : isDigitByte d = false := by simpa using hd
              have hdig : rfc_cNumDigit (c :: d :: ds ++ t) 1 = false := by
                rw [rfc_cNumDigit_at hx1]
                exact hd'
              have hdn : ¬ (rfc_cNumDigit (c :: d :: ds ++ t) 1 = true) := by
                rw [hdig]; decide
              have hpart : expPart? (c :: d :: ds) = none := by
                rw [hpart0, hdrop, rfc_digitRun_cons_neg hd']
                simp
              have hR := rfc_RfcExpTail_none hpart
              rw [hq, if_neg hdn, hR]
              rfl
    · have hbeq : (c == 0x65 || c == 0x45) = false := by
        rw [Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff]
        exact ⟨fun h => hc (Or.inl (beq_iff_eq.mp h)),
          fun h => hc (Or.inr (beq_iff_eq.mp h))⟩
      have hcond : ¬ ((c :: cs ++ t).get? 0 = some 0x65 ∨
          (c :: cs ++ t).get? 0 = some 0x45) := by
        rw [hx0]
        simpa using hc
      rw [rfc_cNumExp, if_neg hcond]
      have hcscalar : isScalarByte c = true := hr c (by simp)
      have hx0' : (c :: cs ++ t).get? 0 = some c := hx0
      have hguard : rfc_cNumGuard (c :: cs ++ t) 0 = none := rfc_cNumGuard_none hx0' hcscalar
      have hpart : expPart? (c :: cs) = some (c :: cs) := rfc_expPart?_not_e hbeq
      have hR := rfc_RfcExpTail_expPart hpart
      rw [hguard, hR]
      simp

/-! ### The fraction stage -/

private theorem rfc_fracPart?_dot_cons {u : List UInt8} :
    fracPart? (0x2E :: u) =
      (let r := digitRun u
       if r.1.isEmpty then none else some r.2) := by
  rw [fracPart?.eq_1]

private theorem rfc_fracPart?_not_dot {c : UInt8} {u : List UInt8} (hc : c ≠ 0x2E) :
    fracPart? (c :: u) = some (c :: u) := by
  rw [fracPart?.eq_2 (c :: u) (by
    intro cs heq
    exact hc (by injection heq))]

private theorem rfc_cNumTail_spec {r t : List UInt8}
    (hr : ∀ c ∈ r, isScalarByte c = true)
    (ht : ∀ c, t.get? 0 = some c → isScalarByte c = false) :
    rfc_cNumTail (r ++ t) = if rfc_RfcNumberTail r then some r.length else none := by
  rcases r with _ | ⟨c, cs⟩
  · have hne : ¬ (([] : List UInt8) ++ t).get? 0 = some 0x2E :=
      rfc_not_some_of_nonscalar ht isScalarByte_dot
    rw [rfc_cNumTail, if_neg hne]
    have hpart : fracPart? ([] : List UInt8) = some [] := rfl
    have hR := rfc_RfcNumberTail_fracPart hpart
    rw [hR]
    have hE : rfc_RfcExpTail ([] : List UInt8) = true := by
      rw [rfc_RfcExpTail_expPart (r := []) (r3 := []) rfl]
      rfl
    have hE2 := rfc_cNumExp_spec (r := ([] : List UInt8)) (t := t) (by simp) ht
    rw [hE2, hE]
    try simp
  · have hx0 : (c :: cs ++ t).get? 0 = some c := rfl
    by_cases hdot : c = 0x2E
    · subst hdot
      have hcond : ((0x2E :: cs ++ t).get? 0 = some 0x2E) := rfl
      rw [rfc_cNumTail, if_pos hcond]
      cases cs with
      | nil =>
          have hx1 : (0x2E :: ([] : List UInt8) ++ t).get? 1 = t.get? 0 := by
            show ((0x2E :: ([] : List UInt8)) ++ t).get? 1 = t.get? 0
            simp
          have hdig : rfc_cNumDigit (0x2E :: ([] : List UInt8) ++ t) 1 = false :=
            rfc_cNumDigit_t0_false hx1 ht
          have hdn : ¬ (rfc_cNumDigit (0x2E :: ([] : List UInt8) ++ t) 1 = true) := by
            rw [hdig]; decide
          have hpart : fracPart? (0x2E :: ([] : List UInt8)) = none := by
            rw [rfc_fracPart?_dot_cons]
            simp [digitRun]
          have hR := rfc_RfcNumberTail_none hpart
          rw [if_neg hdn, hR]
          rfl
      | cons d ds =>
          by_cases hd : isDigitByte d = true
          · have hdig : rfc_cNumDigit (0x2E :: d :: ds ++ t) 1 = true := by
              rw [rfc_cNumDigit_at (x := (0x2E :: d :: ds ++ t)) (k := 1) rfl]
              exact hd
            have he2 : rfc_cNumRunEnd (0x2E :: d :: ds ++ t) 1 =
                1 + (digitRun (d :: ds)).1.length := by
              rw [show 0x2E :: d :: ds ++ t = 0x2E :: ((d :: ds) ++ t) by rfl]
              rw [rfc_cNumRunEnd_one,
                rfc_digitRun_append_head (fun c h => rfc_not_digit_of_nonscalar (ht c h))]
              try simp
            have hpos : 1 + (digitRun (d :: ds)).1.length ≠ 0 := by omega
            have hpart : fracPart? (0x2E :: d :: ds) = some (digitRun (d :: ds)).2 := by
              rw [rfc_fracPart?_dot_cons, rfc_digitRun_cons_pos hd]
              simp
            have hR := rfc_RfcNumberTail_fracPart hpart
            rw [if_pos hdig]
            try dsimp only
            rw [he2, if_neg hpos]
            have hdrop : (0x2E :: d :: ds ++ t).drop
                (1 + (digitRun (d :: ds)).1.length) = (digitRun (d :: ds)).2 ++ t := by
              rw [show 0x2E :: d :: ds ++ t = 0x2E :: ((d :: ds) ++ t) by rfl]
              exact rfc_drop_cons_digitRun 0x2E (d :: ds) t
            rw [hdrop]
            rw [rfc_cNumExp_spec (r := (digitRun (d :: ds)).2) (t := t)
              (rfc_digitrun_rest_scalar_cons (a := 0x2E) hr) ht]
            rw [hR]
            have hrlen : (0x2E :: d :: ds).length =
                1 + (digitRun (d :: ds)).1.length + (digitRun (d :: ds)).2.length := by
              have h2 := rfc_digitRun_length (d :: ds)
              show (d :: ds).length + 1 = 1 + (digitRun (d :: ds)).1.length + (digitRun (d :: ds)).2.length
              omega
            by_cases hE : rfc_RfcExpTail (digitRun (d :: ds)).2
            · rw [if_pos hE, if_pos hE]
              try simp [hrlen]
            · rw [if_neg hE, if_neg hE]
              try rfl
          · have hd' : isDigitByte d = false := by simpa using hd
            have hdig : rfc_cNumDigit (0x2E :: d :: ds ++ t) 1 = false := by
              rw [rfc_cNumDigit_at (x := (0x2E :: d :: ds ++ t)) (k := 1) rfl]
              exact hd'
            have hdn : ¬ (rfc_cNumDigit (0x2E :: d :: ds ++ t) 1 = true) := by
              rw [hdig]; decide
            have hpart : fracPart? (0x2E :: d :: ds) = none := by
              rw [rfc_fracPart?_dot_cons, rfc_digitRun_cons_neg hd']
              simp
            have hR := rfc_RfcNumberTail_none hpart
            rw [if_neg hdn, hR]
            rfl
    · have hcond : ¬ ((c :: cs ++ t).get? 0 = some 0x2E) := by
        rw [hx0]; simp [hdot]
      rw [rfc_cNumTail, if_neg hcond]
      have hpart : fracPart? (c :: cs) = some (c :: cs) := rfc_fracPart?_not_dot hdot
      have hR := rfc_RfcNumberTail_fracPart hpart
      rw [hR, rfc_cNumExp_spec (r := c :: cs) (t := t) hr ht]

/-! ### The integer stage -/

private theorem rfc_intPart?_head_digit {d : UInt8} {ds : List UInt8}
    (hd : isDigitByte d = true) :
    intPart? (d :: ds) =
      (if (digitRun ds).1.length = 0 ∨ d ≠ 0x30 then
        some (digitRun (d :: ds)).2 else none) := by
  rw [intPart?.eq_1, rfc_digitRun_cons_pos hd]
  simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, List.length_cons,
    List.head?_cons]
  by_cases h1 : (digitRun ds).1.length = 0 <;> by_cases h2 : d = 0x30 <;> simp [h1, h2]

private theorem rfc_intPart?_head_nondigit {d : UInt8} {ds : List UInt8}
    (hd : isDigitByte d = false) : intPart? (d :: ds) = none := by
  rw [intPart?.eq_1, rfc_digitRun_cons_neg hd]
  simp

private theorem rfc_intPart?_head_digit_none {d : UInt8} {ds : List UInt8}
    (hd : isDigitByte d = true) (h : d = 0x30 ∧ 0 < (digitRun ds).1.length) :
    intPart? (d :: ds) = none := by
  rw [rfc_intPart?_head_digit hd]
  have hlen : (digitRun ds).1.length ≠ 0 := by omega
  simp [h.1, hlen]

private theorem rfc_intPart?_head_digit_some {d : UInt8} {ds : List UInt8}
    (hd : isDigitByte d = true)
    (h : ¬ (d = 0x30 ∧ 0 < (digitRun ds).1.length)) :
    intPart? (d :: ds) = some (digitRun (d :: ds)).2 := by
  rw [rfc_intPart?_head_digit hd]
  have hc : (digitRun ds).1.length = 0 ∨ d ≠ 0x30 := by
    by_cases h1 : d = 0x30
    · have hnot : ¬ 0 < (digitRun ds).1.length := fun hp => h ⟨h1, hp⟩
      omega
    · exact Or.inr h1
  rw [if_pos hc]

private theorem rfc_intPart?_nil : intPart? ([] : List UInt8) = none := by
  rw [intPart?.eq_1]
  simp [digitRun]

private theorem rfc_RfcNumber_eq_tail {l r1 : List UInt8}
    (h : intPart? (dropSign l) = some r1) : RfcNumber l = rfc_RfcNumberTail r1 := by
  unfold RfcNumber rfc_RfcNumberTail rfc_RfcExpTail
  rw [h]
  simp only [Option.bind]
  cases hf : fracPart? r1 with
  | none => simp [hf]
  | some r2 =>
      cases he : expPart? r2 with
      | none => simp [hf, he]
      | some r3 => simp [hf, he]

private theorem rfc_RfcNumber_eq_false {l : List UInt8}
    (h : intPart? (dropSign l) = none) : RfcNumber l = false := by
  unfold RfcNumber
  rw [h]
  simp

private theorem rfc_dropSign_minus (cs : List UInt8) : dropSign (0x2D :: cs) = cs := rfl

private theorem rfc_dropSign_other {c : UInt8} {cs : List UInt8} (h : c ≠ 0x2D) :
    dropSign (c :: cs) = c :: cs := by
  rw [dropSign]
  simp [h]

private theorem rfc_cNumEnd_spec {r t : List UInt8}
    (hr : ∀ c ∈ r, isScalarByte c = true)
    (ht : ∀ c, t.get? 0 = some c → isScalarByte c = false) :
    rfc_cNumEnd (r ++ t) = if RfcNumber r then some r.length else none := by
  rcases r with _ | ⟨c, cs⟩
  · have hne : ¬ (([] : List UInt8) ++ t).get? 0 = some 0x2D :=
      rfc_not_some_of_nonscalar ht isScalarByte_minus
    rw [rfc_cNumEnd, if_neg hne]
    dsimp only
    have hdig : rfc_cNumDigit ([] ++ t) 0 = false := rfc_cNumDigit_t0_false (by simp) ht
    have hdn : ¬ (rfc_cNumDigit ([] ++ t) 0 = true) := by rw [hdig]; decide
    rw [if_neg hdn]
    have hpart : intPart? (dropSign ([] : List UInt8)) = none := rfc_intPart?_nil
    have hR := rfc_RfcNumber_eq_false hpart
    rw [hR]
    rfl
  · have hx0 : (c :: cs ++ t).get? 0 = some c := rfl
    by_cases hminus : c = 0x2D
    · subst hminus
      have hcond : ((0x2D :: cs ++ t).get? 0 = some 0x2D) := rfl
      rw [rfc_cNumEnd, if_pos hcond]
      dsimp only
      have hsign : dropSign (0x2D :: cs) = cs := rfc_dropSign_minus cs
      cases cs with
      | nil =>
          have hx1 : (0x2D :: ([] : List UInt8) ++ t).get? 1 = t.get? 0 := by
            show ((0x2D :: ([] : List UInt8)) ++ t).get? 1 = t.get? 0
            simp
          have hdig : rfc_cNumDigit (0x2D :: ([] : List UInt8) ++ t) 1 = false :=
            rfc_cNumDigit_t0_false hx1 ht
          have hdn : ¬ (rfc_cNumDigit (0x2D :: ([] : List UInt8) ++ t) 1 = true) := by
            rw [hdig]; decide
          rw [if_neg hdn]
          have hpart : intPart? (dropSign (0x2D :: ([] : List UInt8))) = none := by
            rw [hsign]
            exact rfc_intPart?_nil
          have hR := rfc_RfcNumber_eq_false hpart
          rw [hR]
          rfl
      | cons d ds =>
          have hx1 : (0x2D :: d :: ds ++ t).get? 1 = some d := rfl
          have hdgb : rfc_cNumDigit (0x2D :: d :: ds ++ t) 1 = isDigitByte d := rfc_cNumDigit_at hx1
          by_cases hd : isDigitByte d = true
          · have hdig : rfc_cNumDigit (0x2D :: d :: ds ++ t) 1 = true := by rw [hdgb, hd]
            have he1 : rfc_cNumRunEnd (0x2D :: d :: ds ++ t) 1 =
                1 + (digitRun (d :: ds)).1.length := by
              rw [show 0x2D :: d :: ds ++ t = 0x2D :: ((d :: ds) ++ t) by rfl]
              rw [rfc_cNumRunEnd_one,
                rfc_digitRun_append_head (fun c h => rfc_not_digit_of_nonscalar (ht c h))]
              try simp
            have hpart := rfc_intPart?_head_digit (d := d) (ds := ds) hd
            rw [if_pos hdig]
            try dsimp only
            have hlead : ((0x2D :: d :: ds ++ t).get? 1 = some 0x30 ∧
                1 + 1 < rfc_cNumRunEnd (0x2D :: d :: ds ++ t) 1) ↔
                (d = 0x30 ∧ 0 < (digitRun ds).1.length) := by
              rw [hx1, he1, rfc_digitRun_cons_pos hd]
              simp only [List.length_cons]
              constructor
              · rintro ⟨h1, h2⟩
                exact ⟨by simpa using h1, by omega⟩
              · rintro ⟨h1, h2⟩
                exact ⟨by simp [h1], by omega⟩
            by_cases hld : d = 0x30 ∧ 0 < (digitRun ds).1.length
            · rw [if_pos (hlead.mpr hld)]
              have hint : intPart? (d :: ds) = none := rfc_intPart?_head_digit_none hd hld
              have hR := rfc_RfcNumber_eq_false (by rw [hsign]; exact hint)
              rw [hR]
              rfl
            · rw [if_neg (by intro h; exact hld (hlead.mp h)), he1]
              have he1pos : 1 + (digitRun (d :: ds)).1.length ≠ 0 := by omega
              rw [if_neg he1pos]
              have hint : intPart? (d :: ds) = some (digitRun (d :: ds)).2 :=
                rfc_intPart?_head_digit_some hd hld
              have hR := rfc_RfcNumber_eq_tail (l := 0x2D :: d :: ds)
                (r1 := (digitRun (d :: ds)).2) (by rw [hsign]; exact hint)
              have hdrop : (0x2D :: d :: ds ++ t).drop
                  (1 + (digitRun (d :: ds)).1.length) = (digitRun (d :: ds)).2 ++ t := by
                rw [show 0x2D :: d :: ds ++ t = 0x2D :: ((d :: ds) ++ t) by rfl]
                exact rfc_drop_cons_digitRun 0x2D (d :: ds) t
              rw [hdrop]
              rw [rfc_cNumTail_spec (r := (digitRun (d :: ds)).2) (t := t)
                (rfc_digitrun_rest_scalar_cons (a := 0x2D) hr) ht]
              rw [hR]
              have hrlen : (0x2D :: d :: ds).length =
                  1 + (digitRun (d :: ds)).1.length + (digitRun (d :: ds)).2.length := by
                have h2 := rfc_digitRun_length (d :: ds)
                show (d :: ds).length + 1 = 1 + (digitRun (d :: ds)).1.length + (digitRun (d :: ds)).2.length
                omega
              by_cases hT : rfc_RfcNumberTail (digitRun (d :: ds)).2
              · rw [if_pos hT, if_pos hT]
                try simp [hrlen]
              · rw [if_neg hT, if_neg hT]
                try rfl
          · have hd' : isDigitByte d = false := by simpa using hd
            have hdig : rfc_cNumDigit (0x2D :: d :: ds ++ t) 1 = false := by rw [hdgb, hd']
            have hdn : ¬ (rfc_cNumDigit (0x2D :: d :: ds ++ t) 1 = true) := by
              rw [hdig]; decide
            rw [if_neg hdn]
            have hpart : intPart? (d :: ds) = none := rfc_intPart?_head_nondigit hd'
            have hR := rfc_RfcNumber_eq_false (by rw [hsign]; exact hpart)
            rw [hR]
            rfl
    · have hcond : ¬ ((c :: cs ++ t).get? 0 = some 0x2D) := by
        rw [hx0]; simp [hminus]
      rw [rfc_cNumEnd, if_neg hcond]
      dsimp only
      have hsign : dropSign (c :: cs) = c :: cs := rfc_dropSign_other hminus
      have hdgb : rfc_cNumDigit (c :: cs ++ t) 0 = isDigitByte c := rfc_cNumDigit_at rfl
      by_cases hd : isDigitByte c = true
      · have hdig : rfc_cNumDigit (c :: cs ++ t) 0 = true := by rw [hdgb, hd]
        have hpart := rfc_intPart?_head_digit (d := c) (ds := cs) hd
        rw [if_pos hdig]
        try dsimp only
        cases cs with
        | nil =>
            have hdlen : (digitRun (c :: ([] : List UInt8))).1.length = 1 := by
              rw [rfc_digitRun_cons_pos hd]
              rfl
            have he1 : rfc_cNumRunEnd (c :: ([] : List UInt8) ++ t) 0 = 1 := by
              rw [rfc_cNumRunEnd_zero]
              rw [show c :: ([] : List UInt8) ++ t = (c :: ([] : List UInt8)) ++ t by rfl]
              rw [rfc_digitRun_append_head (fun c h => rfc_not_digit_of_nonscalar (ht c h)), hdlen]
            have hlead : ((c :: ([] : List UInt8) ++ t).get? 0 = some 0x30 ∧
                0 + 1 < rfc_cNumRunEnd (c :: ([] : List UInt8) ++ t) 0) ↔
                (c = 0x30 ∧ 0 < (digitRun ([] : List UInt8)).1.length) := by
              rw [he1]
              simp [digitRun]
            by_cases hld : c = 0x30 ∧ 0 < (digitRun ([] : List UInt8)).1.length
            · rw [if_pos (hlead.mpr hld)]
              have hint : intPart? (c :: ([] : List UInt8)) = none :=
                rfc_intPart?_head_digit_none hd hld
              have hR := rfc_RfcNumber_eq_false (by rw [hsign]; exact hint)
              rw [hR]
              rfl
            · rw [if_neg (by intro h; exact hld (hlead.mp h)), he1]
              have he1pos : (1 : Nat) ≠ 0 := by decide
              rw [if_neg he1pos]
              have hint : intPart? (c :: ([] : List UInt8)) =
                  some (digitRun (c :: ([] : List UInt8))).2 :=
                rfc_intPart?_head_digit_some hd hld
              have hR := rfc_RfcNumber_eq_tail (l := c :: ([] : List UInt8))
                (r1 := (digitRun (c :: ([] : List UInt8))).2)
                (by rw [hsign]; exact hint)
              have hdrop : (c :: ([] : List UInt8) ++ t).drop 1 =
                  (digitRun (c :: ([] : List UInt8))).2 ++ t := by
                rw [show (1 : Nat) = (digitRun (c :: ([] : List UInt8))).1.length
                  from hdlen.symm]
                rw [show c :: ([] : List UInt8) ++ t = (c :: ([] : List UInt8)) ++ t by rfl]
                exact rfc_drop_digitRun (c :: ([] : List UInt8)) t
              rw [hdrop]
              rw [rfc_cNumTail_spec (r := (digitRun (c :: ([] : List UInt8))).2) (t := t)
                (rfc_digitrun_rest_scalar hr) ht]
              rw [hR]
              have hrlen : (c :: ([] : List UInt8)).length =
                  (digitRun (c :: ([] : List UInt8))).1.length +
                    (digitRun (c :: ([] : List UInt8))).2.length :=
                rfc_digitRun_length (c :: ([] : List UInt8))
              by_cases hT : rfc_RfcNumberTail (digitRun (c :: ([] : List UInt8))).2
              · rw [if_pos hT, if_pos hT]
                simp [hrlen, hdlen]
              · rw [if_neg hT, if_neg hT]
        | cons d ds =>
            have he1 : rfc_cNumRunEnd (c :: d :: ds ++ t) 0 =
                1 + (digitRun (d :: ds)).1.length := by
              rw [rfc_cNumRunEnd_zero]
              rw [show c :: d :: ds ++ t = (c :: d :: ds) ++ t by rfl]
              rw [rfc_digitRun_append_head (fun c h => rfc_not_digit_of_nonscalar (ht c h)),
                rfc_digitRun_cons_pos hd]
              simp <;> omega
            have hlead : ((c :: d :: ds ++ t).get? 0 = some 0x30 ∧
                0 + 1 < rfc_cNumRunEnd (c :: d :: ds ++ t) 0) ↔
                (c = 0x30 ∧ 0 < (digitRun (d :: ds)).1.length) := by
              rw [he1]
              constructor
              · rintro ⟨h1, h2⟩
                exact ⟨by simpa using h1, by omega⟩
              · rintro ⟨h1, h2⟩
                exact ⟨by simp [h1], by omega⟩
            by_cases hld : c = 0x30 ∧ 0 < (digitRun (d :: ds)).1.length
            · rw [if_pos (hlead.mpr hld)]
              have hint : intPart? (c :: d :: ds) = none :=
                rfc_intPart?_head_digit_none hd hld
              have hR := rfc_RfcNumber_eq_false (by rw [hsign]; exact hint)
              rw [hR]
              rfl
            · rw [if_neg (by intro h; exact hld (hlead.mp h)), he1]
              have he1pos : 1 + (digitRun (d :: ds)).1.length ≠ 0 := by omega
              rw [if_neg he1pos]
              have hint : intPart? (c :: d :: ds) = some (digitRun (c :: d :: ds)).2 :=
                rfc_intPart?_head_digit_some hd hld
              have hR := rfc_RfcNumber_eq_tail (l := c :: d :: ds)
                (r1 := (digitRun (c :: d :: ds)).2) (by rw [hsign]; exact hint)
              have hdrop : (c :: d :: ds ++ t).drop (1 + (digitRun (d :: ds)).1.length) =
                  (digitRun (c :: d :: ds)).2 ++ t := by
                rw [show 1 + (digitRun (d :: ds)).1.length = (digitRun (c :: d :: ds)).1.length from by
                  rw [rfc_digitRun_cons_pos hd]; simp <;> omega]
                exact rfc_drop_digitRun (c :: d :: ds) t
              rw [hdrop]
              rw [rfc_cNumTail_spec (r := (digitRun (c :: d :: ds)).2) (t := t)
                (rfc_digitrun_rest_scalar hr) ht]
              rw [hR]
              have hrlen : (c :: d :: ds).length =
                  (digitRun (c :: d :: ds)).1.length + (digitRun (c :: d :: ds)).2.length :=
                rfc_digitRun_length (c :: d :: ds)
              have hcons : (digitRun (c :: d :: ds)).1.length =
                  1 + (digitRun (d :: ds)).1.length := by
                rw [rfc_digitRun_cons_pos hd] <;> simp <;> omega
              by_cases hT : rfc_RfcNumberTail (digitRun (c :: d :: ds)).2
              · rw [if_pos hT, if_pos hT]
                rw [hrlen, hcons]
              · rw [if_neg hT, if_neg hT]
                try rfl
      · have hd' : isDigitByte c = false := by simpa using hd
        have hdig : rfc_cNumDigit (c :: cs ++ t) 0 = false := by rw [hdgb, hd']
        have hdn : ¬ (rfc_cNumDigit (c :: cs ++ t) 0 = true) := by rw [hdig]; decide
        rw [if_neg hdn]
        have hpart : intPart? (c :: cs) = none := rfc_intPart?_head_nondigit hd'
        have hR := rfc_RfcNumber_eq_false (by rw [hsign]; exact hpart)
        rw [hR]
        rfl

/-! ### The recognizer's value -/

private theorem rfc_rfcEnd_of_start {bs : List UInt8} {i : Nat}
    (hstart : bs.get? i = some 0x2D ∨ ∃ d : UInt8, bs.get? i = some d ∧
      48 ≤ d.toNat ∧ d.toNat ≤ 57) :
    rfcEnd bs i = if RfcNumber (runOf bs i) then scalarEnd bs i else 0 := by
  obtain ⟨b, hb⟩ : ∃ b, bs.get? i = some b := by
    rcases hstart with h | ⟨d, hd, _, _⟩
    · exact ⟨0x2D, h⟩
    · exact ⟨d, hd⟩
  have hbound : b.toNat = 45 ∨ (48 ≤ b.toNat ∧ b.toNat ≤ 57) := by
    rcases hstart with h | ⟨d, hd, h1, h2⟩
    · rw [hb] at h
      injection h with h
      subst h
      left
      decide
    · rw [hb] at hd
      injection hd with hd
      subst hd
      right
      exact ⟨h1, h2⟩
  have hne : ∀ k : UInt8, k.toNat ≠ 45 → (k.toNat < 48 ∨ 57 < k.toNat) → b ≠ k := by
    intro k hk45 hkout heq
    have hb' := hbound
    rw [heq] at hb'
    rcases hb' with h | ⟨h1, h2⟩
    · exact hk45 h
    · rcases hkout with h3 | h3 <;> omega
  have hspec : b ≠ 0x5B ∧ b ≠ 0x5D ∧ b ≠ 0x7B ∧ b ≠ 0x7D ∧ b ≠ 0x2C ∧
      b ≠ 0x3A ∧ b ≠ 0x22 ∧ b ≠ 0x74 ∧ b ≠ 0x66 ∧ b ≠ 0x6E :=
    ⟨hne 0x5B (by decide) (by decide), hne 0x5D (by decide) (by decide),
     hne 0x7B (by decide) (by decide), hne 0x7D (by decide) (by decide),
     hne 0x2C (by decide) (by decide), hne 0x3A (by decide) (by decide),
     hne 0x22 (by decide) (by decide), hne 0x74 (by decide) (by decide),
     hne 0x66 (by decide) (by decide), hne 0x6E (by decide) (by decide)⟩
  have hnum : (b == 0x2D || isDigitByte b) = true := by
    rcases hbound with h | ⟨h1, h2⟩
    · have hbeq : (b == 0x2D) = true := by
        rw [beq_iff_eq, ← UInt8.toNat_inj, h]
        decide
      simp [hbeq]
    · have hbeq : isDigitByte b = true := (rfc_isDigitByte_true_iff b).mpr ⟨h1, h2⟩
      simp [hbeq]
  have hb1 : (b == 0x5B) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.1 (beq_iff_eq.mp hh))
  have hb2 : (b == 0x5D) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.1 (beq_iff_eq.mp hh))
  have hb3 : (b == 0x7B) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.2.1 (beq_iff_eq.mp hh))
  have hb4 : (b == 0x7D) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.2.2.1 (beq_iff_eq.mp hh))
  have hb5 : (b == 0x2C) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.2.2.2.1 (beq_iff_eq.mp hh))
  have hb6 : (b == 0x3A) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.2.2.2.2.1 (beq_iff_eq.mp hh))
  have hb7 : isQuoteB b = false := by
    show (b == 0x22) = false
    exact Bool.eq_false_iff.mpr (fun hh => hspec.2.2.2.2.2.2.1 (beq_iff_eq.mp hh))
  have hb8 : (b == 0x74) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.2.2.2.2.2.2.1 (beq_iff_eq.mp hh))
  have hb9 : (b == 0x66) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.2.2.2.2.2.2.2.1 (beq_iff_eq.mp hh))
  have hb10 : (b == 0x6E) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.2.2.2.2.2.2.2.2 (beq_iff_eq.mp hh))
  have htok : tokenAt bs i =
      (if RfcNumber (runOf bs i) then some ⟨.number, i, scalarEnd bs i⟩ else none) := by
    simp [tokenAt, hb, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hnum]
  unfold rfcEnd
  rw [htok]
  by_cases hR : RfcNumber (runOf bs i) <;> simp [hR]

private theorem rfc_cNumVal_eq_rfcEnd {bs : List UInt8} {i : Nat}
    (hstart : bs.get? i = some 0x2D ∨ ∃ d : UInt8, bs.get? i = some d ∧
      48 ≤ d.toNat ∧ d.toNat ≤ 57) :
    rfc_cNumVal (bs.drop i) i = rfcEnd bs i := by
  have hbs : bs.drop i = runOf bs i ++ bs.drop (scalarEnd bs i) := rfc_drop_runOf_tail bs i
  have hr : ∀ c ∈ runOf bs i, isScalarByte c = true := rfc_takeWhile_scalar bs i
  have ht : ∀ c, (bs.drop (scalarEnd bs i)).get? 0 = some c → isScalarByte c = false := rfc_tail_nonscalar_head bs i
  have hspec := rfc_cNumEnd_spec (r := runOf bs i) (t := bs.drop (scalarEnd bs i)) hr ht
  have hR := rfc_rfcEnd_of_start hstart
  unfold rfc_cNumVal
  rw [hbs, hspec, hR]
  by_cases h : RfcNumber (runOf bs i)
  · simp [h]
    have hlen : (runOf bs i).length = scalarEnd bs i - i := runOf_length bs i
    have hle : i ≤ scalarEnd bs i := by unfold scalarEnd; omega
    omega
  · simp [h]



/-! ### Stepping helpers for the transcription -/

private def absOpt (i : Nat) : Option Nat → Nat
  | some k => i + k
  | none => 0

private theorem rfc_lt_of_get?_eq_some {l : List UInt8} {k : Nat} {c : UInt8}
    (h : l.get? k = some c) : k < l.length := by
  simp only [List.get?] at h
  exact (List.getElem?_eq_some_iff.mp h).1

private theorem rfc_get?_nil_iff_none {l : List UInt8} {k : Nat} :
    l.get? k = none ↔ l.length ≤ k := by
  simp only [List.get?]
  exact List.getElem?_eq_none_iff

private theorem rfc_get?_drop (bs : List UInt8) (i k : Nat) :
    (bs.drop i).get? k = bs.get? (i + k) := by
  simp only [List.get?]
  rw [List.getElem?_drop]

private theorem rfc_get?_eq_some_getElem {bs : List UInt8} {s : Nat} {h : s < bs.length} {c : UInt8} :
    bs.get? s = some c ↔ bs.get ⟨s, h⟩ = c := by
  rw [List.get?]
  constructor
  · intro hc
    exact (List.getElem?_eq_some_iff.mp hc).2
  · intro hc
    exact List.getElem?_eq_some_iff.mpr ⟨h, hc⟩

private theorem rfc_cNumDigit_eq_true_iff (l : List UInt8) (k : Nat) :
    rfc_cNumDigit l k = true ↔ ∃ c, l.get? k = some c ∧ isDigitByte c = true := by
  unfold rfc_cNumDigit
  cases h : l.get? k with
  | none => simp
  | some c => simp

private theorem rfc_cNumDigit_drop (bs : List UInt8) (i k : Nat) :
    rfc_cNumDigit (bs.drop i) k = rfc_cNumDigit bs (i + k) := by
  simp only [rfc_cNumDigit, rfc_get?_drop]

private def rfc_absOpt (i : Nat) : Option Nat → Nat
  | some k => i + k
  | none => 0

private theorem rfc_absOpt_map_add (e e3 : Nat) (x : Option Nat) :
    rfc_absOpt (e + e3) x = rfc_absOpt e (x.map (fun k => e3 + k)) := by
  cases x with
  | none => rfl
  | some k => simp [rfc_absOpt]; omega

private theorem rfc_absOpt_guard_shift (l : List UInt8) (e e3 : Nat) :
    rfc_absOpt (e + e3) (rfc_cNumGuard (l.drop e3) 0) = rfc_absOpt e (rfc_cNumGuard l e3) := by
  have h0 : (l.drop e3).get? 0 = l.get? e3 := (rfc_get?_eq_drop_zero (x := l) (e := e3)).symm
  cases hb : l.get? e3 with
  | none =>
      have hg : (l.drop e3).get? 0 = none := by rw [h0]; exact hb
      rw [rfc_cNumGuard_some hg, rfc_cNumGuard_some hb]
      simp [rfc_absOpt]
  | some c =>
      have hg : (l.drop e3).get? 0 = some c := by rw [h0]; exact hb
      by_cases hc : isScalarByte c = true
      · rw [rfc_cNumGuard_none hg hc, rfc_cNumGuard_none hb hc]
        simp [rfc_absOpt]
      · have hcf : isScalarByte c = false := by simpa using hc
        rw [rfc_cNumGuard_some' hg hcf, rfc_cNumGuard_some' hb hcf]
        simp [rfc_absOpt]

private def rfc_cNumS (l : List UInt8) : Nat := if l.get? 0 = some 0x2D then 1 else 0

private theorem rfc_cNumRunEnd_ne_zero {u : List UInt8} {q : Nat}
    (hd : rfc_cNumDigit u q = true) : rfc_cNumRunEnd u q ≠ 0 := by
  obtain ⟨c, hget, hdig⟩ := (rfc_cNumDigit_eq_true_iff u q).mp hd
  have hlt := rfc_lt_of_get?_eq_some hget
  have hdrop : u.drop q = c :: u.drop (q + 1) := by
    have h := List.drop_eq_getElem_cons (l := u) hlt
    rw [h]
    congr 1
    exact (rfc_get?_eq_some_getElem (h := hlt)).mp hget
  unfold rfc_cNumRunEnd
  rw [hdrop, rfc_digitRun_cons_pos hdig, List.length_cons]
  omega

private theorem rfc_cNumEnd_unfold (l : List UInt8) :
    rfc_cNumEnd l =
      (if rfc_cNumDigit l (rfc_cNumS l) then
        (if l.get? (rfc_cNumS l) = some 0x30 ∧ rfc_cNumS l + 1 < rfc_cNumRunEnd l (rfc_cNumS l) then none
         else if rfc_cNumRunEnd l (rfc_cNumS l) = 0 then none
         else match rfc_cNumTail (l.drop (rfc_cNumRunEnd l (rfc_cNumS l))) with
           | some k => some (rfc_cNumRunEnd l (rfc_cNumS l) + k)
           | none => none)
       else none) := rfl

private theorem rfc_absOpt_cNumExp_skip {u : List UInt8} {e : Nat}
    (h : ¬ (u.get? 0 = some 0x65 ∨ u.get? 0 = some 0x45)) :
    rfc_absOpt e (rfc_cNumExp u) = rfc_absOpt e (rfc_cNumGuard u 0) := by
  unfold rfc_cNumExp
  rw [if_neg h]

private theorem rfc_absOpt_cNumExp_nodigit {u : List UInt8} {e : Nat}
    (h : u.get? 0 = some 0x65 ∨ u.get? 0 = some 0x45)
    (hd : rfc_cNumDigit u (rfc_cNumExpQ u) = false) :
    rfc_absOpt e (rfc_cNumExp u) = 0 := by
  unfold rfc_cNumExp
  rw [if_pos h, hd]
  rfl

private theorem rfc_absOpt_cNumExp_go {u : List UInt8} {e : Nat}
    (h : u.get? 0 = some 0x65 ∨ u.get? 0 = some 0x45)
    (hd : rfc_cNumDigit u (rfc_cNumExpQ u) = true)
    (hpos : rfc_cNumRunEnd u (rfc_cNumExpQ u) ≠ 0) :
    rfc_absOpt (e + rfc_cNumRunEnd u (rfc_cNumExpQ u))
        (rfc_cNumGuard (u.drop (rfc_cNumRunEnd u (rfc_cNumExpQ u))) 0)
      = rfc_absOpt e (rfc_cNumExp u) := by
  rw [rfc_absOpt_guard_shift]
  unfold rfc_cNumExp
  rw [if_pos h, if_pos hd]
  dsimp only
  rw [if_neg hpos]

private theorem rfc_absOpt_cNumTail_nodot {u : List UInt8} {e : Nat}
    (h : ¬ (u.get? 0 = some 0x2E)) :
    rfc_absOpt e (rfc_cNumTail u) = rfc_absOpt e (rfc_cNumExp u) := by
  unfold rfc_cNumTail
  rw [if_neg h]

private theorem rfc_absOpt_cNumTail_nodigit {u : List UInt8} {e : Nat}
    (h : u.get? 0 = some 0x2E) (hd : rfc_cNumDigit u 1 = false) :
    rfc_absOpt e (rfc_cNumTail u) = 0 := by
  unfold rfc_cNumTail
  rw [if_pos h, hd]
  rfl

private theorem rfc_absOpt_cNumTail_dot {u : List UInt8} {e : Nat}
    (h : u.get? 0 = some 0x2E) (hd : rfc_cNumDigit u 1 = true)
    (hpos : rfc_cNumRunEnd u 1 ≠ 0) :
    rfc_absOpt (e + rfc_cNumRunEnd u 1) (rfc_cNumExp (u.drop (rfc_cNumRunEnd u 1)))
      = rfc_absOpt e (rfc_cNumTail u) := by
  rw [rfc_absOpt_map_add]
  unfold rfc_cNumTail
  rw [if_pos h, if_pos hd]
  dsimp only
  rw [if_neg hpos]
  cases rfc_cNumExp (u.drop (rfc_cNumRunEnd u 1)) <;> rfl

private theorem rfc_absOpt_cNumEnd_nodigit {l : List UInt8} {e : Nat}
    (hd : rfc_cNumDigit l (rfc_cNumS l) = false) : rfc_absOpt e (rfc_cNumEnd l) = 0 := by
  rw [rfc_cNumEnd_unfold]
  have h : ¬ (rfc_cNumDigit l (rfc_cNumS l) = true) := by rw [hd]; decide
  rw [if_neg h]
  rfl

private theorem rfc_absOpt_cNumEnd_lead {l : List UInt8} {e : Nat}
    (hd : rfc_cNumDigit l (rfc_cNumS l) = true)
    (hlead : l.get? (rfc_cNumS l) = some 0x30 ∧ rfc_cNumS l + 1 < rfc_cNumRunEnd l (rfc_cNumS l)) :
    rfc_absOpt e (rfc_cNumEnd l) = 0 := by
  rw [rfc_cNumEnd_unfold]
  rw [if_pos hd]
  rw [if_pos hlead]
  rfl

private theorem rfc_absOpt_cNumEnd_digit {l : List UInt8} {e : Nat}
    (hd : rfc_cNumDigit l (rfc_cNumS l) = true)
    (hlead : ¬ (l.get? (rfc_cNumS l) = some 0x30 ∧ rfc_cNumS l + 1 < rfc_cNumRunEnd l (rfc_cNumS l)))
    (hpos : rfc_cNumRunEnd l (rfc_cNumS l) ≠ 0) :
    rfc_absOpt (e + rfc_cNumRunEnd l (rfc_cNumS l)) (rfc_cNumTail (l.drop (rfc_cNumRunEnd l (rfc_cNumS l))))
      = rfc_absOpt e (rfc_cNumEnd l) := by
  rw [rfc_absOpt_map_add]
  rw [rfc_cNumEnd_unfold]
  rw [if_pos hd]
  rw [if_neg hlead]
  rw [if_neg hpos]
  cases rfc_cNumTail (l.drop (rfc_cNumRunEnd l (rfc_cNumS l))) <;> rfl

/-! ### Body-statement abbreviations for the composed trace -/

/-! ## The source transcription's environment and body -/

/-- The parameter environment of `rfc_number`. -/
def rfcInitEnv (b o i n : Nat) : Env :=
  fun x =>
    if x = "data" then some (.ptr b o)
    else if x = "i" then some (.int (i : Int))
    else if x = "n" then some (.int (n : Int))
    else none

/-- The environment after the three declarations, with the three locals. -/
def rfcEnvAt (b o i n s d e : Nat) : Env :=
  fun x =>
    if x = "s" then some (.int (s : Int))
    else if x = "d" then some (.int (d : Int))
    else if x = "e" then some (.int (e : Int))
    else rfcInitEnv b o i n x

theorem rfcInitEnv_data (b o i n : Nat) :
    rfcInitEnv b o i n "data" = some (.ptr b o) := by
  simp [rfcInitEnv]

theorem rfcInitEnv_i (b o i n : Nat) :
    rfcInitEnv b o i n "i" = some (.int (i : Int)) := by
  simp [rfcInitEnv]

theorem rfcInitEnv_n (b o i n : Nat) :
    rfcInitEnv b o i n "n" = some (.int (n : Int)) := by
  simp [rfcInitEnv]

theorem rfcEnvAt_s (b o i n s d e : Nat) :
    rfcEnvAt b o i n s d e "s" = some (.int (s : Int)) := by
  simp [rfcEnvAt]

theorem rfcEnvAt_d (b o i n s d e : Nat) :
    rfcEnvAt b o i n s d e "d" = some (.int (d : Int)) := by
  simp [rfcEnvAt]

theorem rfcEnvAt_e (b o i n s d e : Nat) :
    rfcEnvAt b o i n s d e "e" = some (.int (e : Int)) := by
  simp [rfcEnvAt]

theorem rfcEnvAt_data (b o i n s d e : Nat) :
    rfcEnvAt b o i n s d e "data" = some (.ptr b o) := by
  simp [rfcEnvAt, rfcInitEnv]

theorem rfcEnvAt_i (b o i n s d e : Nat) :
    rfcEnvAt b o i n s d e "i" = some (.int (i : Int)) := by
  simp [rfcEnvAt, rfcInitEnv]

theorem rfcEnvAt_n (b o i n s d e : Nat) :
    rfcEnvAt b o i n s d e "n" = some (.int (n : Int)) := by
  simp [rfcEnvAt, rfcInitEnv]

theorem rfcEnvAt_update_s (b o i n s d e s' : Nat) :
    (rfcEnvAt b o i n s d e).update "s" (.int (s' : Int)) =
      rfcEnvAt b o i n s' d e := by
  funext x
  simp only [Env.update]
  by_cases h : x = "s"
  · simp [h, rfcEnvAt]
  · simp [h, rfcEnvAt]

theorem rfcEnvAt_update_d (b o i n s d e d' : Nat) :
    (rfcEnvAt b o i n s d e).update "d" (.int (d' : Int)) =
      rfcEnvAt b o i n s d' e := by
  funext x
  simp only [Env.update]
  by_cases h : x = "d"
  · simp [h, rfcEnvAt]
  · by_cases hs : x = "s"
    · simp [h, hs, rfcEnvAt]
    · simp [h, hs, rfcEnvAt]

theorem rfcEnvAt_update_e (b o i n s d e e' : Nat) :
    (rfcEnvAt b o i n s d e).update "e" (.int (e' : Int)) =
      rfcEnvAt b o i n s d e' := by
  funext x
  simp only [Env.update]
  by_cases h : x = "e"
  · simp [h, rfcEnvAt]
  · by_cases hs : x = "s"
    · simp [h, hs, rfcEnvAt]
    · by_cases hd : x = "d"
      · simp [h, hs, hd, rfcEnvAt]
      · simp [h, hs, hd, rfcEnvAt]

/-- The three declarations reach the local environment. -/
theorem rfcInitEnv_updates (b o i n : Nat) :
    (((rfcInitEnv b o i n).update "s" (.int (i : Int))).update "d"
        (.int 0)).update "e" (.int 0) =
      rfcEnvAt b o i n i 0 0 := by
  funext x
  simp only [Env.update]
  by_cases he : x = "e"
  · simp [he, rfcEnvAt]
  · by_cases hs : x = "s"
    · simp [he, hs, rfcEnvAt]
    · by_cases hd : x = "d"
      · simp [he, hs, hd, rfcEnvAt]
      · simp [he, hs, hd, rfcEnvAt, rfcInitEnv]

/-- `data[idx]` read as an unsigned byte. -/
def rfcByteAt (idx : SExpr) : SExpr :=
  .index (.var "data" (.ptr .u8)) idx .u8

/-- `idx < n`. -/
def rfcInBounds (idx : SExpr) : SExpr :=
  .cmp .lt idx (.var "n" .u64)

/-- `data[idx] == c`. -/
def rfcByteIs (idx : SExpr) (c : Nat) : SExpr :=
  .cmp .eq (rfcByteAt idx) (.num c .int)

/-- `idx < n && 48 <= data[idx] && data[idx] <= 57`. -/
def rfcDigitAt (idx : SExpr) : SExpr :=
  ((rfcInBounds idx).land
      (.cmp .le (.num 48 .int) (rfcByteAt idx))).land
    (.cmp .le (rfcByteAt idx) (.num 57 .int))

/-- The negated digit test the body branches on. -/
def rfcNotDigitAt (idx : SExpr) : SExpr :=
  .un .not (rfcDigitAt idx) .int

/-- `return 0`. -/
def rfcRetZero : SStmt := .ret (some (.num 0 .int))

/-- `d = scan_number(data, n, idx)`. -/
def rfcScanAt (idx : SExpr) : SStmt :=
  .call "scan_number" [.var "data" (.ptr .u8), .var "n" .u64, idx]
    (some ("d", .u64))

/-- The trailing boundary test: `e < n` and `data[e]` in the eleven excluded
bytes. -/
def rfcBoundaryAt (idx : SExpr) : SExpr :=
  ([34, 44, 58, 91, 93, 123, 125, 32, 9, 10, 13] : List Nat).foldl
    (fun acc c => acc.land (.cmp .ne (rfcByteAt idx) (.num c .int)))
    (rfcInBounds idx)

/-- `e = e + 1`. -/
def rfcIncE : SStmt :=
  .assign (.var "e" .u64) (.arith .add (.var "e" .u64) (.num 1 .int) .u64)

/-- The sign test `s < n && data[s] == 45`. -/
def rfcMinusCond : SExpr :=
  (rfcInBounds (.var "s" .u64)).land (rfcByteIs (.var "s" .u64) 45)

/-- `if (s < n && data[s] == 45) s = s + 1;`. -/
def rfcMinusIf : SStmt :=
  .ite rfcMinusCond
    (.assign (.var "s" .u64)
      (.arith .add (.var "s" .u64) (.num 1 .int) .u64)) .skip

/-- `if (!(s < n && digit at s)) return 0;`. -/
def rfcDigitIf : SStmt :=
  .ite (rfcNotDigitAt (.var "s" .u64)) rfcRetZero .skip

/-- `if (d == 0) return 0;`. -/
def rfcDZeroIf : SStmt :=
  .ite (.cmp .eq (.var "d" .u64) (.num 0 .int)) rfcRetZero .skip

/-- `if (data[s] == 48 && d > s + 1) return 0;`. -/
def rfcLeadIf : SStmt :=
  .ite ((rfcByteIs (.var "s" .u64) 48).land
      (.cmp .gt (.var "d" .u64)
        (.arith .add (.var "s" .u64) (.num 1 .int) .u64)))
    rfcRetZero .skip

/-- `e = d;`. -/
def rfcAssignED : SStmt := .assign (.var "e" .u64) (.var "d" .u64)

/-- The fraction branch. -/
def rfcFracCond : SExpr :=
  (rfcInBounds (.var "e" .u64)).land (rfcByteIs (.var "e" .u64) 46)

def rfcFracBranch : SStmt :=
  .ite rfcFracCond
    (.seq (.ite (rfcNotDigitAt
          (.arith .add (.var "e" .u64) (.num 1 .int) .u64)) rfcRetZero .skip)
      (.seq (rfcScanAt (.arith .add (.var "e" .u64) (.num 1 .int) .u64))
        (.seq (.ite (.cmp .eq (.var "d" .u64) (.num 0 .int)) rfcRetZero .skip)
          rfcAssignED)))
    .skip

/-- The exponent head test `e < n && (data[e] == 101 || data[e] == 69)`. -/
def rfcExpCond : SExpr :=
  (rfcInBounds (.var "e" .u64)).land
    ((rfcByteIs (.var "e" .u64) 101).lor (rfcByteIs (.var "e" .u64) 69))

/-- The exponent sign test `e < n && (data[e] == 43 || data[e] == 45)`. -/
def rfcSignCond : SExpr :=
  (rfcInBounds (.var "e" .u64)).land
    ((rfcByteIs (.var "e" .u64) 43).lor (rfcByteIs (.var "e" .u64) 45))

def rfcExpDigitRest : SStmt :=
  .seq (.ite (rfcNotDigitAt (.var "e" .u64)) rfcRetZero .skip)
    (.seq (rfcScanAt (.var "e" .u64))
      (.seq (.ite (.cmp .eq (.var "d" .u64) (.num 0 .int)) rfcRetZero .skip)
        rfcAssignED))

def rfcExpBranch : SStmt :=
  .ite rfcExpCond
    (.seq rfcIncE
      (.seq (.ite rfcSignCond rfcIncE .skip) rfcExpDigitRest))
    .skip

def rfcGuard : SStmt :=
  .ite (rfcBoundaryAt (.var "e" .u64)) rfcRetZero .skip

/-- The whole body as the reader emits it. -/
def rfcBody : SStmt :=
  .seq (.decl "s" .u64 (.var "i" .u64))
    (.seq (.decl "d" .u64 (.num 0 .int))
      (.seq (.decl "e" .u64 (.num 0 .int))
        (.seq rfcMinusIf
          (.seq rfcDigitIf
            (.seq (rfcScanAt (.var "s" .u64))
              (.seq rfcDZeroIf
                (.seq rfcLeadIf
                  (.seq rfcAssignED
                    (.seq rfcFracBranch
                      (.seq rfcExpBranch
                        (.seq rfcGuard
                          (.ret (some (.var "e" .u64))))))))))))))

theorem rfc_body_eq :
    bodyOf shippedProgram "rfc_number" = rfcBody := by
  simp only [bodyOf]
  decide

theorem rfc_params :
    (shippedProgram.lookup "rfc_number").map (fun f => f.params) =
      some [("data", .ptr .u8), ("i", .u64), ("n", .u64)] := by
  decide

theorem rfc_ret :
    (shippedProgram.lookup "rfc_number").map (fun f => f.ret) = some .u64 := by
  decide

theorem rfc_bind (b o i n : Nat) :
    bindParams [("data", .ptr .u8), ("i", .u64), ("n", .u64)]
        [.ptr b o, .int (i : Int), .int (n : Int)] =
      rfcInitEnv b o i n := by
  funext x
  simp [bindParams, rfcInitEnv]

/-! ## Source evaluation of the transcription's expressions -/

theorem rfc_normalize_of {w : Nat} {x : Int} (h0 : 0 ≤ x) (h : x < 2 ^ w) :
    Val.normalize w x = x := by
  unfold Val.normalize
  exact Int.emod_eq_of_lt h0 h

theorem rfc_interpret_u64_of {x : Int} (h0 : 0 ≤ x) (h : x < 2 ^ 64) :
    Ty.interpret .u64 x = x :=
  rfc_normalize_of h0 h

theorem rfc_interpret_i32_of {x : Int} (h0 : 0 ≤ x) (h : x < 2 ^ 31) :
    Ty.interpret .i32 x = x := by
  have hp31 : (2 : Int) ^ 31 = 2147483648 := by decide
  have hp32 : (2 : Int) ^ 32 = 4294967296 := by decide
  have h' : x < 2147483648 := by rw [← hp31]; exact h
  show Val.signedValue 32 x = x
  unfold Val.signedValue Val.normalize
  rw [hp32]
  rw [show x % 4294967296 = x from Int.emod_eq_of_lt h0 (by omega)]
  rw [show (2 : Int) ^ (32 - 1) = 2147483648 from by decide]
  rw [if_pos h']

theorem rfc_interpret_u8_of {x : Int} (h0 : 0 ≤ x) (h : x < 256) :
    Ty.interpret .u8 x = x := by
  show Val.normalize 8 x = x
  exact rfc_normalize_of h0 (by omega)

theorem rfc_decode_u8_byte (c : UInt8) :
    Chunk.decode .u8 [.byte c] = .int (c.toNat : Int) := by
  have h : Val.normalize 8 (c.toNat : Int) = (c.toNat : Int) := by
    unfold Val.normalize
    have h' : (2 : Int) ^ 8 = 256 := by decide
    rw [h', Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast c.toNat_lt)]
  simp [Chunk.decode, Chunk.decodeBytes, Chunk.interpret, Ty.isSigned, h]

theorem rfc_mem_load_u8_byte {m : Mem} {b o : Nat} {c : UInt8}
    (h : m.cell? b o = some (.byte c)) :
    m.load .u8 b o = .ok (.int (c.toNat : Int)) := by
  unfold Mem.cell? at h
  cases hb : m.blocks b with
  | none =>
      simp only [hb] at h
      simp at h
  | some blk =>
      simp only [hb] at h
      by_cases hlt : o < blk.size
      · rw [if_pos hlt] at h
        have hdat : blk.data o = .byte c := Option.some.inj h
        have h1 : ¬ o + 1 > blk.size := Nat.not_lt.mpr (Nat.succ_le_of_lt hlt)
        have h2 : ¬ o % 1 ≠ 0 := by rw [Nat.mod_one]; simp
        simp [Mem.load, hb, h1, h2, Chunk.size, Chunk.align, hdat, rfc_decode_u8_byte]
      · rw [if_neg hlt] at h
        simp at h

theorem rfc_eval_var {E : Env} {m : Mem} {x : VarName} {ty : STy} {v : Val}
    (h : E x = some v) : evalExpr E m (.var x ty) = .ok v := by
  simp [evalExpr, h]

theorem rfc_eval_num {E : Env} {m : Mem} (n : Nat) (t : STy) :
    evalExpr E m (.num n t) = .ok (.int (n : Int)) := rfl

theorem rfc_cast_u64_u64 {x : Int} (h0 : 0 ≤ x) (h : x < 2 ^ 64) :
    castVal .u64 .u64 (.int x) = .ok (.int x) := by
  show Val.cast .u64 .u64 (.int x) = .ok (.int x)
  simp [Val.cast, Ty.isInteger, Ty.bitWidth, rfc_interpret_u64_of h0 h,
    rfc_normalize_of h0 h]

theorem rfc_cast_u8_int {x : Int} (h0 : 0 ≤ x) (h : x < 256) :
    castVal .u8 .int (.int x) = .ok (.int x) := by
  show Val.cast .u8 .i32 (.int x) = .ok (.int x)
  simp [Val.cast, Ty.isInteger, Ty.bitWidth, Ty.isSigned,
    rfc_interpret_u8_of h0 h, rfc_interpret_i32_of h0 (by omega),
    rfc_normalize_of h0 (by omega : x < 2 ^ 32)]

theorem rfc_cast_int_int {x : Int} (h0 : 0 ≤ x) (h : x < 2 ^ 31) :
    castVal .int .int (.int x) = .ok (.int x) := by
  show Val.cast .i32 .i32 (.int x) = .ok (.int x)
  simp [Val.cast, Ty.isInteger, Ty.bitWidth, rfc_interpret_i32_of h0 h,
    rfc_normalize_of h0 (by omega : x < 2 ^ 32)]

theorem rfc_cast_int_u64 {x : Int} (h0 : 0 ≤ x) (h : x < 2 ^ 31) :
    castVal .int .u64 (.int x) = .ok (.int x) := by
  show Val.cast .i32 .u64 (.int x) = .ok (.int x)
  simp [Val.cast, Ty.isInteger, Ty.bitWidth, rfc_interpret_i32_of h0 h,
    rfc_normalize_of h0 (by omega : x < 2 ^ 64)]

theorem rfc_cast_int_u64_zero :
    castVal .int .u64 (.int 0) = .ok (.int 0) := by
  exact rfc_cast_int_u64 (by decide) (by decide)

theorem rfc_val_arith_u64_add (a b : Nat)
    (hab : (a : Int) + (b : Int) < 2 ^ 64) :
    Val.arith .u64 .add (.int (a : Int)) (.int (b : Int)) =
      .ok (.int ((a + b : Nat) : Int)) := by
  unfold Val.arith Val.ofSigned
  simp only [Ty.bitWidth, Ty.isSigned, arithOpToVal]
  rw [rfc_interpret_u64_of (Int.natCast_nonneg a) (by omega : (a : Int) < 2 ^ 64)]
  rw [rfc_interpret_u64_of (Int.natCast_nonneg b) (by omega : (b : Int) < 2 ^ 64)]
  rw [rfc_normalize_of (by omega : (0 : Int) ≤ (a : Int) + (b : Int)) hab]
  push_cast
  rfl

theorem rfc_eval_arith_add1 {E : Env} {m : Mem} {x : VarName} {k : Nat}
    (hx : E x = some (.int (k : Int))) (hk : k + 1 < 2 ^ 64) :
    evalExpr E m (.arith .add (.var x .u64) (.num 1 .int) .u64) =
      .ok (.int ((k + 1 : Nat) : Int)) := by
  simp only [evalExpr, hx, SExpr.ty, STy.target]
  rw [rfc_cast_u64_u64 (Int.natCast_nonneg k) (by exact_mod_cast (by omega : k < 2 ^ 64))]
  rw [rfc_cast_int_u64 (by decide) (by decide)]
  exact rfc_val_arith_u64_add k 1 (by omega)

theorem rfc_eval_byteAt {E : Env} {m : Mem} {b o : Nat} {idx : SExpr} {k : Nat}
    {c : UInt8}
    (hdata : E "data" = some (.ptr b o))
    (hidxty : idx.ty = .u64)
    (hidx : evalExpr E m idx = .ok (.int (k : Int)))
    (hk64 : k < 2 ^ 64)
    (hcell : m.cell? b (o + k) = some (.byte c)) :
    evalExpr E m (rfcByteAt idx) = .ok (.int (c.toNat : Int)) := by
  have hcell' : ∃ blk, m.blocks b = some blk ∧ o + k < blk.size ∧
      blk.data (o + k) = .byte c := by
    cases hblk : m.blocks b with
    | none => simp [Mem.cell?, hblk] at hcell
    | some blk =>
        by_cases hlt' : o + k < blk.size
        · exact ⟨blk, rfl, hlt', by simpa [Mem.cell?, hblk, hlt'] using hcell⟩
        · simp [Mem.cell?, hblk, hlt'] at hcell
  obtain ⟨blk, hblk, hsize, hdat⟩ := hcell'
  have hv : Ty.interpret .u64 (k : Int) = (k : Int) :=
    rfc_interpret_u64_of (Int.natCast_nonneg k) (by exact_mod_cast hk64)
  have h1 : ¬ ((o : Int) + (k : Int) < 0) := by omega
  have h2 : (o : Int) + (k : Int) ≤ (blk.size : Int) := by
    have hs : ((o + k : Nat) : Int) ≤ (blk.size : Int) := by
      exact_mod_cast Nat.le_of_lt hsize
    have hc : ((o + k : Nat) : Int) = (o : Int) + (k : Int) := by push_cast; rfl
    rw [hc] at hs
    exact hs
  have h3 : ((o : Int) + (k : Int)).toNat = o + k := by
    have hnn : 0 ≤ (o : Int) + (k : Int) :=
      Int.add_nonneg (Int.natCast_nonneg o) (Int.natCast_nonneg k)
    have hthis := Int.toNat_of_nonneg hnn
    have hc : ((o + k : Nat) : Int) = (o : Int) + (k : Int) := by push_cast; rfl
    rw [← hc] at hthis
    exact Int.ofNat.inj hthis
  have hlt : ((o : Int) + (k : Int)).toNat ≤ blk.size := by rw [h3]; exact Nat.le_of_lt hsize
  have hadd : m.ptrAdd (.ptr b o) (Ty.interpret .u64 (k : Int) * (((1 : Nat) : Int)))
      = .ok (.ptr b (o + k)) := by
    rw [hv]
    rw [show (((1 : Nat) : Int)) = (1 : Int) from rfl]
    rw [Int.mul_one]
    unfold Mem.ptrAdd
    simp only [hblk, h1, h3, if_false, if_true]
    rw [if_pos (Nat.le_of_lt hsize)]
  have hload : m.load .u8 b (o + k) = .ok (.int (c.toNat : Int)) :=
    rfc_mem_load_u8_byte (m := m) (b := b) (o := o + k) (c := c) hcell
  simp only [rfcByteAt, evalExpr, hidxty, STy.target, Ty.sizeOf]
  simp only [hdata, hidx]
  rw [show m.ptrAdd (.ptr b o) (Ty.interpret .u64 (k : Int) * (((1 : Nat) : Int))) =
      .ok (.ptr b (o + k)) from hadd]
  simp only [Chunk.ofTy?]
  exact hload

/-! ## Condition evaluation -/

theorem rfc_val_compare_eq (x y : Int) :
    Val.compare .i32 .eq (.int x) (.int y) = .ok (.int (if x = y then 1 else 0)) := by
  simp only [Val.compare, cmpOpToVal]
  by_cases h : x = y <;> simp [h]

theorem rfc_val_compare_ne (x y : Int) :
    Val.compare .i32 .ne (.int x) (.int y) = .ok (.int (if x = y then 0 else 1)) := by
  simp only [Val.compare, cmpOpToVal]
  by_cases h : x = y <;> simp [h]

theorem rfc_val_compare_le_i32 (x y : Int)
    (hx0 : 0 ≤ x) (hx : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy : y < 2 ^ 31) :
    Val.compare .i32 .le (.int x) (.int y) = .ok (.int (if x ≤ y then 1 else 0)) := by
  simp only [Val.compare, cmpOpToVal]
  rw [rfc_interpret_i32_of hx0 hx, rfc_interpret_i32_of hy0 hy]
  by_cases h : x ≤ y <;> simp [h]

theorem rfc_val_compare_lt_u64 (x y : Int)
    (hx0 : 0 ≤ x) (hx : x < 2 ^ 64) (hy0 : 0 ≤ y) (hy : y < 2 ^ 64) :
    Val.compare .u64 .lt (.int x) (.int y) = .ok (.int (if x < y then 1 else 0)) := by
  simp only [Val.compare, cmpOpToVal]
  rw [rfc_interpret_u64_of hx0 hx, rfc_interpret_u64_of hy0 hy]
  by_cases h : x < y <;> simp [h]


theorem rfc_eval_land {E : Env} {m : Mem} {a b : SExpr} {x y : Int}
    (ha : evalExpr E m a = .ok (.int x)) (hb : evalExpr E m b = .ok (.int y)) :
    evalExpr E m (.land a b) = .ok (.int (if x ≠ 0 ∧ y ≠ 0 then 1 else 0)) := by
  simp only [evalExpr, ha, hb, Val.truthy]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]

theorem rfc_eval_lor {E : Env} {m : Mem} {a b : SExpr} {x y : Int}
    (ha : evalExpr E m a = .ok (.int x)) (hb : evalExpr E m b = .ok (.int y)) :
    evalExpr E m (.lor a b) = .ok (.int (if x ≠ 0 ∨ y ≠ 0 then 1 else 0)) := by
  simp only [evalExpr, ha, hb, Val.truthy]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]

theorem rfc_eval_not {E : Env} {m : Mem} {a : SExpr} {x : Int}
    (ha : evalExpr E m a = .ok (.int x)) :
    evalExpr E m (.un .not a .int) = .ok (.int (if x = 0 then 1 else 0)) := by
  simp only [evalExpr, ha, Val.unary, Val.truthy]
  by_cases hx : x = 0 <;> simp [hx]

theorem rfc_eval_byteIs {E : Env} {m : Mem} {idx : SExpr} {c : UInt8}
    (hbyte : evalExpr E m (rfcByteAt idx) = .ok (.int (c.toNat : Int)))
    (d : Nat) (hd : d < 2 ^ 31) :
    evalExpr E m (rfcByteIs idx d) =
      .ok (.int (if c.toNat = d then 1 else 0)) := by
  have hc0 : (0 : Int) ≤ (c.toNat : Int) := Int.natCast_nonneg _
  have hd0 : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg _
  have hd' : (d : Int) < 2 ^ 31 := by exact_mod_cast hd
  have hnum : evalExpr E m (.num d .int) = .ok (.int (d : Int)) := rfl
  unfold rfcByteIs
  rw [Fragment.frag_evalExpr_cmp (tc := .int) (op := SCmpOp.eq) (by rfl) hbyte hnum]
  simp only [SExpr.ty, rfcByteAt, STy.target]
  rw [rfc_cast_u8_int hc0 (by have := c.toNat_lt; omega)]
  rw [rfc_cast_int_int hd0 hd']
  change Val.compare .i32 .eq (.int (c.toNat : Int)) (.int (d : Int)) =
    .ok (.int (if c.toNat = d then 1 else 0))
  rw [rfc_val_compare_eq (c.toNat : Int) (d : Int)]
  by_cases h : c.toNat = d
  · have hh : (c.toNat : Int) = (d : Int) := by exact_mod_cast h
    simp [h, hh]
  · have hh : (c.toNat : Int) ≠ (d : Int) := by
      intro hh; exact h (by exact_mod_cast hh)
    simp [h, hh]

theorem rfc_eval_byteNe {E : Env} {m : Mem} {idx : SExpr} {c : UInt8}
    (hbyte : evalExpr E m (rfcByteAt idx) = .ok (.int (c.toNat : Int)))
    (d : Nat) (hd : d < 2 ^ 31) :
    evalExpr E m (.cmp .ne (rfcByteAt idx) (.num d .int)) =
      .ok (.int (if c.toNat = d then 0 else 1)) := by
  have hc0 : (0 : Int) ≤ (c.toNat : Int) := Int.natCast_nonneg _
  have hd0 : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg _
  have hd' : (d : Int) < 2 ^ 31 := by exact_mod_cast hd
  have hnum : evalExpr E m (.num d .int) = .ok (.int (d : Int)) := rfl
  rw [Fragment.frag_evalExpr_cmp (tc := .int) (op := SCmpOp.ne) (by rfl) hbyte hnum]
  simp only [SExpr.ty, rfcByteAt, STy.target]
  rw [rfc_cast_u8_int hc0 (by have := c.toNat_lt; omega)]
  rw [rfc_cast_int_int hd0 hd']
  change Val.compare .i32 .ne (.int (c.toNat : Int)) (.int (d : Int)) =
    .ok (.int (if c.toNat = d then 0 else 1))
  rw [rfc_val_compare_ne (c.toNat : Int) (d : Int)]
  by_cases h : c.toNat = d
  · have hh : (c.toNat : Int) = (d : Int) := by exact_mod_cast h
    simp [h, hh]
  · have hh : (c.toNat : Int) ≠ (d : Int) := by
      intro hh; exact h (by exact_mod_cast hh)
    simp [h, hh]

theorem rfc_eval_le_const {E : Env} {m : Mem} {idx : SExpr} {c : UInt8} {d : Nat}
    (hbyte : evalExpr E m (rfcByteAt idx) = .ok (.int (c.toNat : Int)))
    (hd : d < 256) :
    evalExpr E m (.cmp .le (.num d .int) (rfcByteAt idx)) =
      .ok (.int (if d ≤ c.toNat then 1 else 0)) := by
  have hc0 : (0 : Int) ≤ (c.toNat : Int) := Int.natCast_nonneg _
  have hd0 : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg _
  have hd' : (d : Int) < 2 ^ 31 := by omega
  have hnum : evalExpr E m (.num d .int) = .ok (.int (d : Int)) := rfl
  rw [Fragment.frag_evalExpr_cmp (tc := .int) (op := SCmpOp.le) (by rfl) hnum hbyte]
  simp only [SExpr.ty, rfcByteAt, STy.target]
  rw [rfc_cast_u8_int hc0 (by have := c.toNat_lt; omega)]
  rw [rfc_cast_int_int hd0 hd']
  change Val.compare .i32 .le (.int (d : Int)) (.int (c.toNat : Int)) =
    .ok (.int (if d ≤ c.toNat then 1 else 0))
  rw [rfc_val_compare_le_i32 (d : Int) (c.toNat : Int) hd0 hd' hc0 (by have := c.toNat_lt; omega)]
  by_cases h : d ≤ c.toNat
  · have hh : (d : Int) ≤ (c.toNat : Int) := by exact_mod_cast h
    simp [h, hh]
  · have hh : ¬ ((d : Int) ≤ (c.toNat : Int)) := by omega
    simp [h, hh]

theorem rfc_eval_le_const57 {E : Env} {m : Mem} {idx : SExpr} {c : UInt8} {d : Nat}
    (hbyte : evalExpr E m (rfcByteAt idx) = .ok (.int (c.toNat : Int)))
    (hd : d < 256) :
    evalExpr E m (.cmp .le (rfcByteAt idx) (.num d .int)) =
      .ok (.int (if c.toNat ≤ d then 1 else 0)) := by
  have hc0 : (0 : Int) ≤ (c.toNat : Int) := Int.natCast_nonneg _
  have hd0 : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg _
  have hd' : (d : Int) < 2 ^ 31 := by omega
  have hnum : evalExpr E m (.num d .int) = .ok (.int (d : Int)) := rfl
  rw [Fragment.frag_evalExpr_cmp (tc := .int) (op := SCmpOp.le) (by rfl) hbyte hnum]
  simp only [SExpr.ty, rfcByteAt, STy.target]
  rw [rfc_cast_u8_int hc0 (by have := c.toNat_lt; omega)]
  rw [rfc_cast_int_int hd0 hd']
  change Val.compare .i32 .le (.int (c.toNat : Int)) (.int (d : Int)) =
    .ok (.int (if c.toNat ≤ d then 1 else 0))
  rw [rfc_val_compare_le_i32 (c.toNat : Int) (d : Int) hc0 (by have := c.toNat_lt; omega) hd0 hd']
  by_cases h : c.toNat ≤ d
  · have hh : (c.toNat : Int) ≤ (d : Int) := by exact_mod_cast h
    simp [h, hh]
  · have hh : ¬ ((c.toNat : Int) ≤ (d : Int)) := by omega
    simp [h, hh]

theorem rfc_eval_inBounds {E : Env} {m : Mem} {idx : SExpr} {k n : Nat}
    (hidxty : idx.ty = .u64)
    (hidx : evalExpr E m idx = .ok (.int (k : Int)))
    (hn : E "n" = some (.int (n : Int)))
    (hk64 : k < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalExpr E m (rfcInBounds idx) = .ok (.int (if k < n then 1 else 0)) := by
  have hk0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg _
  have hn0 : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg _
  have hk' : (k : Int) < 2 ^ 64 := by exact_mod_cast hk64
  have hn' : (n : Int) < 2 ^ 64 := by exact_mod_cast hn64
  have hnv : evalExpr E m (.var "n" .u64) = .ok (.int (n : Int)) := rfc_eval_var hn
  unfold rfcInBounds
  rw [Fragment.frag_evalExpr_cmp (tc := .u64) (op := SCmpOp.lt)
    (by rw [hidxty]; rfl) hidx hnv]
  rw [hidxty]
  simp only [SExpr.ty]
  rw [rfc_cast_u64_u64 hk0 hk']
  rw [rfc_cast_u64_u64 hn0 hn']
  change Val.compare .u64 .lt (.int (k : Int)) (.int (n : Int)) =
    .ok (.int (if k < n then 1 else 0))
  rw [rfc_val_compare_lt_u64 (k : Int) (n : Int) hk0 hk' hn0 hn']
  by_cases h : k < n
  · have hh : (k : Int) < (n : Int) := by exact_mod_cast h
    simp [h, hh]
  · have hh : ¬ ((k : Int) < (n : Int)) := by omega
    simp [h, hh]

theorem rfc_ite_int_and (P Q : Prop) [Decidable P] [Decidable Q] :
    (if (if P then (1 : Int) else 0) ≠ 0 ∧ (if Q then (1 : Int) else 0) ≠ 0
        then (1 : Int) else 0) = (if P ∧ Q then (1 : Int) else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem rfc_eval_digitAt {E : Env} {m : Mem} {idx : SExpr} {c : UInt8}
    {k n : Nat}
    (hidxty : idx.ty = .u64)
    (hidx : evalExpr E m idx = .ok (.int (k : Int)))
    (hn : E "n" = some (.int (n : Int)))
    (hk64 : k < 2 ^ 64) (hn64 : n < 2 ^ 64)
    (hcell : m.cell? b (o + k) = some (.byte c))
    (hdata : E "data" = some (.ptr b o)) :
    evalExpr E m (rfcDigitAt idx) =
      .ok (.int (if k < n ∧ isDigitNat c.toNat then 1 else 0)) := by
  have hb := rfc_eval_inBounds hidxty hidx hn hk64 hn64
  have hbyte := rfc_eval_byteAt hdata hidxty hidx hk64 hcell
  have h1 := rfc_eval_le_const hbyte (d := 48) (by decide)
  have h2 := rfc_eval_le_const57 hbyte (d := 57) (by decide)
  simp only [rfcDigitAt]
  have h12 := rfc_eval_land hb h1
  have h12' : evalExpr E m ((rfcInBounds idx).land
      (.cmp .le (.num 48 .int) (rfcByteAt idx))) =
      .ok (.int (if k < n ∧ 48 ≤ c.toNat then 1 else 0)) := by
    rw [h12, rfc_ite_int_and]
  have h123 := rfc_eval_land (a := ((rfcInBounds idx).land
      (.cmp .le (.num 48 .int) (rfcByteAt idx)))) (b :=
      (.cmp .le (rfcByteAt idx) (.num 57 .int)))
      (x := if k < n ∧ 48 ≤ c.toNat then 1 else 0)
      (y := if c.toNat ≤ 57 then 1 else 0) h12' h2
  rw [h123, rfc_ite_int_and]
  by_cases hkn : k < n <;> by_cases h48 : 48 ≤ c.toNat <;> by_cases h57 : c.toNat ≤ 57 <;>
    simp [hkn, h48, h57, isDigitNat]

/-! ## Branch-condition evaluations -/

theorem rfc_val_compare_gt_u64 (x y : Int)
    (hx0 : 0 ≤ x) (hx : x < 2 ^ 64) (hy0 : 0 ≤ y) (hy : y < 2 ^ 64) :
    Val.compare .u64 .gt (.int x) (.int y) = .ok (.int (if x > y then 1 else 0)) := by
  simp only [Val.compare, cmpOpToVal]
  rw [rfc_interpret_u64_of hx0 hx, rfc_interpret_u64_of hy0 hy]
  by_cases h : x > y <;> simp [h]

theorem rfc_evalCond_int {E : Env} {m : Mem} {e : SExpr} {z : Int}
    (h : evalExpr E m e = .ok (.int z)) : evalCond E m e = .ok (z ≠ 0) := by
  simp only [evalCond, h, Val.truthy]

theorem rfc_evalCond_land_true {E : Env} {m : Mem} {a b : SExpr}
    {Pa Pb : Prop} [Decidable Pa] [Decidable Pb]
    (ha : evalExpr E m a = .ok (.int (if Pa then 1 else 0))) (hPa : Pa)
    (hb : evalExpr E m b = .ok (.int (if Pb then 1 else 0))) :
    evalCond E m (.land a b) = .ok (decide Pb) := by
  have ht : Val.truthy (.int (if Pa then 1 else 0)) = .ok true := by
    simp [Val.truthy, hPa]
  rw [evalCond, Fragment.frag_evalExpr_land_true ha ht, hb]
  simp only [Val.truthy]
  by_cases hPb : Pb <;> simp [hPb]

theorem rfc_evalCond_land_false {E : Env} {m : Mem} {a b : SExpr}
    {Pa : Prop} [Decidable Pa] (ha : evalExpr E m a = .ok (.int (if Pa then 1 else 0)))
    (hPa : ¬ Pa) : evalCond E m (.land a b) = .ok false := by
  have ht : Val.truthy (.int (if Pa then 1 else 0)) = .ok false := by
    simp [Val.truthy, hPa]
  rw [evalCond, Fragment.frag_evalExpr_land_false ha ht]
  rfl

theorem rfc_evalCond_not {E : Env} {m : Mem} {a : SExpr} {P : Prop}
    [Decidable P] (ha : evalExpr E m a = .ok (.int (if P then 1 else 0))) :
    evalCond E m (.un .not a .int) = .ok (decide (¬ P)) := by
  simp only [evalCond, evalExpr, ha, Val.unary, Val.truthy]
  by_cases hP : P <;> simp [hP]

theorem rfc_evalByteIs_bs {bs : List UInt8} {b o n : Nat} {m : Mem} {E : Env}
    {idx : SExpr} {k : Nat} {d : Nat}
    (hdata : E "data" = some (.ptr b o)) (hidxty : idx.ty = .u64)
    (hidx : evalExpr E m idx = .ok (.int (k : Int))) (hk64 : k < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hkn : k < n) (hlen : bs.length = n)
    (hd : d < 256) :
    evalExpr E m (rfcByteIs idx d) =
      .ok (.int (if bs.get? k = some (UInt8.ofNat d) then 1 else 0)) := by
  have hcell : m.cell? b (o + k) = some (.byte (bs.get ⟨k, by omega⟩)) :=
    hbytes k (by omega)
  have hbyte := rfc_eval_byteAt hdata hidxty hidx hk64 hcell
  rw [rfc_eval_byteIs hbyte d (by omega)]
  have hget : bs.get? k = some (bs.get ⟨k, by omega⟩) :=
    List.getElem?_eq_getElem (by omega)
  rw [hget]
  by_cases h : (bs.get ⟨k, by omega⟩).toNat = d
  · have hU : (bs.get ⟨k, by omega⟩) = UInt8.ofNat d := by
      rw [← UInt8.toNat_inj]
      exact h.trans (UInt8.toNat_ofNat_of_lt hd).symm
    simp only [Option.some.injEq]
    rw [if_pos h, if_pos hU]
  · have hU : ¬ (bs.get ⟨k, by omega⟩) = UInt8.ofNat d := by
      intro hh; apply h; rw [hh]; exact UInt8.toNat_ofNat_of_lt hd
    simp only [Option.some.injEq]
    rw [if_neg h, if_neg hU]

theorem rfc_evalCond_minus {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hs : s ≤ n) :
    evalCond (rfcEnvAt b o i n s d e) m rfcMinusCond =
      .ok (decide (s < n ∧ bs.get? s = some 0x2D)) := by
  have hs64 : s < 2 ^ 64 := by omega
  unfold rfcMinusCond
  by_cases hsn : s < n
  · have hb := rfc_eval_inBounds (E := rfcEnvAt b o i n s d e)
      (m := m) (idx := .var "s" .u64) (k := s) (n := n) rfl
      (rfc_eval_var (rfcEnvAt_s b o i n s d e))
      (rfcEnvAt_n b o i n s d e) hs64 hn64
    have hbi := rfc_evalByteIs_bs (bs := bs) (b := b) (o := o) (n := n)
      (m := m) (E := rfcEnvAt b o i n s d e) (idx := .var "s" .u64)
      (k := s) (d := 45) (rfcEnvAt_data b o i n s d e) rfl
      (rfc_eval_var (rfcEnvAt_s b o i n s d e)) hs64 hbytes hsn hlen (by decide)
    rw [rfc_evalCond_land_true hb hsn hbi]
    have h45 : UInt8.ofNat 45 = (0x2D : UInt8) := by decide
    rw [h45]
    simp [hsn]
  · have hb := rfc_eval_inBounds (E := rfcEnvAt b o i n s d e)
      (m := m) (idx := .var "s" .u64) (k := s) (n := n) rfl
      (rfc_eval_var (rfcEnvAt_s b o i n s d e))
      (rfcEnvAt_n b o i n s d e) hs64 hn64
    rw [rfc_evalCond_land_false hb hsn]
    simp [hsn]

theorem rfc_evalCond_digit_s {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hs : s ≤ n) :
    evalCond (rfcEnvAt b o i n s d e) m (rfcNotDigitAt (.var "s" .u64)) =
      .ok (decide (¬ (s < n ∧ isDigitNat (byteOf m b o s)))) := by
  have hs64 : s < 2 ^ 64 := by omega
  unfold rfcNotDigitAt
  by_cases hsn : s < n
  · have hb := rfc_eval_inBounds (E := rfcEnvAt b o i n s d e)
      (m := m) (idx := .var "s" .u64) (k := s) (n := n) rfl
      (rfc_eval_var (rfcEnvAt_s b o i n s d e))
      (rfcEnvAt_n b o i n s d e) hs64 hn64
    have hcell : m.cell? b (o + s) = some (.byte (bs.get ⟨s, by omega⟩)) :=
      hbytes s (by omega)
    have hbyte := rfc_eval_byteAt (E := rfcEnvAt b o i n s d e)
      (rfcEnvAt_data b o i n s d e) rfl
      (rfc_eval_var (rfcEnvAt_s b o i n s d e)) hs64 hcell
    have h1 := rfc_eval_le_const hbyte (d := 48) (by decide)
    have h2 := rfc_eval_le_const57 hbyte (d := 57) (by decide)
    have hbo : byteOf m b o s = (bs.get ⟨s, by omega⟩).toNat := by
      simp [byteOf, hcell]
    have h12 := rfc_eval_land hb h1
    have h12' : evalExpr (rfcEnvAt b o i n s d e) m
        ((rfcInBounds (.var "s" .u64)).land
          (.cmp .le (.num 48 .int) (rfcByteAt (.var "s" .u64)))) =
        .ok (.int (if s < n ∧ 48 ≤ (bs.get ⟨s, by omega⟩).toNat then 1 else 0)) := by
      rw [h12, rfc_ite_int_and]
    have h123 := rfc_eval_land (a := ((rfcInBounds (.var "s" .u64)).land
        (.cmp .le (.num 48 .int) (rfcByteAt (.var "s" .u64)))))
        (b := (.cmp .le (rfcByteAt (.var "s" .u64)) (.num 57 .int)))
        (x := if s < n ∧ 48 ≤ (bs.get ⟨s, by omega⟩).toNat then 1 else 0)
        (y := if (bs.get ⟨s, by omega⟩).toNat ≤ 57 then 1 else 0) h12' h2
    have hpos3 : evalExpr (rfcEnvAt b o i n s d e) m
        (rfcDigitAt (.var "s" .u64)) =
        .ok (.int (if (s < n ∧ 48 ≤ (bs.get ⟨s, by omega⟩).toNat) ∧
          (bs.get ⟨s, by omega⟩).toNat ≤ 57 then 1 else 0)) := by
      rw [show rfcDigitAt (.var "s" .u64) =
        ((rfcInBounds (.var "s" .u64)).land
          (.cmp .le (.num 48 .int) (rfcByteAt (.var "s" .u64)))).land
          (.cmp .le (rfcByteAt (.var "s" .u64)) (.num 57 .int)) from rfl]
      rw [h123, rfc_ite_int_and]
    have hpos : evalExpr (rfcEnvAt b o i n s d e) m
        (rfcDigitAt (.var "s" .u64)) =
        .ok (.int (if s < n ∧ isDigitNat (byteOf m b o s) then 1 else 0)) := by
      have hiff : ((s < n ∧ 48 ≤ (bs.get ⟨s, by omega⟩).toNat) ∧
          (bs.get ⟨s, by omega⟩).toNat ≤ 57) ↔
          (s < n ∧ isDigitNat (byteOf m b o s)) := by
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, by rw [hbo]; exact ⟨h2, h3⟩⟩
        · rintro ⟨h1, h2⟩
          rw [hbo] at h2
          exact ⟨⟨h1, h2.1⟩, h2.2⟩
      rw [hpos3]
      by_cases hL : (s < n ∧ 48 ≤ (bs.get ⟨s, by omega⟩).toNat) ∧
          (bs.get ⟨s, by omega⟩).toNat ≤ 57
      · have hR : s < n ∧ isDigitNat (byteOf m b o s) := hiff.mp hL
        rw [if_pos hL, if_pos hR]
      · have hR : ¬ (s < n ∧ isDigitNat (byteOf m b o s)) := fun h => hL (hiff.mpr h)
        rw [if_neg hL, if_neg hR]
    rw [rfc_evalCond_not (P := s < n ∧ isDigitNat (byteOf m b o s)) hpos]
  · have hb := rfc_eval_inBounds (E := rfcEnvAt b o i n s d e)
      (m := m) (idx := .var "s" .u64) (k := s) (n := n) rfl
      (rfc_eval_var (rfcEnvAt_s b o i n s d e))
      (rfcEnvAt_n b o i n s d e) hs64 hn64
    have h1 : evalExpr (rfcEnvAt b o i n s d e) m
        ((rfcInBounds (.var "s" .u64)).land
          (.cmp .le (.num 48 .int) (rfcByteAt (.var "s" .u64)))) = .ok (.int 0) := by
      have ht : Val.truthy (.int (if s < n then 1 else 0)) = .ok false := by
        simp [Val.truthy, hsn]
      rw [Fragment.frag_evalExpr_land_false hb ht]
    have hfalse : evalExpr (rfcEnvAt b o i n s d e) m
        (rfcDigitAt (.var "s" .u64)) = .ok (.int 0) := by
      rw [show rfcDigitAt (.var "s" .u64) =
        ((rfcInBounds (.var "s" .u64)).land
          (.cmp .le (.num 48 .int) (rfcByteAt (.var "s" .u64)))).land
          (.cmp .le (rfcByteAt (.var "s" .u64)) (.num 57 .int)) from rfl]
      have ht : Val.truthy (.int (0 : Int)) = .ok false := rfl
      rw [Fragment.frag_evalExpr_land_false h1 ht]
    have hpos : evalExpr (rfcEnvAt b o i n s d e) m
        (rfcDigitAt (.var "s" .u64)) =
        .ok (.int (if s < n ∧ isDigitNat (byteOf m b o s) then 1 else 0)) := by
      rw [hfalse]
      simp [hsn]
    rw [rfc_evalCond_not (P := s < n ∧ isDigitNat (byteOf m b o s)) hpos]

/-! ## Remaining branch conditions -/

theorem rfc_val_compare_eq_u64 (x y : Int) :
    Val.compare .u64 .eq (.int x) (.int y) = .ok (.int (if x = y then 1 else 0)) := by
  simp only [Val.compare, cmpOpToVal]
  by_cases h : x = y <;> simp [h]

theorem rfc_ite_int_and_neg (P Q : Prop) [Decidable P] [Decidable Q] :
    (if (if P then (1 : Int) else 0) ≠ 0 ∧ (if Q then (0 : Int) else 1) ≠ 0
        then (1 : Int) else 0) = (if P ∧ ¬ Q then (1 : Int) else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem rfc_boundary_iff (c : UInt8) :
    (∀ d ∈ ([34, 44, 58, 91, 93, 123, 125, 32, 9, 10, 13] : List Nat), c.toNat ≠ d) ↔
      isScalarByte c = true := by
  rw [rfc_isScalarByte_true_nat]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hc; exact h 34 (by decide) (by rw [hc]; decide)
    · intro hc; exact h 44 (by decide) (by rw [hc]; decide)
    · intro hc; exact h 58 (by decide) (by rw [hc]; decide)
    · intro hc; exact h 91 (by decide) (by rw [hc]; decide)
    · intro hc; exact h 93 (by decide) (by rw [hc]; decide)
    · intro hc; exact h 123 (by decide) (by rw [hc]; decide)
    · intro hc; exact h 125 (by decide) (by rw [hc]; decide)
    · intro hc; exact h 32 (by decide) (by rw [hc]; decide)
    · intro hc; exact h 9 (by decide) (by rw [hc]; decide)
    · intro hc; exact h 10 (by decide) (by rw [hc]; decide)
    · intro hc; exact h 13 (by decide) (by rw [hc]; decide)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro hc; exact h1 (UInt8.toNat_inj.mp (by exact_mod_cast hc))
    · intro hc; exact h2 (UInt8.toNat_inj.mp (by exact_mod_cast hc))
    · intro hc; exact h3 (UInt8.toNat_inj.mp (by exact_mod_cast hc))
    · intro hc; exact h4 (UInt8.toNat_inj.mp (by exact_mod_cast hc))
    · intro hc; exact h5 (UInt8.toNat_inj.mp (by exact_mod_cast hc))
    · intro hc; exact h6 (UInt8.toNat_inj.mp (by exact_mod_cast hc))
    · intro hc; exact h7 (UInt8.toNat_inj.mp (by exact_mod_cast hc))
    · intro hc; exact h8 (UInt8.toNat_inj.mp (by exact_mod_cast hc))
    · intro hc; exact h9 (UInt8.toNat_inj.mp (by exact_mod_cast hc))
    · intro hc; exact h10 (UInt8.toNat_inj.mp (by exact_mod_cast hc))
    · intro hc; exact h11 (UInt8.toNat_inj.mp (by exact_mod_cast hc))

theorem rfc_eval_neChain (l : List Nat) {E : Env} {m : Mem} {idx : SExpr}
    {c : UInt8} {acc : SExpr} {P : Prop} [Decidable P]
    (hacc : evalExpr E m acc = .ok (.int (if P then 1 else 0)))
    (hne : ∀ d ∈ l, evalExpr E m (.cmp .ne (rfcByteAt idx) (.num d .int)) =
      .ok (.int (if c.toNat = d then 0 else 1))) :
    evalExpr E m (l.foldl (fun acc d =>
        acc.land (.cmp .ne (rfcByteAt idx) (.num d .int))) acc) =
      .ok (.int (if P ∧ ∀ d ∈ l, c.toNat ≠ d then 1 else 0)) := by
  induction l generalizing acc P with
  | nil =>
      simp only [List.foldl]
      by_cases hP : P
      · have hT : (∀ d ∈ ([] : List Nat), c.toNat ≠ d) := by simp
        rw [hacc, if_pos hP, if_pos (show P ∧ (∀ d ∈ ([] : List Nat), c.toNat ≠ d) from ⟨hP, hT⟩)]
      · rw [hacc, if_neg hP, if_neg (show ¬ (P ∧ (∀ d ∈ ([] : List Nat), c.toNat ≠ d)) from fun h => hP h.1)]
  | cons a as ih =>
      have hne_a := hne a (by simp)
      have hland := rfc_eval_land hacc hne_a
      have hland' : evalExpr E m (acc.land (.cmp .ne (rfcByteAt idx) (.num a .int))) =
          .ok (.int (if P ∧ c.toNat ≠ a then 1 else 0)) := by
        rw [hland]
        by_cases h1 : P <;> by_cases h2 : c.toNat = a <;> simp [h1, h2]
      have hne' : ∀ d ∈ as, evalExpr E m (.cmp .ne (rfcByteAt idx) (.num d .int)) =
          .ok (.int (if c.toNat = d then 0 else 1)) := by
        intro d hd; exact hne d (List.mem_cons_of_mem a hd)
      have hih := ih (acc := acc.land (.cmp .ne (rfcByteAt idx) (.num a .int)))
        (P := P ∧ c.toNat ≠ a) hland' hne'
      change evalExpr E m (List.foldl (fun acc d =>
        acc.land (.cmp .ne (rfcByteAt idx) (.num d .int)))
        (acc.land (.cmp .ne (rfcByteAt idx) (.num a .int))) as) =
        .ok (.int (if P ∧ ∀ d ∈ a :: as, c.toNat ≠ d then 1 else 0))
      rw [hih]
      by_cases hP : P <;> by_cases ha : c.toNat = a <;> simp [hP, ha, List.mem_cons]

theorem rfc_evalCond_dzero {b o i n s d e : Nat} {m : Mem}
    (hd64 : d < 2 ^ 64) :
    evalCond (rfcEnvAt b o i n s d e) m
        (.cmp .eq (.var "d" .u64) (.num 0 .int)) = .ok (decide (d = 0)) := by
  have hd0 : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg _
  have hdv : evalExpr (rfcEnvAt b o i n s d e) m (.var "d" .u64) = .ok (.int (d : Int)) :=
    rfc_eval_var (rfcEnvAt_d b o i n s d e)
  have hn0 : evalExpr (rfcEnvAt b o i n s d e) m (.num 0 .int) = .ok (.int 0) := rfl
  have hcmp := Fragment.frag_evalExpr_cmp (tc := .u64) (op := SCmpOp.eq)
    (by rfl) hdv hn0
  have heval : evalExpr (rfcEnvAt b o i n s d e) m
      (.cmp .eq (.var "d" .u64) (.num 0 .int)) =
      .ok (.int (if (d : Int) = 0 then 1 else 0)) := by
    rw [hcmp]
    simp only [SExpr.ty, STy.target]
    rw [rfc_cast_u64_u64 hd0 (by exact_mod_cast hd64)]
    rw [rfc_cast_int_u64 (by decide) (by decide)]
    change Val.compare .u64 .eq (.int (d : Int)) (.int 0) =
      .ok (.int (if (d : Int) = 0 then 1 else 0))
    rw [rfc_val_compare_eq_u64 (d : Int) 0]
  rw [rfc_evalCond_int heval]
  by_cases h : d = 0
  · have hh : (d : Int) = (0 : Int) := by exact_mod_cast h
    simp [h, hh]
  · have hh : (d : Int) ≠ (0 : Int) := by
      intro hh; exact h (by exact_mod_cast hh)
    simp [h, hh]

/-! ## The remaining conditions -/

theorem rfc_ite_int_or (P Q : Prop) [Decidable P] [Decidable Q] :
    (if (if P then (1 : Int) else 0) ≠ 0 ∨ (if Q then (1 : Int) else 0) ≠ 0
        then (1 : Int) else 0) = (if P ∨ Q then (1 : Int) else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem rfc_evalCond_lead {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hsn : s < n)
    (hs1 : s + 1 < 2 ^ 64) (hd64 : d < 2 ^ 64) :
    evalCond (rfcEnvAt b o i n s d e) m
        ((rfcByteIs (.var "s" .u64) 48).land
          (.cmp .gt (.var "d" .u64)
            (.arith .add (.var "s" .u64) (.num 1 .int) .u64))) =
      .ok (decide (bs.get? s = some 0x30 ∧ s + 1 < d)) := by
  have hs64 : s < 2 ^ 64 := by omega
  have hbi := rfc_evalByteIs_bs (bs := bs) (b := b) (o := o) (n := n)
    (m := m) (E := rfcEnvAt b o i n s d e) (idx := .var "s" .u64)
    (k := s) (d := 48) (rfcEnvAt_data b o i n s d e) rfl
    (rfc_eval_var (rfcEnvAt_s b o i n s d e)) hs64 hbytes hsn hlen (by decide)
  have hd0 : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg _
  have hd' : (d : Int) < 2 ^ 64 := by exact_mod_cast hd64
  have hinc : evalExpr (rfcEnvAt b o i n s d e) m
      (.arith .add (.var "s" .u64) (.num 1 .int) .u64) =
      .ok (.int ((s + 1 : Nat) : Int)) :=
    rfc_eval_arith_add1 (rfcEnvAt_s b o i n s d e) hs1
  have hs10 : (0 : Int) ≤ ((s + 1 : Nat) : Int) := Int.natCast_nonneg _
  have hs1' : ((s + 1 : Nat) : Int) < 2 ^ 64 := by exact_mod_cast hs1
  have hdv : evalExpr (rfcEnvAt b o i n s d e) m (.var "d" .u64) = .ok (.int (d : Int)) :=
    rfc_eval_var (rfcEnvAt_d b o i n s d e)
  have hgt := Fragment.frag_evalExpr_cmp (tc := .u64) (op := SCmpOp.gt)
    (by rfl) hdv hinc
  have hgtv : evalExpr (rfcEnvAt b o i n s d e) m
      (.cmp .gt (.var "d" .u64) (.arith .add (.var "s" .u64) (.num 1 .int) .u64)) =
      .ok (.int (if (d : Int) > ((s + 1 : Nat) : Int) then 1 else 0)) := by
    rw [hgt]
    simp only [SExpr.ty, STy.target]
    rw [rfc_cast_u64_u64 hd0 hd']
    rw [rfc_cast_u64_u64 hs10 hs1']
    change Val.compare .u64 .gt (.int (d : Int)) (.int ((s + 1 : Nat) : Int)) =
      .ok (.int (if (d : Int) > ((s + 1 : Nat) : Int) then 1 else 0))
    rw [rfc_val_compare_gt_u64 (d : Int) ((s + 1 : Nat) : Int) hd0 hd' hs10 hs1']
  by_cases hP : bs.get? s = some 0x30
  · rw [rfc_evalCond_land_true hbi hP hgtv]
    have hh : (d : Int) > ((s + 1 : Nat) : Int) ↔ s + 1 < d := by
      constructor <;> intro h <;> omega
    have hdec : decide ((d : Int) > ((s + 1 : Nat) : Int)) = decide (s + 1 < d) := by
      by_cases h : (d : Int) > ((s + 1 : Nat) : Int)
      · have h2 : s + 1 < d := hh.mp h
        have h2i : (s : Int) + 1 < (d : Int) := by exact_mod_cast h2
        simp [h, h2, h2i]
      · have h2 : ¬ s + 1 < d := fun hh2 => h (hh.mpr hh2)
        have h2le : (d : Int) ≤ (s : Int) + 1 := by
          have : ¬ ((d : Int) > ((s + 1 : Nat) : Int)) := h
          push_cast at this
          omega
        simp [h, h2, h2le]
    rw [hdec]
    by_cases hq : s + 1 < d <;> simp [hP, hq]
  · rw [rfc_evalCond_land_false hbi hP]
    simp [hP]

theorem rfc_evalCond_frac {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) :
    evalCond (rfcEnvAt b o i n s d e) m rfcFracCond =
      .ok (decide (e < n ∧ bs.get? e = some 0x2E)) := by
  have he64 : e < 2 ^ 64 := by omega
  unfold rfcFracCond
  have hb := rfc_eval_inBounds (E := rfcEnvAt b o i n s d e)
      (m := m) (idx := .var "e" .u64) (k := e) (n := n) rfl
      (rfc_eval_var (rfcEnvAt_e b o i n s d e))
      (rfcEnvAt_n b o i n s d e) he64 hn64
  by_cases hen : e < n
  · have hbi := rfc_evalByteIs_bs (bs := bs) (b := b) (o := o) (n := n)
      (m := m) (E := rfcEnvAt b o i n s d e) (idx := .var "e" .u64)
      (k := e) (d := 46) (rfcEnvAt_data b o i n s d e) rfl
      (rfc_eval_var (rfcEnvAt_e b o i n s d e)) he64 hbytes hen hlen (by decide)
    rw [rfc_evalCond_land_true hb hen hbi]
    have h46 : UInt8.ofNat 46 = (0x2E : UInt8) := by decide
    rw [h46]
    simp [hen]
  · rw [rfc_evalCond_land_false hb hen]
    simp [hen]

theorem rfc_evalCond_exp {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) :
    evalCond (rfcEnvAt b o i n s d e) m rfcExpCond =
      .ok (decide (e < n ∧ (bs.get? e = some 0x65 ∨ bs.get? e = some 0x45))) := by
  have he64 : e < 2 ^ 64 := by omega
  unfold rfcExpCond
  have hb := rfc_eval_inBounds (E := rfcEnvAt b o i n s d e)
      (m := m) (idx := .var "e" .u64) (k := e) (n := n) rfl
      (rfc_eval_var (rfcEnvAt_e b o i n s d e))
      (rfcEnvAt_n b o i n s d e) he64 hn64
  by_cases hen : e < n
  · have h1 := rfc_evalByteIs_bs (bs := bs) (b := b) (o := o) (n := n)
      (m := m) (E := rfcEnvAt b o i n s d e) (idx := .var "e" .u64)
      (k := e) (d := 101) (rfcEnvAt_data b o i n s d e) rfl
      (rfc_eval_var (rfcEnvAt_e b o i n s d e)) he64 hbytes hen hlen (by decide)
    have h2 := rfc_evalByteIs_bs (bs := bs) (b := b) (o := o) (n := n)
      (m := m) (E := rfcEnvAt b o i n s d e) (idx := .var "e" .u64)
      (k := e) (d := 69) (rfcEnvAt_data b o i n s d e) rfl
      (rfc_eval_var (rfcEnvAt_e b o i n s d e)) he64 hbytes hen hlen (by decide)
    have hlor := rfc_eval_lor h1 h2
    have hlor' : evalExpr (rfcEnvAt b o i n s d e) m
        ((rfcByteIs (.var "e" .u64) 101).lor (rfcByteIs (.var "e" .u64) 69)) =
        .ok (.int (if bs.get? e = some (UInt8.ofNat 101) ∨
          bs.get? e = some (UInt8.ofNat 69) then 1 else 0)) := by
      rw [hlor]
      by_cases hq1 : bs.get? e = some (UInt8.ofNat 101) <;>
        by_cases hq2 : bs.get? e = some (UInt8.ofNat 69) <;> simp [hq1, hq2]
    rw [rfc_evalCond_land_true hb hen hlor']
    have h101 : UInt8.ofNat 101 = (0x65 : UInt8) := by decide
    have h69 : UInt8.ofNat 69 = (0x45 : UInt8) := by decide
    rw [h101, h69]
    simp [hen]
  · rw [rfc_evalCond_land_false hb hen]
    simp [hen]

/-! ## Sign, digit-at-e and boundary -/

theorem rfc_evalCond_sign {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) :
    evalCond (rfcEnvAt b o i n s d e) m rfcSignCond =
      .ok (decide (e < n ∧ (bs.get? e = some 0x2B ∨ bs.get? e = some 0x2D))) := by
  have he64 : e < 2 ^ 64 := by omega
  unfold rfcSignCond
  have hb := rfc_eval_inBounds (E := rfcEnvAt b o i n s d e)
      (m := m) (idx := .var "e" .u64) (k := e) (n := n) rfl
      (rfc_eval_var (rfcEnvAt_e b o i n s d e))
      (rfcEnvAt_n b o i n s d e) he64 hn64
  by_cases hen : e < n
  · have h1 := rfc_evalByteIs_bs (bs := bs) (b := b) (o := o) (n := n)
      (m := m) (E := rfcEnvAt b o i n s d e) (idx := .var "e" .u64)
      (k := e) (d := 43) (rfcEnvAt_data b o i n s d e) rfl
      (rfc_eval_var (rfcEnvAt_e b o i n s d e)) he64 hbytes hen hlen (by decide)
    have h2 := rfc_evalByteIs_bs (bs := bs) (b := b) (o := o) (n := n)
      (m := m) (E := rfcEnvAt b o i n s d e) (idx := .var "e" .u64)
      (k := e) (d := 45) (rfcEnvAt_data b o i n s d e) rfl
      (rfc_eval_var (rfcEnvAt_e b o i n s d e)) he64 hbytes hen hlen (by decide)
    have hlor := rfc_eval_lor h1 h2
    have hlor' : evalExpr (rfcEnvAt b o i n s d e) m
        ((rfcByteIs (.var "e" .u64) 43).lor (rfcByteIs (.var "e" .u64) 45)) =
        .ok (.int (if bs.get? e = some (UInt8.ofNat 43) ∨
          bs.get? e = some (UInt8.ofNat 45) then 1 else 0)) := by
      rw [hlor]
      by_cases hq1 : bs.get? e = some (UInt8.ofNat 43) <;>
        by_cases hq2 : bs.get? e = some (UInt8.ofNat 45) <;> simp [hq1, hq2]
    rw [rfc_evalCond_land_true hb hen hlor']
    have h43 : UInt8.ofNat 43 = (0x2B : UInt8) := by decide
    have h45 : UInt8.ofNat 45 = (0x2D : UInt8) := by decide
    rw [h43, h45]
    simp [hen]
  · rw [rfc_evalCond_land_false hb hen]
    simp [hen]

theorem rfc_evalCond_digit_e {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) :
    evalCond (rfcEnvAt b o i n s d e) m (rfcNotDigitAt (.var "e" .u64)) =
      .ok (decide (¬ (e < n ∧ isDigitNat (byteOf m b o e)))) := by
  have he64 : e < 2 ^ 64 := by omega
  unfold rfcNotDigitAt
  by_cases hen : e < n
  · have hb := rfc_eval_inBounds (E := rfcEnvAt b o i n s d e)
      (m := m) (idx := .var "e" .u64) (k := e) (n := n) rfl
      (rfc_eval_var (rfcEnvAt_e b o i n s d e))
      (rfcEnvAt_n b o i n s d e) he64 hn64
    have hcell : m.cell? b (o + e) = some (.byte (bs.get ⟨e, by omega⟩)) :=
      hbytes e (by omega)
    have hbyte := rfc_eval_byteAt (E := rfcEnvAt b o i n s d e)
      (rfcEnvAt_data b o i n s d e) rfl
      (rfc_eval_var (rfcEnvAt_e b o i n s d e)) he64 hcell
    have h1 := rfc_eval_le_const hbyte (d := 48) (by decide)
    have h2 := rfc_eval_le_const57 hbyte (d := 57) (by decide)
    have hbo : byteOf m b o e = (bs.get ⟨e, by omega⟩).toNat := by
      simp [byteOf, hcell]
    have h12 := rfc_eval_land hb h1
    have h12' : evalExpr (rfcEnvAt b o i n s d e) m
        ((rfcInBounds (.var "e" .u64)).land
          (.cmp .le (.num 48 .int) (rfcByteAt (.var "e" .u64)))) =
        .ok (.int (if e < n ∧ 48 ≤ (bs.get ⟨e, by omega⟩).toNat then 1 else 0)) := by
      rw [h12, rfc_ite_int_and]
    have h123 := rfc_eval_land (a := ((rfcInBounds (.var "e" .u64)).land
        (.cmp .le (.num 48 .int) (rfcByteAt (.var "e" .u64)))))
        (b := (.cmp .le (rfcByteAt (.var "e" .u64)) (.num 57 .int)))
        (x := if e < n ∧ 48 ≤ (bs.get ⟨e, by omega⟩).toNat then 1 else 0)
        (y := if (bs.get ⟨e, by omega⟩).toNat ≤ 57 then 1 else 0) h12' h2
    have hpos3 : evalExpr (rfcEnvAt b o i n s d e) m
        (rfcDigitAt (.var "e" .u64)) =
        .ok (.int (if (e < n ∧ 48 ≤ (bs.get ⟨e, by omega⟩).toNat) ∧
          (bs.get ⟨e, by omega⟩).toNat ≤ 57 then 1 else 0)) := by
      rw [show rfcDigitAt (.var "e" .u64) =
        ((rfcInBounds (.var "e" .u64)).land
          (.cmp .le (.num 48 .int) (rfcByteAt (.var "e" .u64)))).land
          (.cmp .le (rfcByteAt (.var "e" .u64)) (.num 57 .int)) from rfl]
      rw [h123, rfc_ite_int_and]
    have hpos : evalExpr (rfcEnvAt b o i n s d e) m
        (rfcDigitAt (.var "e" .u64)) =
        .ok (.int (if e < n ∧ isDigitNat (byteOf m b o e) then 1 else 0)) := by
      have hiff : ((e < n ∧ 48 ≤ (bs.get ⟨e, by omega⟩).toNat) ∧
          (bs.get ⟨e, by omega⟩).toNat ≤ 57) ↔
          (e < n ∧ isDigitNat (byteOf m b o e)) := by
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, by rw [hbo]; exact ⟨h2, h3⟩⟩
        · rintro ⟨h1, h2⟩
          rw [hbo] at h2
          exact ⟨⟨h1, h2.1⟩, h2.2⟩
      rw [hpos3]
      by_cases hL : (e < n ∧ 48 ≤ (bs.get ⟨e, by omega⟩).toNat) ∧
          (bs.get ⟨e, by omega⟩).toNat ≤ 57
      · have hR : e < n ∧ isDigitNat (byteOf m b o e) := hiff.mp hL
        rw [if_pos hL, if_pos hR]
      · have hR : ¬ (e < n ∧ isDigitNat (byteOf m b o e)) := fun h => hL (hiff.mpr h)
        rw [if_neg hL, if_neg hR]
    rw [rfc_evalCond_not (P := e < n ∧ isDigitNat (byteOf m b o e)) hpos]
  · have hb := rfc_eval_inBounds (E := rfcEnvAt b o i n s d e)
      (m := m) (idx := .var "e" .u64) (k := e) (n := n) rfl
      (rfc_eval_var (rfcEnvAt_e b o i n s d e))
      (rfcEnvAt_n b o i n s d e) he64 hn64
    have h1 : evalExpr (rfcEnvAt b o i n s d e) m
        ((rfcInBounds (.var "e" .u64)).land
          (.cmp .le (.num 48 .int) (rfcByteAt (.var "e" .u64)))) = .ok (.int 0) := by
      have ht : Val.truthy (.int (if e < n then 1 else 0)) = .ok false := by
        simp [Val.truthy, hen]
      rw [Fragment.frag_evalExpr_land_false hb ht]
    have hfalse : evalExpr (rfcEnvAt b o i n s d e) m
        (rfcDigitAt (.var "e" .u64)) = .ok (.int 0) := by
      rw [show rfcDigitAt (.var "e" .u64) =
        ((rfcInBounds (.var "e" .u64)).land
          (.cmp .le (.num 48 .int) (rfcByteAt (.var "e" .u64)))).land
          (.cmp .le (rfcByteAt (.var "e" .u64)) (.num 57 .int)) from rfl]
      have ht : Val.truthy (.int (0 : Int)) = .ok false := rfl
      rw [Fragment.frag_evalExpr_land_false h1 ht]
    have hpos : evalExpr (rfcEnvAt b o i n s d e) m
        (rfcDigitAt (.var "e" .u64)) =
        .ok (.int (if e < n ∧ isDigitNat (byteOf m b o e) then 1 else 0)) := by
      rw [hfalse]
      simp [hen]
    rw [rfc_evalCond_not (P := e < n ∧ isDigitNat (byteOf m b o e)) hpos]

theorem rfc_evalBoundary {bs : List UInt8} {b o i n s d e : Nat} {m : Mem} {cc : UInt8}
    (hb : evalExpr (rfcEnvAt b o i n s d e) m
      (rfcInBounds (.var "e" .u64)) = .ok (.int (if e < n then 1 else 0)))
    (hbyte : evalExpr (rfcEnvAt b o i n s d e) m
      (rfcByteAt (.var "e" .u64)) = .ok (.int (cc.toNat : Int))) :
    evalExpr (rfcEnvAt b o i n s d e) m (rfcBoundaryAt (.var "e" .u64)) =
      .ok (.int (if e < n ∧ isScalarByte cc = true then 1 else 0)) := by
  unfold rfcBoundaryAt
  have hne : ∀ d ∈ ([34, 44, 58, 91, 93, 123, 125, 32, 9, 10, 13] : List Nat),
      evalExpr (rfcEnvAt b o i n s d e) m
        (.cmp .ne (rfcByteAt (.var "e" .u64)) (.num d .int)) =
        .ok (.int (if cc.toNat = d then 0 else 1)) := by
    intro d hd
    have hdlt : d < 2 ^ 31 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact rfc_eval_byteNe hbyte d hdlt
  have hchain := rfc_eval_neChain (l := ([34, 44, 58, 91, 93, 123, 125, 32, 9, 10, 13] : List Nat))
    (idx := .var "e" .u64) (c := cc) (P := e < n) hb hne
  rw [hchain]
  by_cases hc : isScalarByte cc = true
  · have hT : (∀ d ∈ ([34, 44, 58, 91, 93, 123, 125, 32, 9, 10, 13] : List Nat),
        cc.toNat ≠ d) := (rfc_boundary_iff cc).mpr hc
    by_cases hen : e < n
    · rw [if_pos (show e < n ∧ (∀ d ∈ ([34, 44, 58, 91, 93, 123, 125, 32, 9, 10, 13] : List Nat),
          cc.toNat ≠ d) from ⟨hen, hT⟩),
          if_pos (show e < n ∧ isScalarByte cc = true from ⟨hen, hc⟩)]
    · rw [if_neg (fun h => hen h.1), if_neg (fun h => hen h.1)]
  · have hc' : isScalarByte cc = false := by
      cases h : isScalarByte cc <;> simp_all
    have hT : ¬ (∀ d ∈ ([34, 44, 58, 91, 93, 123, 125, 32, 9, 10, 13] : List Nat),
        cc.toNat ≠ d) := by
      intro h; exact hc ((rfc_boundary_iff cc).mp h)
    rw [if_neg (fun hh => hT hh.2),
      if_neg (fun hh : e < n ∧ isScalarByte cc = true => hc hh.2)]

/-! ## Source steps and packaged intermediate runs -/

inductive rfc_Steps : SState → SState → Prop where
  | refl (s : SState) : rfc_Steps s s
  | step {s t u : SState} (h : SStep s (.step t)) (h' : rfc_Steps t u) : rfc_Steps s u

namespace rfc_Steps

theorem sound {s t : SState} (h : rfc_Steps s t) : ∃ n, SRunN s n (.step t) := by
  induction h with
  | refl s => exact ⟨0, SRunN.zero s⟩
  | step h hs ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, SRunN.step h hn⟩

theorem trans {s t u : SState} (h : rfc_Steps s t) (h' : rfc_Steps t u) : rfc_Steps s u := by
  induction h with
  | refl s => exact h'
  | step h hs ih => exact .step h (ih h')

end rfc_Steps

theorem rfc_Steps_one {s t : SState} (h : SStep s (.step t)) : rfc_Steps s t :=
  .step h (.refl t)

/-- A packaged run of a body statement to a return site with a continuation
that passes to `k`. -/
def rfc_Ends (p : Program) (retTy : STy) (env : Env) (m : Mem) (k0 k : SCont)
    (stmt : SStmt) (v : Val) (m' : Mem) : Prop :=
  ∃ (n : Nat) (e : SExpr) (env' : Env) (kw : SCont),
    SRunN ⟨env, m, p, retTy, stmt, k⟩ n
      (.step ⟨env', m', p, retTy, .ret (some e), kw⟩) ∧
    RetPass kw k0 ∧ evalExpr env' m' e = .ok v ∧ castVal e.ty retTy v = .ok v

theorem rfc_Ends_steps {p : Program} {retTy : STy} {env : Env} {m : Mem}
    {k0 k : SCont} {stmt : SStmt} {env2 : Env} {m2 : Mem} {k2 : SCont} {stmt2 : SStmt}
    {v : Val} {m' : Mem}
    (h : rfc_Steps ⟨env, m, p, retTy, stmt, k⟩ ⟨env2, m2, p, retTy, stmt2, k2⟩)
    (hE : rfc_Ends p retTy env2 m2 k0 k2 stmt2 v m') :
    rfc_Ends p retTy env m k0 k stmt v m' := by
  obtain ⟨n, ht⟩ := h.sound
  obtain ⟨n', e, env', kw, hrun, hpass, he, hcast⟩ := hE
  exact ⟨n + n', e, env', kw, sRunN_append ht hrun, hpass, he, hcast⟩

theorem rfc_Step_seq {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {a b : SStmt} {k : SCont} :
    SStep ⟨env, m, p, retTy, .seq a b, k⟩ (.step ⟨env, m, p, retTy, a, .seq b k⟩) :=
  SStep.seqStep

theorem rfc_Step_skip {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {b : SStmt} {k : SCont} :
    SStep ⟨env, m, p, retTy, .skip, .seq b k⟩ (.step ⟨env, m, p, retTy, b, k⟩) :=
  SStep.skipStep SResume.seq

theorem rfc_Step_iteT {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {c : SExpr} {t e : SStmt} {k : SCont} (h : evalCond env m c = .ok true) :
    SStep ⟨env, m, p, retTy, .ite c t e, k⟩ (.step ⟨env, m, p, retTy, t, k⟩) :=
  SStep.iteTrue h

theorem rfc_Step_iteF {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {c : SExpr} {t e : SStmt} {k : SCont} (h : evalCond env m c = .ok false) :
    SStep ⟨env, m, p, retTy, .ite c t e, k⟩ (.step ⟨env, m, p, retTy, e, k⟩) :=
  SStep.iteFalse h

theorem rfc_Step_assign {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {x : VarName} {t : STy} {e : SExpr} {v v' : Val} {b : SStmt} {k : SCont}
    (he : evalExpr env m e = .ok v) (hc : castVal e.ty t v = .ok v') :
    SStep ⟨env, m, p, retTy, .assign (.var x t) e, .seq b k⟩
      (.step ⟨Env.update env x v', m, p, retTy, b, k⟩) :=
  SStep.assignLocal he hc SResume.seq

theorem rfc_Ends_ret0_u64 {env : Env} {m : Mem} {k0 kw : SCont}
    (hpass : RetPass kw k0) :
    rfc_Ends shippedProgram .u64 env m k0 kw (.ret (some (.num 0 .int))) (.int 0) m :=
  ⟨0, .num 0 .int, env, kw,
    SRunN.zero ⟨env, m, shippedProgram, .u64, .ret (some (.num 0 .int)), kw⟩,
    hpass, rfl, rfl⟩

/-! ## Body decomposition, call site, and segment runs -/

def rfcRetE : SStmt := .ret (some (.var "e" .u64))

def rfcB11 : SStmt := rfcRetE
def rfcB10 : SStmt := .seq rfcGuard rfcB11
def rfcB9 : SStmt := .seq rfcExpBranch rfcB10
def rfcB8 : SStmt := .seq rfcFracBranch rfcB9
def rfcB7 : SStmt := .seq rfcAssignED rfcB8
def rfcB6 : SStmt := .seq rfcLeadIf rfcB7
def rfcB5 : SStmt := .seq rfcDZeroIf rfcB6
def rfcB4 : SStmt := .seq (rfcScanAt (.var "s" .u64)) rfcB5
def rfcB3 : SStmt := .seq rfcDigitIf rfcB4
def rfcB2 : SStmt := .seq rfcMinusIf rfcB3
def rfcB1 : SStmt := .seq (.decl "e" .u64 (.num 0 .int)) rfcB2
def rfcB0 : SStmt := .seq (.decl "d" .u64 (.num 0 .int)) rfcB1
def rfcStart : SStmt := .seq (.decl "s" .u64 (.var "i" .u64)) rfcB0

theorem rfcBody_start : rfcBody = rfcStart := rfl

theorem rfc_init_steps {b o i n : Nat} {m : Mem} {k : SCont} (hi64 : i < 2 ^ 64) :
    rfc_Steps ⟨rfcInitEnv b o i n, m, shippedProgram, .u64, rfcStart, k⟩
      ⟨rfcEnvAt b o i n i 0 0, m, shippedProgram, .u64, rfcB2, k⟩ := by
  refine rfc_Steps.trans (rfc_Steps_one rfc_Step_seq) ?_
  refine rfc_Steps.trans (rfc_Steps_one (SStep.declOk (v := .int (i : Int))
    (v' := .int (i : Int)) (rfc_eval_var (rfcInitEnv_i b o i n))
    (rfc_cast_u64_u64 (Int.natCast_nonneg i) (by exact_mod_cast hi64)) SResume.seq)) ?_
  refine rfc_Steps.trans (rfc_Steps_one rfc_Step_seq) ?_
  refine rfc_Steps.trans (rfc_Steps_one (SStep.declOk (v := .int 0) (v' := .int 0)
    rfl (rfc_cast_int_u64 (by decide) (by decide)) SResume.seq)) ?_
  refine rfc_Steps.trans (rfc_Steps_one rfc_Step_seq) ?_
  refine rfc_Steps.trans (rfc_Steps_one (SStep.declOk (v := .int 0) (v' := .int 0)
    rfl (rfc_cast_int_u64 (by decide) (by decide)) SResume.seq)) ?_
  rw [rfcInitEnv_updates]
  exact .refl _

theorem rfc_scan_params {f : SFunc} (hfn : shippedProgram.lookup "scan_number" = some f) :
    f.params = [("data", .ptr .u8), ("n", .u64), ("i", .u64)] := by
  have h : (shippedProgram.lookup "scan_number").map (fun g => g.params) =
      some [("data", .ptr .u8), ("n", .u64), ("i", .u64)] := by decide
  rw [hfn] at h
  exact Option.some.inj h

theorem rfc_scan_ret {f : SFunc} (hfn : shippedProgram.lookup "scan_number" = some f) :
    f.ret = .u64 := by
  have h : (shippedProgram.lookup "scan_number").map (fun g => g.ret) = some .u64 := by decide
  rw [hfn] at h
  exact Option.some.inj h

theorem rfc_evalArgs_scan {E : Env} {m : Mem} {idx : SExpr} {s' b o n : Nat}
    (hdata : E "data" = some (.ptr b o)) (hn : E "n" = some (.int (n : Int)))
    (hidx : evalExpr E m idx = .ok (.int (s' : Int))) (hidxty : idx.ty = .u64)
    (hn64 : n < 2 ^ 64) (hs' : s' < 2 ^ 64) :
    evalArgs E m [.var "data" (.ptr .u8), .var "n" .u64, idx] [.ptr .u8, .u64, .u64] =
      .ok [.ptr b o, .int (n : Int), .int (s' : Int)] := by
  have hnv : evalExpr E m (.var "n" .u64) = .ok (.int (n : Int)) := rfc_eval_var hn
  have hdv : evalExpr E m (.var "data" (.ptr .u8)) = .ok (.ptr b o) := rfc_eval_var hdata
  have hdty : (SExpr.var "data" (.ptr .u8)).ty = .ptr .u8 := rfl
  have hnty : (SExpr.var "n" .u64).ty = .u64 := rfl
  simp [evalArgs, hdv, hnv, hidx, hdty, hnty, hidxty, STy.target,
    show castVal (.ptr .u8) (.ptr .u8) (.ptr b o) = .ok (.ptr b o) from rfl,
    rfc_cast_u64_u64 (Int.natCast_nonneg n) (by exact_mod_cast hn64),
    rfc_cast_u64_u64 (Int.natCast_nonneg s') (by exact_mod_cast hs')]

theorem rfc_scan_site {E : Env} {m : Mem} {k : SCont} {rest : SStmt}
    {idx : SExpr} {s' b o n r : Nat} {f : SFunc}
    (hfn : shippedProgram.lookup "scan_number" = some f)
    (hargs : evalArgs E m [.var "data" (.ptr .u8), .var "n" .u64, idx]
      (f.params.map (·.2)) = .ok [.ptr b o, .int (n : Int), .int (s' : Int)])
    (hbody : BodyRun shippedProgram f [.ptr b o, .int (n : Int), .int (s' : Int)] m
      (.frame E (some ("d", .u64)) .u64 (.seq rest k)) (.int (r : Int)) m)
    (hr : r < 2 ^ 64) :
    ∃ n', SRunN ⟨E, m, shippedProgram, .u64,
        .call "scan_number" [.var "data" (.ptr .u8), .var "n" .u64, idx]
          (some ("d", .u64)), .seq rest k⟩ n'
      (.step ⟨Env.update E "d" (.int (r : Int)), m, shippedProgram, .u64, rest, k⟩) := by
  obtain ⟨n, e, env', kw, hrun, hpass, he, hcast⟩ := hbody
  have hret := rfc_scan_ret hfn
  have hcast' : castVal e.ty f.ret (.int (r : Int)) = .ok (.int (r : Int)) := hcast
  have hcast'' : castVal f.ret .u64 (.int (r : Int)) = .ok (.int (r : Int)) := by
    rw [hret]
    exact rfc_cast_u64_u64 (Int.natCast_nonneg r) (by exact_mod_cast hr)
  exact sStep_call_body_run_some hfn hargs hrun hpass he hcast' hcast''

/-! ## Boundary conditions and the run segments -/

theorem rfc_eval_chain_zero (l : List Nat) {E : Env} {m : Mem} {idx : SExpr}
    {acc : SExpr}
    (hacc : evalExpr E m acc = .ok (.int 0)) :
    evalExpr E m (l.foldl (fun acc d =>
        acc.land (.cmp .ne (rfcByteAt idx) (.num d .int))) acc) = .ok (.int 0) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a as ih =>
      have hne := ih (acc := acc.land (.cmp .ne (rfcByteAt idx) (.num a .int)))
        (by
          have ht : Val.truthy (.int (0 : Int)) = .ok false := rfl
          rw [Fragment.frag_evalExpr_land_false hacc ht])
      change evalExpr E m (List.foldl (fun acc d =>
        acc.land (.cmp .ne (rfcByteAt idx) (.num d .int)))
        (acc.land (.cmp .ne (rfcByteAt idx) (.num a .int))) as) = .ok (.int 0)
      exact hne

theorem rfc_evalCond_boundary_none {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hn64 : n < 2 ^ 64) (hge : n ≤ e) (hle : e ≤ n) :
    evalCond (rfcEnvAt b o i n s d e) m (rfcBoundaryAt (.var "e" .u64)) =
      .ok false := by
  have he64 : e < 2 ^ 64 := by omega
  have hb := rfc_eval_inBounds (E := rfcEnvAt b o i n s d e)
    (m := m) (idx := .var "e" .u64) (k := e) (n := n) rfl
    (rfc_eval_var (rfcEnvAt_e b o i n s d e))
    (rfcEnvAt_n b o i n s d e) he64 hn64
  have hb0 : evalExpr (rfcEnvAt b o i n s d e) m
      (rfcInBounds (.var "e" .u64)) = .ok (.int 0) := by
    rw [hb]; simp [hge]
  unfold rfcBoundaryAt
  have hzero : evalExpr (rfcEnvAt b o i n s d e) m
      (List.foldl (fun acc d => acc.land
        (.cmp .ne (rfcByteAt (.var "e" .u64)) (.num d .int)))
        (rfcInBounds (.var "e" .u64))
        ([34, 44, 58, 91, 93, 123, 125, 32, 9, 10, 13] : List Nat)) = .ok (.int 0) :=
    rfc_eval_chain_zero _ hb0
  rw [rfc_evalCond_int hzero]
  rfl

theorem rfc_evalCond_boundary_some {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    {c : UInt8} (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hen : e < n)
    (hget : bs.get? e = some c) :
    evalCond (rfcEnvAt b o i n s d e) m (rfcBoundaryAt (.var "e" .u64)) =
      .ok (decide (isScalarByte c = true)) := by
  have he64 : e < 2 ^ 64 := by omega
  have hb := rfc_eval_inBounds (E := rfcEnvAt b o i n s d e)
    (m := m) (idx := .var "e" .u64) (k := e) (n := n) rfl
    (rfc_eval_var (rfcEnvAt_e b o i n s d e))
    (rfcEnvAt_n b o i n s d e) he64 hn64
  have hcell : m.cell? b (o + e) = some (.byte c) := by
    have hget' : bs[e]? = some c := by simpa only [List.get?] using hget
    obtain ⟨hlt, hgc⟩ := List.getElem?_eq_some_iff.mp hget'
    have h := hbytes e (by omega)
    simpa [hgc] using h
  have hbyte := rfc_eval_byteAt (E := rfcEnvAt b o i n s d e)
    (rfcEnvAt_data b o i n s d e) rfl
    (rfc_eval_var (rfcEnvAt_e b o i n s d e)) he64 hcell
  have hbd := rfc_evalBoundary (bs := bs) (s := s) (d := d) hb hbyte
  have hval : evalExpr (rfcEnvAt b o i n s d e) m
      (rfcBoundaryAt (.var "e" .u64)) =
      .ok (.int (if isScalarByte c = true then 1 else 0)) := by
    rw [hbd]
    simp [hen]
  rw [rfc_evalCond_int hval]

  by_cases hc : isScalarByte c = true <;> simp [hc]

theorem rfc_minus_steps {bs : List UInt8} {b o i n : Nat} {m : Mem} {k : SCont}
    (hlen : bs.length = n) (hi : i < n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) :
    rfc_Steps ⟨rfcEnvAt b o i n i 0 0, m, shippedProgram, .u64,
        rfcMinusIf, .seq rfcB3 k⟩
      ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i)) 0 0, m,
        shippedProgram, .u64, rfcB3, k⟩ := by
  have hi64 : i < 2 ^ 64 := by omega
  have hle : i ≤ n := by omega
  have hcond := rfc_evalCond_minus (bs := bs) (b := b) (o := o) (i := i)
    (n := n) (s := i) (d := 0) (e := 0) (m := m) hlen hn64 hbytes hle
  have h0 : bs.get? i = (bs.drop i).get? 0 := rfc_get?_eq_drop_zero (x := bs) (e := i)
  by_cases hm : bs.get? i = some 0x2D
  · have hT : evalCond (rfcEnvAt b o i n i 0 0) m rfcMinusCond = .ok true := by
      rw [hcond]
      simp [hi, hm]
    have hm' : (bs.drop i).get? 0 = some 0x2D := by rw [← h0]; exact hm
    have hs : rfc_cNumS (bs.drop i) = 1 := by
      unfold rfc_cNumS
      rw [if_pos hm']
    rw [hs]
    have hi1 : i + 1 < 2 ^ 64 := by omega
    refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteT hT)) ?_
    refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_assign
      (rfc_eval_arith_add1 (rfcEnvAt_s b o i n i 0 0) hi1)
      (rfc_cast_u64_u64 (Int.natCast_nonneg (i + 1))
        (by exact_mod_cast hi1)))) ?_
    rw [rfcEnvAt_update_s]
    exact .refl _
  · have hF : evalCond (rfcEnvAt b o i n i 0 0) m rfcMinusCond = .ok false := by
      rw [hcond]
      simp [hi, hm]
    have hm' : ¬ ((bs.drop i).get? 0 = some 0x2D) := by rw [← h0]; exact hm
    have hs : rfc_cNumS (bs.drop i) = 0 := by
      unfold rfc_cNumS
      rw [if_neg hm']
    rw [hs, Nat.add_zero]
    refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteF hF)) ?_
    refine rfc_Steps.trans (rfc_Steps_one rfc_Step_skip) ?_
    exact .refl _

theorem rfc_digit_continue {bs : List UInt8} {b o i n s d e : Nat} {m : Mem} {k0 : SCont}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hs : s ≤ n)
    (hdig : s < n ∧ isDigitNat (byteOf m b o s)) :
    rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
        rfcDigitIf, .seq rfcB4 k0⟩
      ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64, rfcB4, k0⟩ := by
  have hcond := rfc_evalCond_digit_s (bs := bs) (b := b) (o := o) (i := i)
    (n := n) (s := s) (d := d) (e := e) (m := m) hlen hn64 hbytes hs
  have hF : evalCond (rfcEnvAt b o i n s d e) m
      (rfcNotDigitAt (.var "s" .u64)) = .ok false := by
    rw [hcond]; simp [hdig]
  refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteF hF)) ?_
  refine rfc_Steps.trans (rfc_Steps_one rfc_Step_skip) ?_
  exact .refl _

theorem rfc_digit_refuse {bs : List UInt8} {b o i n s d e : Nat} {m : Mem} {k0 : SCont}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hs : s ≤ n)
    (hnot : ¬ (s < n ∧ isDigitNat (byteOf m b o s))) :
    rfc_Ends shippedProgram .u64 (rfcEnvAt b o i n s d e) m k0
      (.seq rfcB4 k0) rfcDigitIf (.int 0) m := by
  have hcond := rfc_evalCond_digit_s (bs := bs) (b := b) (o := o) (i := i)
    (n := n) (s := s) (d := d) (e := e) (m := m) hlen hn64 hbytes hs
  have hT : evalCond (rfcEnvAt b o i n s d e) m
      (rfcNotDigitAt (.var "s" .u64)) = .ok true := by
    rw [hcond]; simp [hnot]
  have hs1 : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
      rfcDigitIf, .seq rfcB4 k0⟩
      ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
        .ret (some (.num 0 .int)), .seq rfcB4 k0⟩ :=
    rfc_Steps_one (rfc_Step_iteT hT)
  exact rfc_Ends_steps hs1 (rfc_Ends_ret0_u64 (k0 := k0)
    (fun {env m p rt v o} h => SResumeRet.seq h))

theorem rfc_dzero_continue {b o i n s d e : Nat} {m : Mem} {k0 : SCont}
    (hd64 : d < 2 ^ 64) (hd : d ≠ 0) :
    rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
        rfcDZeroIf, .seq rfcB6 k0⟩
      ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64, rfcB6, k0⟩ := by
  have hcond := rfc_evalCond_dzero (b := b) (o := o) (i := i) (n := n)
    (s := s) (d := d) (e := e) (m := m) hd64
  have hF : evalCond (rfcEnvAt b o i n s d e) m
      (.cmp .eq (.var "d" .u64) (.num 0 .int)) = .ok false := by
    rw [hcond]; simp [hd]
  refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteF hF)) ?_
  refine rfc_Steps.trans (rfc_Steps_one rfc_Step_skip) ?_
  exact .refl _

theorem rfc_lead_refuse {bs : List UInt8} {b o i n s d e : Nat} {m : Mem} {k0 : SCont}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hsn : s < n)
    (hs1 : s + 1 < 2 ^ 64) (hd64 : d < 2 ^ 64)
    (hlead : bs.get? s = some 0x30 ∧ s + 1 < d) :
    rfc_Ends shippedProgram .u64 (rfcEnvAt b o i n s d e) m k0
      (.seq rfcB7 k0) rfcLeadIf (.int 0) m := by
  have hcond := rfc_evalCond_lead (bs := bs) (b := b) (o := o) (i := i)
    (n := n) (s := s) (d := d) (e := e) (m := m) hlen hn64 hbytes hsn hs1 hd64
  have hT : evalCond (rfcEnvAt b o i n s d e) m
      ((rfcByteIs (.var "s" .u64) 48).land
        (.cmp .gt (.var "d" .u64)
          (.arith .add (.var "s" .u64) (.num 1 .int) .u64))) = .ok true := by
    rw [hcond]; simp [hlead]
  have hs1' : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
      rfcLeadIf, .seq rfcB7 k0⟩
      ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
        .ret (some (.num 0 .int)), .seq rfcB7 k0⟩ :=
    rfc_Steps_one (rfc_Step_iteT hT)
  exact rfc_Ends_steps hs1' (rfc_Ends_ret0_u64 (k0 := k0)
    (fun {env m p rt v o} h => SResumeRet.seq h))

theorem rfc_lead_continue {bs : List UInt8} {b o i n s d e : Nat} {m : Mem} {k0 : SCont}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hsn : s < n)
    (hs1 : s + 1 < 2 ^ 64) (hd64 : d < 2 ^ 64)
    (hlead : ¬ (bs.get? s = some 0x30 ∧ s + 1 < d)) :
    rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
        rfcLeadIf, .seq rfcB7 k0⟩
      ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64, rfcB7, k0⟩ := by
  have hcond := rfc_evalCond_lead (bs := bs) (b := b) (o := o) (i := i)
    (n := n) (s := s) (d := d) (e := e) (m := m) hlen hn64 hbytes hsn hs1 hd64
  have hF : evalCond (rfcEnvAt b o i n s d e) m
      ((rfcByteIs (.var "s" .u64) 48).land
        (.cmp .gt (.var "d" .u64)
          (.arith .add (.var "s" .u64) (.num 1 .int) .u64))) = .ok false := by
    rw [hcond]; simp [hlead]
  refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteF hF)) ?_
  refine rfc_Steps.trans (rfc_Steps_one rfc_Step_skip) ?_
  exact .refl _

theorem rfc_assignED_steps {b o i n s d e : Nat} {m : Mem} {k0 : SCont}
    (hd64 : d < 2 ^ 64) :
    rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
        rfcAssignED, .seq rfcB8 k0⟩
      ⟨rfcEnvAt b o i n s d d, m, shippedProgram, .u64, rfcB8, k0⟩ := by
  refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_assign
    (rfc_eval_var (rfcEnvAt_d b o i n s d e))
    (rfc_cast_u64_u64 (Int.natCast_nonneg d) (by exact_mod_cast hd64)))) ?_
  rw [rfcEnvAt_update_e]
  exact .refl _

theorem rfc_Ends_retE_u64 {env : Env} {m : Mem} {k : SCont} {e : Nat}
    (henv : env "e" = some (.int (e : Int))) (he64 : e < 2 ^ 64) :
    rfc_Ends shippedProgram .u64 env m k k (.ret (some (.var "e" .u64))) (.int (e : Int)) m :=
  ⟨0, .var "e" .u64, env, k, SRunN.zero _, fun h => h,
    rfc_eval_var henv,
    rfc_cast_u64_u64 (Int.natCast_nonneg e) (by exact_mod_cast he64)⟩

theorem rfc_guard_ends {bs : List UInt8} {b o i n s d e : Nat} {m : Mem} {k0 : SCont}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) :
    rfc_Ends shippedProgram .u64 (rfcEnvAt b o i n s d e) m k0
      (.seq rfcB11 k0) rfcGuard
      (.int (rfc_absOpt e (rfc_cNumGuard (bs.drop e) 0) : Int)) m := by
  cases hget : bs.get? e with
  | none =>
      have hdrop : (bs.drop e).get? 0 = none := by
        rw [← rfc_get?_eq_drop_zero (x := bs) (e := e)]; exact hget
      have hge : n ≤ e := by
        have h := hget
        simp only [List.get?] at h
        have := List.getElem?_eq_none_iff.mp h
        omega
      have hcond := rfc_evalCond_boundary_none (bs := bs) (b := b) (o := o)
        (i := i) (n := n) (s := s) (d := d) (e := e) (m := m) hn64 hge he
      have hF : evalCond (rfcEnvAt b o i n s d e) m
          (rfcBoundaryAt (.var "e" .u64)) = .ok false := hcond
      have hsteps : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
          rfcGuard, .seq rfcB11 k0⟩
          ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64, rfcB11, k0⟩ := by
        refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteF hF)) ?_
        refine rfc_Steps.trans (rfc_Steps_one rfc_Step_skip) ?_
        exact .refl _
      have he64 : e < 2 ^ 64 := by omega
      have hval : rfc_absOpt e (rfc_cNumGuard (bs.drop e) 0) = e := by
        simp [rfc_absOpt, rfc_cNumGuard, hdrop]
      have := rfc_Ends_steps hsteps (rfc_Ends_retE_u64
        (rfcEnvAt_e b o i n s d e) he64)
      simpa [hval] using this
  | some c =>
      have hdrop : (bs.drop e).get? 0 = some c := by
        rw [← rfc_get?_eq_drop_zero (x := bs) (e := e)]; exact hget
      have hen : e < n := by
        have h := hget
        simp only [List.get?] at h
        have hlt := (List.getElem?_eq_some_iff.mp h).1
        omega
      have he64 : e < 2 ^ 64 := by omega
      have hcond := rfc_evalCond_boundary_some (bs := bs) (b := b) (o := o)
        (i := i) (n := n) (s := s) (d := d) (e := e) (m := m) (c := c)
        hlen hn64 hbytes hen hget
      by_cases hc : isScalarByte c = true
      · have hT : evalCond (rfcEnvAt b o i n s d e) m
            (rfcBoundaryAt (.var "e" .u64)) = .ok true := by
          rw [hcond]; simp [hc]
        have hsteps : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
            rfcGuard, .seq rfcB11 k0⟩
            ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
              .ret (some (.num 0 .int)), .seq rfcB11 k0⟩ :=
          rfc_Steps_one (rfc_Step_iteT hT)
        have hval : rfc_absOpt e (rfc_cNumGuard (bs.drop e) 0) = 0 := by
          simp [rfc_absOpt, rfc_cNumGuard, hdrop, hc]
        have := rfc_Ends_steps hsteps (rfc_Ends_ret0_u64 (k0 := k0)
          (fun {env m p rt v o} h => SResumeRet.seq h))
        simpa [hval] using this
      · have hc' : isScalarByte c = false := by
          cases h : isScalarByte c <;> simp_all
        have hF : evalCond (rfcEnvAt b o i n s d e) m
            (rfcBoundaryAt (.var "e" .u64)) = .ok false := by
          rw [hcond]; simp [hc']
        have hsteps : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
            rfcGuard, .seq rfcB11 k0⟩
            ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64, rfcB11, k0⟩ := by
          refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteF hF)) ?_
          refine rfc_Steps.trans (rfc_Steps_one rfc_Step_skip) ?_
          exact .refl _
        have hval : rfc_absOpt e (rfc_cNumGuard (bs.drop e) 0) = e := by
          simp [rfc_absOpt, rfc_cNumGuard, hdrop, hc']
        have := rfc_Ends_steps hsteps (rfc_Ends_retE_u64
          (rfcEnvAt_e b o i n s d e) he64)
        simpa [hval] using this

theorem rfc_B10_ends {bs : List UInt8} {b o i n s d e' : Nat} {m : Mem} {k0 : SCont}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e' ≤ n) :
    rfc_Ends shippedProgram .u64 (rfcEnvAt b o i n s d e') m k0 k0
      rfcB10 (.int (rfc_absOpt e' (rfc_cNumGuard (bs.drop e') 0) : Int)) m :=
  rfc_Ends_steps (rfc_Steps_one rfc_Step_seq)
    (rfc_guard_ends (bs := bs) (b := b) (o := o) (i := i) (n := n)
      (s := s) (d := d) (e := e') (m := m) (k0 := k0) hlen hn64 hbytes he)

theorem rfc_scan_run {E : Env} {m : Mem} {k0 : SCont} {rest : SStmt}
    {b o n s' : Nat} {idx : SExpr}
    (hdata : E "data" = some (.ptr b o)) (hn : E "n" = some (.int (n : Int)))
    (hidx : evalExpr E m idx = .ok (.int (s' : Int))) (hidxty : idx.ty = .u64)
    (hn64 : n < 2 ^ 64) (hs' : s' < 2 ^ 64)
    (hpre : numberPre [.ptr b o, .int (n : Int), .int (s' : Int)] m) :
    ∃ n', SRunN ⟨E, m, shippedProgram, .u64,
        .call "scan_number" [.var "data" (.ptr .u8), .var "n" .u64, idx]
          (some ("d", .u64)), .seq rest k0⟩ n'
      (.step ⟨Env.update E "d" (.int (numberResult (byteOf m b o) n s' : Int)),
        m, shippedProgram, .u64, rest, k0⟩) := by
  obtain ⟨f, v, m', hfn, hpost, hbody⟩ :=
    scan_number_run_universal [.ptr b o, .int (n : Int), .int (s' : Int)] m
      (.frame E (some ("d", .u64)) .u64 (.seq rest k0)) hpre
  obtain ⟨b', o', n', i', hargs, hm', hv, hmax⟩ := hpost
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨h1, h2, h3⟩ := hargs
  injection h1 with hb ho
  injection h2 with hnn
  injection h3 with hi
  have hnn' : n = n' := Int.ofNat.inj hnn
  have hi' : s' = i' := Int.ofNat.inj hi
  subst hb; subst ho; subst hnn'; subst hi'
  have hr : numberResult (byteOf m b o) n s' < 2 ^ 64 := by
    show scanStop (byteOf m b o) n s' < 2 ^ 64
    have hle : scanStop (byteOf m b o) n s' ≤ n := hmax.2.1
    omega
  have hbody' : BodyRun shippedProgram f [.ptr b o, .int (n : Int), .int (s' : Int)] m
      (.frame E (some ("d", .u64)) .u64 (.seq rest k0))
      (.int (numberResult (byteOf m b o) n s' : Int)) m := by
    rw [hm', hv] at hbody
    exact hbody
  have hparams := rfc_scan_params hfn
  have hargs' : evalArgs E m [.var "data" (.ptr .u8), .var "n" .u64, idx]
      (f.params.map (·.2)) = .ok [.ptr b o, .int (n : Int), .int (s' : Int)] := by
    rw [hparams]; exact rfc_evalArgs_scan hdata hn hidx hidxty hn64 hs'
  obtain ⟨n', hrun⟩ := rfc_scan_site (f := f) hfn hargs' hbody' hr
  exact ⟨n', hrun⟩

theorem rfc_digit_continue_g {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    {k0 : SCont} {next : SStmt}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hs : s ≤ n)
    (hdig : s < n ∧ isDigitNat (byteOf m b o s)) :
    rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
        rfcDigitIf, .seq next k0⟩
      ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64, next, k0⟩ := by
  have hcond := rfc_evalCond_digit_s (bs := bs) (b := b) (o := o) (i := i)
    (n := n) (s := s) (d := d) (e := e) (m := m) hlen hn64 hbytes hs
  have hF : evalCond (rfcEnvAt b o i n s d e) m
      (rfcNotDigitAt (.var "s" .u64)) = .ok false := by
    rw [hcond]; simp [hdig]
  refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteF hF)) ?_
  refine rfc_Steps.trans (rfc_Steps_one rfc_Step_skip) ?_
  exact .refl _

theorem rfc_digit_refuse_g {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    {k0 : SCont} {next : SStmt}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hs : s ≤ n)
    (hnot : ¬ (s < n ∧ isDigitNat (byteOf m b o s))) :
    rfc_Ends shippedProgram .u64 (rfcEnvAt b o i n s d e) m k0
      (.seq next k0) rfcDigitIf (.int 0) m := by
  have hcond := rfc_evalCond_digit_s (bs := bs) (b := b) (o := o) (i := i)
    (n := n) (s := s) (d := d) (e := e) (m := m) hlen hn64 hbytes hs
  have hT : evalCond (rfcEnvAt b o i n s d e) m
      (rfcNotDigitAt (.var "s" .u64)) = .ok true := by
    rw [hcond]; simp [hnot]
  exact rfc_Ends_steps (rfc_Steps_one (rfc_Step_iteT hT))
    (rfc_Ends_ret0_u64 (k0 := k0) (fun {env m p rt v o} h => SResumeRet.seq h))

theorem rfc_dzero_continue_g {b o i n s d e : Nat} {m : Mem} {k0 : SCont}
    {next : SStmt} (hd64 : d < 2 ^ 64) (hd : d ≠ 0) :
    rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
        rfcDZeroIf, .seq next k0⟩
      ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64, next, k0⟩ := by
  have hcond := rfc_evalCond_dzero (b := b) (o := o) (i := i) (n := n)
    (s := s) (d := d) (e := e) (m := m) hd64
  have hF : evalCond (rfcEnvAt b o i n s d e) m
      (.cmp .eq (.var "d" .u64) (.num 0 .int)) = .ok false := by
    rw [hcond]; simp [hd]
  refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteF hF)) ?_
  refine rfc_Steps.trans (rfc_Steps_one rfc_Step_skip) ?_
  exact .refl _

theorem rfc_assignED_g {b o i n s d e : Nat} {m : Mem} {k0 : SCont}
    {next : SStmt} (hd64 : d < 2 ^ 64) :
    rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
        rfcAssignED, .seq next k0⟩
      ⟨rfcEnvAt b o i n s d d, m, shippedProgram, .u64, next, k0⟩ := by
  refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_assign
    (rfc_eval_var (rfcEnvAt_d b o i n s d e))
    (rfc_cast_u64_u64 (Int.natCast_nonneg d) (by exact_mod_cast hd64)))) ?_
  rw [rfcEnvAt_update_e]
  exact .refl _

theorem rfc_evalCond_notDigitAt_gen {bs : List UInt8} {b o i n s d e : Nat}
    {m : Mem} {idx : SExpr} {k : Nat}
    (hdata : rfcEnvAt b o i n s d e "data" = some (.ptr b o))
    (hidxty : idx.ty = .u64)
    (hidx : evalExpr (rfcEnvAt b o i n s d e) m idx = .ok (.int (k : Int)))
    (hn : rfcEnvAt b o i n s d e "n" = some (.int (n : Int)))
    (hk64 : k < 2 ^ 64) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hkn : k < n)
    (hsz : k < bs.length) :
    evalCond (rfcEnvAt b o i n s d e) m (rfcNotDigitAt idx) =
      .ok (decide (¬ (k < n ∧ isDigitNat (byteOf m b o k)))) := by
  have hcell : m.cell? b (o + k) = some (.byte (bs.get ⟨k, hsz⟩)) := hbytes k hsz
  have hbyte := rfc_eval_byteAt (E := rfcEnvAt b o i n s d e)
    hdata hidxty hidx hk64 hcell
  have h1 := rfc_eval_le_const hbyte (d := 48) (by decide)
  have h2 := rfc_eval_le_const57 hbyte (d := 57) (by decide)
  have hb := rfc_eval_inBounds (E := rfcEnvAt b o i n s d e)
    (m := m) (idx := idx) (k := k) (n := n) hidxty hidx hn hk64 hn64
  have hbo : byteOf m b o k = (bs.get ⟨k, hsz⟩).toNat := by simp [byteOf, hcell]
  have h12 := rfc_eval_land hb h1
  have h12' : evalExpr (rfcEnvAt b o i n s d e) m
      ((rfcInBounds idx).land (.cmp .le (.num 48 .int) (rfcByteAt idx))) =
      .ok (.int (if k < n ∧ 48 ≤ (bs.get ⟨k, hsz⟩).toNat then 1 else 0)) := by
    rw [h12, rfc_ite_int_and]
  have h123 := rfc_eval_land (a := ((rfcInBounds idx).land
      (.cmp .le (.num 48 .int) (rfcByteAt idx))))
      (b := (.cmp .le (rfcByteAt idx) (.num 57 .int)))
      (x := if k < n ∧ 48 ≤ (bs.get ⟨k, hsz⟩).toNat then 1 else 0)
      (y := if (bs.get ⟨k, hsz⟩).toNat ≤ 57 then 1 else 0) h12' h2
  have hpos3 : evalExpr (rfcEnvAt b o i n s d e) m (rfcDigitAt idx) =
      .ok (.int (if (k < n ∧ 48 ≤ (bs.get ⟨k, hsz⟩).toNat) ∧
        (bs.get ⟨k, hsz⟩).toNat ≤ 57 then 1 else 0)) := by
    rw [show rfcDigitAt idx =
      ((rfcInBounds idx).land (.cmp .le (.num 48 .int) (rfcByteAt idx))).land
        (.cmp .le (rfcByteAt idx) (.num 57 .int)) from rfl]
    rw [h123, rfc_ite_int_and]
  have hpos : evalExpr (rfcEnvAt b o i n s d e) m (rfcDigitAt idx) =
      .ok (.int (if k < n ∧ isDigitNat (byteOf m b o k) then 1 else 0)) := by
    have hiff : ((k < n ∧ 48 ≤ (bs.get ⟨k, hsz⟩).toNat) ∧
        (bs.get ⟨k, hsz⟩).toNat ≤ 57) ↔ (k < n ∧ isDigitNat (byteOf m b o k)) := by
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, by rw [hbo]; exact ⟨h2, h3⟩⟩
      · rintro ⟨h1, h2⟩
        rw [hbo] at h2
        exact ⟨⟨h1, h2.1⟩, h2.2⟩
    rw [hpos3]
    by_cases hL : (k < n ∧ 48 ≤ (bs.get ⟨k, hsz⟩).toNat) ∧
        (bs.get ⟨k, hsz⟩).toNat ≤ 57
    · have hR : k < n ∧ isDigitNat (byteOf m b o k) := hiff.mp hL
      rw [if_pos hL, if_pos hR]
    · have hR : ¬ (k < n ∧ isDigitNat (byteOf m b o k)) := fun h => hL (hiff.mpr h)
      rw [if_neg hL, if_neg hR]
  unfold rfcNotDigitAt
  rw [rfc_evalCond_not (P := k < n ∧ isDigitNat (byteOf m b o k)) hpos]

theorem rfc_evalCond_notDigitAt_gen_ge {bs : List UInt8} {b o i n s d e : Nat}
    {m : Mem} {idx : SExpr} {k : Nat}
    (hdata : rfcEnvAt b o i n s d e "data" = some (.ptr b o))
    (hidxty : idx.ty = .u64)
    (hidx : evalExpr (rfcEnvAt b o i n s d e) m idx = .ok (.int (k : Int)))
    (hn : rfcEnvAt b o i n s d e "n" = some (.int (n : Int)))
    (hk64 : k < 2 ^ 64) (hn64 : n < 2 ^ 64) (hge : ¬ k < n) :
    evalCond (rfcEnvAt b o i n s d e) m (rfcNotDigitAt idx) = .ok true := by
  have hb := rfc_eval_inBounds (E := rfcEnvAt b o i n s d e)
    (m := m) (idx := idx) (k := k) (n := n) hidxty hidx hn hk64 hn64
  have hb0 : evalExpr (rfcEnvAt b o i n s d e) m (rfcInBounds idx) = .ok (.int 0) := by
    rw [hb]; simp [hge]
  have h1 : evalExpr (rfcEnvAt b o i n s d e) m
      ((rfcInBounds idx).land (.cmp .le (.num 48 .int) (rfcByteAt idx))) = .ok (.int 0) := by
    have ht : Val.truthy (.int (if k < n then 1 else 0)) = .ok false := by
      simp [Val.truthy, hge]
    rw [Fragment.frag_evalExpr_land_false hb ht]
  have hpos : evalExpr (rfcEnvAt b o i n s d e) m (rfcDigitAt idx) = .ok (.int 0) := by
    rw [show rfcDigitAt idx =
      ((rfcInBounds idx).land (.cmp .le (.num 48 .int) (rfcByteAt idx))).land
        (.cmp .le (rfcByteAt idx) (.num 57 .int)) from rfl]
    have ht : Val.truthy (.int (0 : Int)) = .ok false := rfl
    rw [Fragment.frag_evalExpr_land_false h1 ht]
  have hpos' : evalExpr (rfcEnvAt b o i n s d e) m (rfcDigitAt idx) =
      .ok (.int (if k < n ∧ isDigitNat (byteOf m b o k) then 1 else 0)) := by
    rw [hpos]; simp [hge]
  unfold rfcNotDigitAt
  rw [rfc_evalCond_not (P := k < n ∧ isDigitNat (byteOf m b o k)) hpos']
  simp [hge]

theorem rfc_Ends_run {p : Program} {rt : STy} {env : Env} {m : Mem}
    {k k0 : SCont} {stmt : SStmt} {n : Nat} {env2 : Env} {m2 : Mem} {k2 : SCont}
    {stmt2 : SStmt} {v : Val} {m' : Mem}
    (h : SRunN ⟨env, m, p, rt, stmt, k⟩ n (.step ⟨env2, m2, p, rt, stmt2, k2⟩))
    (hE : rfc_Ends p rt env2 m2 k0 k2 stmt2 v m') :
    rfc_Ends p rt env m k0 k stmt v m' := by
  obtain ⟨n', e, env', kw, hrun, hpass, he, hcast⟩ := hE
  exact ⟨n + n', e, env', kw, sRunN_append h hrun, hpass, he, hcast⟩

def rfcExpRest : SStmt :=
  .seq (rfcScanAt (.var "e" .u64))
    (.seq (.ite (.cmp .eq (.var "d" .u64) (.num 0 .int)) rfcRetZero .skip)
      rfcAssignED)

def rfcExpAfterScan : SStmt :=
  .seq (.ite (.cmp .eq (.var "d" .u64) (.num 0 .int)) rfcRetZero .skip)
    rfcAssignED

theorem rfcExpDigitRest_shape :
    rfcExpDigitRest =
      .seq (.ite (rfcNotDigitAt (.var "e" .u64)) rfcRetZero .skip) rfcExpRest := rfl

theorem rfcExpRest_shape :
    rfcExpRest = .seq (rfcScanAt (.var "e" .u64)) rfcExpAfterScan := rfl

theorem rfcExpAfterScan_shape :
    rfcExpAfterScan =
      .seq (.ite (.cmp .eq (.var "d" .u64) (.num 0 .int)) rfcRetZero .skip)
        rfcAssignED := rfl

theorem rfc_numberPre_of {bs : List UInt8} {b o n k : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hkn : k < n)
    (hdig : isDigitNat (byteOf m b o k)) :
    numberPre [.ptr b o, .int (n : Int), .int (k : Int)] m := by
  refine ⟨b, o, n, k, rfl, hkn, hn64, ?_, hdig⟩
  intro j hj
  exact ⟨_, hbytes j (by omega)⟩

theorem rfc_byteOf_of {bs : List UInt8} {b o k : Nat} {m : Mem} {c : UInt8}
    (hbytes : (Assertion.bytes b o bs).holds m) (hk : k < bs.length)
    (hget : bs.get? k = some c) :
    byteOf m b o k = c.toNat := by
  have hcell := hbytes k hk
  have hgc : bs.get ⟨k, hk⟩ = c := by
    have h := hget
    simp only [List.get?] at h
    exact (List.getElem?_eq_some_iff.mp h).2
  rw [byteOf, hcell, hgc]

theorem rfc_exp_digit_ends {bs : List UInt8} {b o i n s d e0 q : Nat} {m : Mem} {k0 : SCont}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hgo : (bs.drop e0).get? 0 = some 0x65 ∨ (bs.drop e0).get? 0 = some 0x45)
    (hq : rfc_cNumExpQ (bs.drop e0) = q) (heq : e0 + q ≤ n) :
    rfc_Ends shippedProgram .u64 (rfcEnvAt b o i n s d (e0 + q)) m k0
      (.seq rfcB10 k0) rfcExpDigitRest
      (.int (rfc_absOpt e0 (rfc_cNumExp (bs.drop e0)) : Int)) m := by
  by_cases hd : rfc_cNumDigit (bs.drop e0) q = true
  · have hdbs : rfc_cNumDigit bs (e0 + q) = true := by
      rw [← rfc_cNumDigit_drop]; exact hd
    obtain ⟨c, hgetq, hdigq⟩ := (rfc_cNumDigit_eq_true_iff (bs.drop e0) q).mp hd
    have hgetq' : bs.get? (e0 + q) = some c := by
      have h := hgetq
      simp only [List.get?] at h ⊢
      rwa [List.getElem?_drop] at h
    have hqlen : q < (bs.drop e0).length := by
      have h := hgetq
      simp only [List.get?] at h
      exact (List.getElem?_eq_some_iff.mp h).1
    have hklt : e0 + q < n := by
      rw [List.length_drop, hlen] at hqlen
      omega
    have hbo : byteOf m b o (e0 + q) = c.toNat :=
      rfc_byteOf_of hbytes (by omega) hgetq'
    have hdig : isDigitNat (byteOf m b o (e0 + q)) := by
      rw [hbo]; exact (rfc_isDigitByte_true_iff c).mp hdigq
    have hpre := rfc_numberPre_of (bs := bs) (b := b) (o := o) (n := n)
      (k := e0 + q) (m := m) hlen hn64 hbytes hklt hdig
    have hdata := rfcEnvAt_data b o i n s d (e0 + q)
    have hn := rfcEnvAt_n b o i n s d (e0 + q)
    have hidx : evalExpr (rfcEnvAt b o i n s d (e0 + q)) m (.var "e" .u64)
        = .ok (.int ((e0 + q : Nat) : Int)) :=
      rfc_eval_var (m := m) (ty := .u64) (rfcEnvAt_e b o i n s d (e0 + q))
    have hidxty : (SExpr.var "e" .u64).ty = .u64 := rfl
    have hk64 : e0 + q < 2 ^ 64 := by omega
    obtain ⟨n1, hrun1⟩ := rfc_scan_run (E := rfcEnvAt b o i n s d (e0 + q))
      (m := m) (k0 := .seq rfcB10 k0) (rest := rfcExpAfterScan)
      (b := b) (o := o) (n := n) (s' := e0 + q) (idx := .var "e" .u64)
      hdata hn hidx hidxty hn64 hk64 hpre
    have hres := rfc_scanStop_digitRun (bs := bs) (b := b) (o := o) (m := m)
      hbytes (e0 + q) (by omega)
    have hresn : (numberResult (byteOf m b o) n (e0 + q)) = (e0 + q) + (digitRun (bs.drop (e0 + q))).1.length := by
      show scanStop (byteOf m b o) n (e0 + q) = _
      rw [← hlen]
      exact hres
    have hd'le : numberResult (byteOf m b o) n (e0 + q) ≤ n := by
      rw [hresn]
      have := rfc_digitRun_len_le (bs.drop (e0 + q))
      rw [List.length_drop, hlen] at this
      omega
    have hD : (numberResult (byteOf m b o) n (e0 + q)) = e0 + rfc_cNumRunEnd (bs.drop e0) q := by
      rw [hresn]
      unfold rfc_cNumRunEnd
      rw [show (digitRun ((bs.drop e0).drop q)).1.length
          = (digitRun (bs.drop (e0 + q))).1.length from by rw [List.drop_drop]]
      omega
    have hne : rfc_cNumRunEnd (bs.drop e0) q ≠ 0 :=
      rfc_cNumRunEnd_ne_zero hd
    have hdropd : bs.drop (numberResult (byteOf m b o) n (e0 + q)) = (bs.drop e0).drop (rfc_cNumRunEnd (bs.drop e0) q) := by
      rw [hD, List.drop_drop]
    have hval : rfc_absOpt (numberResult (byteOf m b o) n (e0 + q)) (rfc_cNumGuard (bs.drop (numberResult (byteOf m b o) n (e0 + q))) 0)
        = rfc_absOpt e0 (rfc_cNumExp (bs.drop e0)) := by
      have hgo' := rfc_absOpt_cNumExp_go (u := bs.drop e0) (e := e0) hgo (by rw [hq]; exact hd) (by rw [hq]; exact hne)
      rw [hq] at hgo'
      rw [hdropd, hD]
      exact hgo'
    have hstepsA : rfc_Steps ⟨rfcEnvAt b o i n s d (e0 + q), m, shippedProgram, .u64,
        rfcExpDigitRest, .seq rfcB10 k0⟩
        ⟨rfcEnvAt b o i n s d (e0 + q), m, shippedProgram, .u64,
          .ite (rfcNotDigitAt (.var "e" .u64)) rfcRetZero .skip,
          .seq rfcExpRest (.seq rfcB10 k0)⟩ := by
      rw [rfcExpDigitRest_shape]
      exact rfc_Steps_one rfc_Step_seq
    have hstepsB : rfc_Steps ⟨rfcEnvAt b o i n s d (e0 + q), m, shippedProgram, .u64,
        .ite (rfcNotDigitAt (.var "e" .u64)) rfcRetZero .skip,
          .seq rfcExpRest (.seq rfcB10 k0)⟩
        ⟨rfcEnvAt b o i n s d (e0 + q), m, shippedProgram, .u64,
          rfcExpRest, .seq rfcB10 k0⟩ := by
      have hcond := rfc_evalCond_digit_e (bs := bs) (b := b) (o := o) (i := i)
        (n := n) (s := s) (d := d) (e := e0 + q) (m := m) hlen hn64 hbytes heq
      have hF : evalCond (rfcEnvAt b o i n s d (e0 + q)) m
          (rfcNotDigitAt (.var "e" .u64)) = .ok false := by
        rw [hcond]; simp [hklt, hdig]
      refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteF hF)) ?_
      refine rfc_Steps.trans (rfc_Steps_one rfc_Step_skip) ?_
      exact .refl _
    have hstepsC : rfc_Steps ⟨rfcEnvAt b o i n s d (e0 + q), m, shippedProgram, .u64,
        rfcExpRest, .seq rfcB10 k0⟩
        ⟨rfcEnvAt b o i n s d (e0 + q), m, shippedProgram, .u64,
          rfcScanAt (.var "e" .u64),
          .seq rfcExpAfterScan (.seq rfcB10 k0)⟩ := by
      rw [rfcExpRest_shape]
      exact rfc_Steps_one rfc_Step_seq
    have hstepsE : rfc_Steps ⟨Env.update (rfcEnvAt b o i n s d (e0 + q)) "d"
          (.int ((numberResult (byteOf m b o) n (e0 + q)) : Int)), m, shippedProgram, .u64, rfcExpAfterScan, .seq rfcB10 k0⟩
        ⟨rfcEnvAt b o i n s (numberResult (byteOf m b o) n (e0 + q)) (numberResult (byteOf m b o) n (e0 + q)), m,
          shippedProgram, .u64, rfcB10, k0⟩ := by
      have hE0 : rfc_Steps ⟨Env.update (rfcEnvAt b o i n s d (e0 + q)) "d"
          (.int ((numberResult (byteOf m b o) n (e0 + q)) : Int)), m, shippedProgram, .u64,
          rfcExpAfterScan, .seq rfcB10 k0⟩
          ⟨rfcEnvAt b o i n s (numberResult (byteOf m b o) n (e0 + q)) (e0 + q), m,
            shippedProgram, .u64, rfcExpAfterScan, .seq rfcB10 k0⟩ := by
        rw [rfcEnvAt_update_d (b := b) (o := o) (i := i) (n := n)
          (s := s) (d := d) (e := e0 + q) (d' := numberResult (byteOf m b o) n (e0 + q))]
        exact .refl _
      refine rfc_Steps.trans hE0 ?_
      refine rfc_Steps.trans (rfc_Steps_one rfc_Step_seq) ?_
      refine rfc_Steps.trans (rfc_dzero_continue_g (b := b) (o := o) (i := i)
        (n := n) (s := s) (d := (numberResult (byteOf m b o) n (e0 + q))) (e := e0 + q) (m := m)
        (k0 := .seq rfcB10 k0) (next := rfcAssignED)
        (by omega) ?_) ?_
      · intro hz
        apply hne
        omega
      · exact rfc_assignED_g (b := b) (o := o) (i := i) (n := n) (s := s)
          (d := (numberResult (byteOf m b o) n (e0 + q))) (e := e0 + q) (m := m)
          (k0 := k0) (next := rfcB10) (by have := hd'le; omega)
    have hpreSteps : rfc_Steps ⟨rfcEnvAt b o i n s d (e0 + q), m, shippedProgram, .u64,
        rfcExpDigitRest, .seq rfcB10 k0⟩
        ⟨rfcEnvAt b o i n s d (e0 + q), m, shippedProgram, .u64,
          rfcScanAt (.var "e" .u64), .seq rfcExpAfterScan (.seq rfcB10 k0)⟩ :=
      rfc_Steps.trans hstepsA (rfc_Steps.trans hstepsB hstepsC)
    have hB10 := rfc_B10_ends (bs := bs) (b := b) (o := o) (i := i) (n := n)
      (s := s) (d := (numberResult (byteOf m b o) n (e0 + q)))
      (e' := (numberResult (byteOf m b o) n (e0 + q))) (m := m) (k0 := k0)
      hlen hn64 hbytes (by have := hd'le; omega)
    have hEscan : rfc_Ends shippedProgram .u64
        (rfcEnvAt b o i n s d (e0 + q)) m k0 (.seq rfcExpAfterScan (.seq rfcB10 k0))
        (rfcScanAt (.var "e" .u64))
        (.int (rfc_absOpt (numberResult (byteOf m b o) n (e0 + q))
          (rfc_cNumGuard (bs.drop (numberResult (byteOf m b o) n (e0 + q))) 0) : Int)) m :=
      rfc_Ends_run hrun1 (rfc_Ends_steps hstepsE hB10)
    have hE := rfc_Ends_steps hpreSteps hEscan
    simpa [hval] using hE
  · have hdfalse : rfc_cNumDigit (bs.drop e0) q = false := Bool.eq_false_iff.mpr hd
    have hnot : ¬ (e0 + q < n ∧ isDigitNat (byteOf m b o (e0 + q))) := by
      rintro ⟨hklt, hdig⟩
      have hcell := hbytes (e0 + q) (by omega)
      have hgc : bs.get? (e0 + q) = some (bs.get ⟨e0 + q, by omega⟩) :=
        List.getElem?_eq_getElem (by omega)
      have hbo : byteOf m b o (e0 + q) = (bs.get ⟨e0 + q, by omega⟩).toNat := by
        rw [byteOf, hcell]
      have hdigb : isDigitByte (bs.get ⟨e0 + q, by omega⟩) = true := by
        rw [rfc_isDigitByte_true_iff]
        rwa [hbo] at hdig
      have hcd : rfc_cNumDigit bs (e0 + q) = true := by
        simp only [rfc_cNumDigit, hgc, hdigb]
      have := rfc_cNumDigit_drop bs e0 q
      rw [← this] at hcd
      rw [hdfalse] at hcd
      exact Bool.noConfusion hcd
    have hT : evalCond (rfcEnvAt b o i n s d (e0 + q)) m
        (rfcNotDigitAt (.var "e" .u64)) = .ok true := by
      have hcond := rfc_evalCond_digit_e (bs := bs) (b := b) (o := o) (i := i)
        (n := n) (s := s) (d := d) (e := e0 + q) (m := m) hlen hn64 hbytes heq
      rw [hcond]; simp [hnot]
    have hsteps1 : rfc_Steps ⟨rfcEnvAt b o i n s d (e0 + q), m, shippedProgram, .u64,
        rfcExpDigitRest, .seq rfcB10 k0⟩
        ⟨rfcEnvAt b o i n s d (e0 + q), m, shippedProgram, .u64,
          .ite (rfcNotDigitAt (.var "e" .u64)) rfcRetZero .skip,
          .seq rfcExpRest (.seq rfcB10 k0)⟩ := by
      rw [rfcExpDigitRest_shape]
      exact rfc_Steps_one rfc_Step_seq
    have hsteps2 : rfc_Steps ⟨rfcEnvAt b o i n s d (e0 + q), m, shippedProgram, .u64,
        .ite (rfcNotDigitAt (.var "e" .u64)) rfcRetZero .skip,
          .seq rfcExpRest (.seq rfcB10 k0)⟩
        ⟨rfcEnvAt b o i n s d (e0 + q), m, shippedProgram, .u64,
          rfcRetZero, .seq rfcExpRest (.seq rfcB10 k0)⟩ :=
      rfc_Steps_one (rfc_Step_iteT hT)
    have hpass : RetPass (.seq rfcExpRest (.seq rfcB10 k0)) k0 :=
      fun {env m p rt v o} h => SResumeRet.seq (SResumeRet.seq h)
    have hret : rfc_Ends shippedProgram .u64 (rfcEnvAt b o i n s d (e0 + q)) m k0
        (.seq rfcExpRest (.seq rfcB10 k0))
        (.ret (some (.num 0 .int))) (.int 0) m :=
      rfc_Ends_ret0_u64 (k0 := k0) hpass
    have hE := rfc_Ends_steps hsteps1 (rfc_Ends_steps hsteps2 hret)
    have hz : rfc_absOpt e0 (rfc_cNumExp (bs.drop e0)) = 0 :=
      rfc_absOpt_cNumExp_nodigit (u := bs.drop e0) (e := e0) hgo
        (by rw [hq]; exact hdfalse)
    simpa [hz] using hE

theorem rfc_exp_ends {bs : List UInt8} {b o i n s d e : Nat} {m : Mem} {k0 : SCont}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) :
    rfc_Ends shippedProgram .u64 (rfcEnvAt b o i n s d e) m k0
      (.seq rfcB10 k0) rfcExpBranch
      (.int (rfc_absOpt e (rfc_cNumExp (bs.drop e)) : Int)) m := by
  have he64 : e < 2 ^ 64 := by omega
  have hcond := rfc_evalCond_exp (bs := bs) (b := b) (o := o) (i := i)
    (n := n) (s := s) (d := d) (e := e) (m := m) hlen hn64 hbytes he
  by_cases hgo : e < n ∧ (bs.get? e = some 0x65 ∨ bs.get? e = some 0x45)
  · have hhead : evalCond (rfcEnvAt b o i n s d e) m rfcExpCond = .ok true := by
      rw [hcond]; simp [hgo]
    have hgo_u : (bs.drop e).get? 0 = some 0x65 ∨ (bs.drop e).get? 0 = some 0x45 := by
      have h0 : (bs.drop e).get? 0 = bs.get? e :=
        (rfc_get?_eq_drop_zero (x := bs) (e := e)).symm
      rcases hgo.2 with h | h
      · left; rw [h0]; exact h
      · right; rw [h0]; exact h
    by_cases hs : e + 1 < n ∧ (bs.get? (e + 1) = some 0x2B ∨ bs.get? (e + 1) = some 0x2D)
    · have hq : rfc_cNumExpQ (bs.drop e) = 2 := by
        unfold rfc_cNumExpQ
        rw [show (bs.drop e).get? 1 = bs.get? (e + 1) from by
          simp only [List.get?]
          rw [List.getElem?_drop]]
        rw [if_pos hs.2]
      have hsign : evalCond (rfcEnvAt b o i n s d (e + 1)) m rfcSignCond = .ok true := by
        have hc := rfc_evalCond_sign (bs := bs) (b := b) (o := o) (i := i)
          (n := n) (s := s) (d := d) (e := e + 1) (m := m) hlen hn64 hbytes (by omega)
        rw [hc]; simp [hs]
      have he1 : e + 1 < 2 ^ 64 := by omega
      have he2 : (e + 1) + 1 < 2 ^ 64 := by omega
      have hsteps : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
          rfcExpBranch, .seq rfcB10 k0⟩
          ⟨rfcEnvAt b o i n s d (e + 2), m, shippedProgram, .u64,
            rfcExpDigitRest, .seq rfcB10 k0⟩ := by
        refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteT hhead)) ?_
        refine rfc_Steps.trans (rfc_Steps_one rfc_Step_seq) ?_
        refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_assign
          (rfc_eval_arith_add1 (rfcEnvAt_e b o i n s d e) he1)
          (rfc_cast_u64_u64 (Int.natCast_nonneg (e + 1))
            (by exact_mod_cast he1)))) ?_
        rw [rfcEnvAt_update_e]
        refine rfc_Steps.trans (rfc_Steps_one rfc_Step_seq) ?_
        refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteT hsign)) ?_
        refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_assign
          (rfc_eval_arith_add1 (rfcEnvAt_e b o i n s d (e + 1)) he2)
          (rfc_cast_u64_u64 (Int.natCast_nonneg ((e + 1) + 1))
            (by exact_mod_cast he2)))) ?_
        rw [rfcEnvAt_update_e]
        exact .refl _
      have hEdigit := rfc_exp_digit_ends (bs := bs) (b := b) (o := o) (i := i)
        (n := n) (s := s) (d := d) (e0 := e) (q := 2) (m := m) (k0 := k0)
        hlen hn64 hbytes hgo_u hq (by omega)
      have hE := rfc_Ends_steps hsteps hEdigit
      simpa [show e + 2 = e + 2 from rfl] using hE
    · have hq : rfc_cNumExpQ (bs.drop e) = 1 := by
        unfold rfc_cNumExpQ
        rw [show (bs.drop e).get? 1 = bs.get? (e + 1) from by
          simp only [List.get?]
          rw [List.getElem?_drop]]
        rw [if_neg]
        intro hA
        apply hs
        refine ⟨?_, hA⟩
        rcases hA with h | h <;>
          (have := h; simp only [List.get?] at this;
           have hlt := (List.getElem?_eq_some_iff.mp this).1; omega)
      have hsign : evalCond (rfcEnvAt b o i n s d (e + 1)) m rfcSignCond = .ok false := by
        have hc := rfc_evalCond_sign (bs := bs) (b := b) (o := o) (i := i)
          (n := n) (s := s) (d := d) (e := e + 1) (m := m) hlen hn64 hbytes (by omega)
        rw [hc]
        have hdec : decide (e + 1 < n ∧ (bs.get? (e + 1) = some 0x2B ∨
            bs.get? (e + 1) = some 0x2D)) = false := by
          by_cases h : e + 1 < n ∧ (bs.get? (e + 1) = some 0x2B ∨
            bs.get? (e + 1) = some 0x2D)
          · exact absurd h hs
          · simp [h]
        rw [hdec]
      have he1 : e + 1 < 2 ^ 64 := by omega
      have hsteps : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
          rfcExpBranch, .seq rfcB10 k0⟩
          ⟨rfcEnvAt b o i n s d (e + 1), m, shippedProgram, .u64,
            rfcExpDigitRest, .seq rfcB10 k0⟩ := by
        refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteT hhead)) ?_
        refine rfc_Steps.trans (rfc_Steps_one rfc_Step_seq) ?_
        refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_assign
          (rfc_eval_arith_add1 (rfcEnvAt_e b o i n s d e) he1)
          (rfc_cast_u64_u64 (Int.natCast_nonneg (e + 1))
            (by exact_mod_cast he1)))) ?_
        rw [rfcEnvAt_update_e]
        refine rfc_Steps.trans (rfc_Steps_one rfc_Step_seq) ?_
        refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteF hsign)) ?_
        refine rfc_Steps.trans (rfc_Steps_one rfc_Step_skip) ?_
        exact .refl _
      have hEdigit := rfc_exp_digit_ends (bs := bs) (b := b) (o := o) (i := i)
        (n := n) (s := s) (d := d) (e0 := e) (q := 1) (m := m) (k0 := k0)
        hlen hn64 hbytes hgo_u hq (by omega)
      exact rfc_Ends_steps hsteps hEdigit
  · have hskip : evalCond (rfcEnvAt b o i n s d e) m rfcExpCond = .ok false := by
      rw [hcond]; simp [hgo]
    have hsteps : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
        rfcExpBranch, .seq rfcB10 k0⟩
        ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64, rfcB10, k0⟩ := by
      refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteF hskip)) ?_
      refine rfc_Steps.trans (rfc_Steps_one rfc_Step_skip) ?_
      exact .refl _
    have hB10 := rfc_B10_ends (bs := bs) (b := b) (o := o) (i := i) (n := n)
      (s := s) (d := d) (e' := e) (m := m) (k0 := k0) hlen hn64 hbytes he
    have hskip_u : ¬ ((bs.drop e).get? 0 = some 0x65 ∨ (bs.drop e).get? 0 = some 0x45) := by
      rintro (h | h)
      · have hb : bs.get? e = some 0x65 := by
          rw [rfc_get?_eq_drop_zero (x := bs) (e := e)]; exact h
        have hlt : e < n := by
          have hh := hb; simp only [List.get?] at hh
          have := (List.getElem?_eq_some_iff.mp hh).1
          omega
        exact hgo ⟨hlt, Or.inl hb⟩
      · have hb : bs.get? e = some 0x45 := by
          rw [rfc_get?_eq_drop_zero (x := bs) (e := e)]; exact h
        have hlt : e < n := by
          have hh := hb; simp only [List.get?] at hh
          have := (List.getElem?_eq_some_iff.mp hh).1
          omega
        exact hgo ⟨hlt, Or.inr hb⟩
    have hs := rfc_absOpt_cNumExp_skip (u := bs.drop e) (e := e) hskip_u
    have hE := rfc_Ends_steps hsteps hB10
    simpa [hs] using hE

def rfcFracRest : SStmt :=
  .seq (rfcScanAt (.arith .add (.var "e" .u64) (.num 1 .int) .u64))
    rfcExpAfterScan

theorem rfcFracBranch_shape :
    rfcFracBranch =
      .ite rfcFracCond
        (.seq (.ite (rfcNotDigitAt
            (.arith .add (.var "e" .u64) (.num 1 .int) .u64)) rfcRetZero .skip)
          rfcFracRest)
        .skip := rfl

theorem rfcFracRest_shape :
    rfcFracRest =
      .seq (rfcScanAt (.arith .add (.var "e" .u64) (.num 1 .int) .u64))
        rfcExpAfterScan := rfl

theorem rfc_eval_arith_add1' {E : Env} {m : Mem} {e k : Nat}
    (he : E "e" = some (.int (k : Int))) (hk : k + 1 < 2 ^ 64) :
    evalExpr E m (.arith .add (.var "e" .u64) (.num 1 .int) .u64) =
      .ok (.int ((k + 1 : Nat) : Int)) :=
  rfc_eval_arith_add1 (x := "e") he hk

theorem rfc_frac_ends {bs : List UInt8} {b o i n s d e : Nat} {m : Mem} {k0 : SCont}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) (he1_64 : e + 1 < 2 ^ 64) :
    rfc_Ends shippedProgram .u64 (rfcEnvAt b o i n s d e) m k0
      (.seq rfcB9 k0) rfcFracBranch
      (.int (rfc_absOpt e (rfc_cNumTail (bs.drop e)) : Int)) m := by
  have he64 : e < 2 ^ 64 := by omega
  have hcond := rfc_evalCond_frac (bs := bs) (b := b) (o := o) (i := i)
    (n := n) (s := s) (d := d) (e := e) (m := m) hlen hn64 hbytes he
  by_cases hdot : e < n ∧ bs.get? e = some 0x2E
  · have hdot_u : (bs.drop e).get? 0 = some 0x2E := by
      have h0 : (bs.drop e).get? 0 = bs.get? e :=
        (rfc_get?_eq_drop_zero (x := bs) (e := e)).symm
      rw [h0]; exact hdot.2
    have hfracT : evalCond (rfcEnvAt b o i n s d e) m rfcFracCond = .ok true := by
      rw [hcond]; simp [hdot]
    have he1 : e + 1 < 2 ^ 64 := by omega
    by_cases hd : rfc_cNumDigit (bs.drop e) 1 = true
    · obtain ⟨c, hgetq, hdigq⟩ := (rfc_cNumDigit_eq_true_iff (bs.drop e) 1).mp hd
      have hgetq' : bs.get? (e + 1) = some c := by
        have h := hgetq
        simp only [List.get?] at h ⊢
        rwa [List.getElem?_drop] at h
      have hqlen : 1 < (bs.drop e).length := by
        have h := hgetq; simp only [List.get?] at h
        exact (List.getElem?_eq_some_iff.mp h).1
      have hklt : e + 1 < n := by
        rw [List.length_drop, hlen] at hqlen; omega
      have hbo : byteOf m b o (e + 1) = c.toNat := rfc_byteOf_of hbytes (by omega) hgetq'
      have hdig : isDigitNat (byteOf m b o (e + 1)) := by
        rw [hbo]; exact (rfc_isDigitByte_true_iff c).mp hdigq
      have hidx : evalExpr (rfcEnvAt b o i n s d e) m
          (.arith .add (.var "e" .u64) (.num 1 .int) .u64) =
          .ok (.int ((e + 1 : Nat) : Int)) :=
        rfc_eval_arith_add1' (E := rfcEnvAt b o i n s d e) (m := m)
          (e := e) (k := e) (rfcEnvAt_e b o i n s d e) he1
      have hcondD := rfc_evalCond_notDigitAt_gen (bs := bs) (b := b) (o := o)
        (i := i) (n := n) (s := s) (d := d) (e := e) (m := m)
        (idx := .arith .add (.var "e" .u64) (.num 1 .int) .u64) (k := e + 1)
        (rfcEnvAt_data b o i n s d e) rfl hidx
        (rfcEnvAt_n b o i n s d e) (by omega) hn64 hbytes hklt (by omega)
      have hF : evalCond (rfcEnvAt b o i n s d e) m
          (rfcNotDigitAt (.arith .add (.var "e" .u64) (.num 1 .int) .u64))
          = .ok false := by
        rw [hcondD]; simp [hklt, hdig]
      have hpre := rfc_numberPre_of (bs := bs) (b := b) (o := o) (n := n)
        (k := e + 1) (m := m) hlen hn64 hbytes hklt hdig
      have hdata := rfcEnvAt_data b o i n s d e
      have hn := rfcEnvAt_n b o i n s d e
      have hidxty : SExpr.ty (.arith .add (.var "e" .u64) (.num 1 .int) .u64) = .u64 := rfl
      obtain ⟨n1, hrun1⟩ := rfc_scan_run (E := rfcEnvAt b o i n s d e)
        (m := m) (k0 := .seq rfcB9 k0) (rest := rfcExpAfterScan)
        (b := b) (o := o) (n := n) (s' := e + 1)
        (idx := .arith .add (.var "e" .u64) (.num 1 .int) .u64)
        hdata hn hidx hidxty hn64 he1 hpre
      have hres := rfc_scanStop_digitRun (bs := bs) (b := b) (o := o) (m := m)
        hbytes (e + 1) (by omega)
      have hresn : numberResult (byteOf m b o) n (e + 1)
          = (e + 1) + (digitRun (bs.drop (e + 1))).1.length := by
        show scanStop (byteOf m b o) n (e + 1) = _
        rw [← hlen]; exact hres
      have hd'le : numberResult (byteOf m b o) n (e + 1) ≤ n := by
        rw [hresn]
        have := rfc_digitRun_len_le (bs.drop (e + 1))
        rw [List.length_drop, hlen] at this
        omega
      have hD : numberResult (byteOf m b o) n (e + 1)
          = e + rfc_cNumRunEnd (bs.drop e) 1 := by
        rw [hresn]
        unfold rfc_cNumRunEnd
        rw [show (digitRun ((bs.drop e).drop 1)).1.length
            = (digitRun (bs.drop (e + 1))).1.length from by rw [List.drop_drop]]
        omega
      have hdropd : bs.drop (numberResult (byteOf m b o) n (e + 1))
          = (bs.drop e).drop (rfc_cNumRunEnd (bs.drop e) 1) := by
        rw [hD, List.drop_drop]
      have hne : rfc_cNumRunEnd (bs.drop e) 1 ≠ 0 := rfc_cNumRunEnd_ne_zero hd
      have hexp : rfc_absOpt (numberResult (byteOf m b o) n (e + 1))
            (rfc_cNumExp (bs.drop (numberResult (byteOf m b o) n (e + 1))))
          = rfc_absOpt e (rfc_cNumTail (bs.drop e)) := by
        rw [hdropd, hD]
        exact rfc_absOpt_cNumTail_dot (u := bs.drop e) (e := e) hdot_u hd hne
      have hstepsA : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
          rfcFracBranch, .seq rfcB9 k0⟩
          ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
            .seq (.ite (rfcNotDigitAt
              (.arith .add (.var "e" .u64) (.num 1 .int) .u64)) rfcRetZero .skip)
              rfcFracRest, .seq rfcB9 k0⟩ := by
        rw [rfcFracBranch_shape]
        exact rfc_Steps_one (rfc_Step_iteT hfracT)
      have hstepsB : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
          .seq (.ite (rfcNotDigitAt
            (.arith .add (.var "e" .u64) (.num 1 .int) .u64)) rfcRetZero .skip)
            rfcFracRest, .seq rfcB9 k0⟩
          ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
            .ite (rfcNotDigitAt
              (.arith .add (.var "e" .u64) (.num 1 .int) .u64)) rfcRetZero .skip,
            .seq rfcFracRest (.seq rfcB9 k0)⟩ :=
        rfc_Steps_one rfc_Step_seq
      have hstepsC : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
          .ite (rfcNotDigitAt
            (.arith .add (.var "e" .u64) (.num 1 .int) .u64)) rfcRetZero .skip,
            .seq rfcFracRest (.seq rfcB9 k0)⟩
          ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
            rfcFracRest, .seq rfcB9 k0⟩ := by
        refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteF hF)) ?_
        refine rfc_Steps.trans (rfc_Steps_one rfc_Step_skip) ?_
        exact .refl _
      have hstepsD : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
          rfcFracRest, .seq rfcB9 k0⟩
          ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
            rfcScanAt (.arith .add (.var "e" .u64) (.num 1 .int) .u64),
            .seq rfcExpAfterScan (.seq rfcB9 k0)⟩ := by
        rw [rfcFracRest_shape]
        exact rfc_Steps_one rfc_Step_seq
      have hstepsE : rfc_Steps ⟨Env.update (rfcEnvAt b o i n s d e) "d"
            (.int ((numberResult (byteOf m b o) n (e + 1)) : Int)), m, shippedProgram, .u64,
            rfcExpAfterScan, .seq rfcB9 k0⟩
          ⟨rfcEnvAt b o i n s (numberResult (byteOf m b o) n (e + 1))
              (numberResult (byteOf m b o) n (e + 1)), m, shippedProgram, .u64,
            rfcB9, k0⟩ := by
        have hE0 : rfc_Steps ⟨Env.update (rfcEnvAt b o i n s d e) "d"
            (.int ((numberResult (byteOf m b o) n (e + 1)) : Int)), m, shippedProgram, .u64,
            rfcExpAfterScan, .seq rfcB9 k0⟩
            ⟨rfcEnvAt b o i n s (numberResult (byteOf m b o) n (e + 1)) e, m,
              shippedProgram, .u64, rfcExpAfterScan, .seq rfcB9 k0⟩ := by
          rw [rfcEnvAt_update_d (b := b) (o := o) (i := i) (n := n)
            (s := s) (d := d) (e := e) (d' := numberResult (byteOf m b o) n (e + 1))]
          exact .refl _
        refine rfc_Steps.trans hE0 ?_
        refine rfc_Steps.trans (rfc_Steps_one rfc_Step_seq) ?_
        refine rfc_Steps.trans (rfc_dzero_continue_g (b := b) (o := o) (i := i)
          (n := n) (s := s) (d := (numberResult (byteOf m b o) n (e + 1))) (e := e) (m := m)
          (k0 := .seq rfcB9 k0) (next := rfcAssignED)
          (by have := hd'le; omega) ?_) ?_
        · intro hz; apply hne; omega
        · exact rfc_assignED_g (b := b) (o := o) (i := i) (n := n) (s := s)
            (d := (numberResult (byteOf m b o) n (e + 1))) (e := e) (m := m)
            (k0 := k0) (next := rfcB9) (by have := hd'le; omega)
      have hpreSteps : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
          rfcFracBranch, .seq rfcB9 k0⟩
          ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
            rfcScanAt (.arith .add (.var "e" .u64) (.num 1 .int) .u64),
            .seq rfcExpAfterScan (.seq rfcB9 k0)⟩ :=
        rfc_Steps.trans hstepsA (rfc_Steps.trans hstepsB (rfc_Steps.trans hstepsC hstepsD))
      have hstepsExp : rfc_Steps ⟨rfcEnvAt b o i n s (numberResult (byteOf m b o) n (e + 1))
            (numberResult (byteOf m b o) n (e + 1)), m, shippedProgram, .u64, rfcB9, k0⟩
          ⟨rfcEnvAt b o i n s (numberResult (byteOf m b o) n (e + 1))
              (numberResult (byteOf m b o) n (e + 1)), m, shippedProgram, .u64,
            rfcExpBranch, .seq rfcB10 k0⟩ := rfc_Steps_one rfc_Step_seq
      have hEscan : rfc_Ends shippedProgram .u64 (rfcEnvAt b o i n s d e) m k0
          (.seq rfcExpAfterScan (.seq rfcB9 k0))
          (rfcScanAt (.arith .add (.var "e" .u64) (.num 1 .int) .u64))
          (.int (rfc_absOpt (numberResult (byteOf m b o) n (e + 1))
            (rfc_cNumExp (bs.drop (numberResult (byteOf m b o) n (e + 1)))) : Int)) m :=
        rfc_Ends_run hrun1 (rfc_Ends_steps hstepsE (rfc_Ends_steps hstepsExp
          (rfc_exp_ends (bs := bs) (b := b) (o := o) (i := i) (n := n)
            (s := s) (d := numberResult (byteOf m b o) n (e + 1))
            (e := numberResult (byteOf m b o) n (e + 1)) (m := m) (k0 := k0)
            hlen hn64 hbytes (by have := hd'le; omega))))
      have hE := rfc_Ends_steps hpreSteps hEscan
      simpa [hexp] using hE
    · -- no digit after the dot
      have hdfalse : rfc_cNumDigit (bs.drop e) 1 = false := Bool.eq_false_iff.mpr hd
      have hnot : ¬ (e + 1 < n ∧ isDigitNat (byteOf m b o (e + 1))) := by
        rintro ⟨hklt, hdig⟩
        have hcell := hbytes (e + 1) (by omega)
        have hgc : bs.get? (e + 1) = some (bs.get ⟨e + 1, by omega⟩) :=
          List.getElem?_eq_getElem (by omega)
        have hbo : byteOf m b o (e + 1) = (bs.get ⟨e + 1, by omega⟩).toNat := by
          rw [byteOf, hcell]
        have hdigb : isDigitByte (bs.get ⟨e + 1, by omega⟩) = true := by
          rw [rfc_isDigitByte_true_iff]; rwa [hbo] at hdig
        have hcd : rfc_cNumDigit bs (e + 1) = true := by
          simp only [rfc_cNumDigit, hgc, hdigb]
        have := rfc_cNumDigit_drop bs e 1
        rw [← this] at hcd
        rw [hdfalse] at hcd
        exact Bool.noConfusion hcd
      have hidx : evalExpr (rfcEnvAt b o i n s d e) m
          (.arith .add (.var "e" .u64) (.num 1 .int) .u64) =
          .ok (.int ((e + 1 : Nat) : Int)) :=
        rfc_eval_arith_add1' (E := rfcEnvAt b o i n s d e) (m := m)
          (e := e) (k := e) (rfcEnvAt_e b o i n s d e) he1_64
      have hT : evalCond (rfcEnvAt b o i n s d e) m
          (rfcNotDigitAt (.arith .add (.var "e" .u64) (.num 1 .int) .u64)) = .ok true := by
        by_cases hklt : e + 1 < n
        · have hcondD := rfc_evalCond_notDigitAt_gen (bs := bs) (b := b) (o := o)
            (i := i) (n := n) (s := s) (d := d) (e := e) (m := m)
            (idx := .arith .add (.var "e" .u64) (.num 1 .int) .u64) (k := e + 1)
            (rfcEnvAt_data b o i n s d e) rfl hidx
            (rfcEnvAt_n b o i n s d e) (by omega) hn64 hbytes hklt (by omega)
          rw [hcondD]; simp [hnot]
        · have hcondG := rfc_evalCond_notDigitAt_gen_ge (bs := bs) (b := b) (o := o)
            (i := i) (n := n) (s := s) (d := d) (e := e) (m := m)
            (idx := .arith .add (.var "e" .u64) (.num 1 .int) .u64) (k := e + 1)
            (rfcEnvAt_data b o i n s d e) rfl hidx
            (rfcEnvAt_n b o i n s d e) (by omega) hn64 hklt
          exact hcondG
      have hsteps1 : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
          rfcFracBranch, .seq rfcB9 k0⟩
          ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
            .seq (.ite (rfcNotDigitAt
              (.arith .add (.var "e" .u64) (.num 1 .int) .u64)) rfcRetZero .skip)
              rfcFracRest, .seq rfcB9 k0⟩ := by
        rw [rfcFracBranch_shape]
        exact rfc_Steps_one (rfc_Step_iteT hfracT)
      have hsteps2 : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
          .seq (.ite (rfcNotDigitAt
            (.arith .add (.var "e" .u64) (.num 1 .int) .u64)) rfcRetZero .skip)
            rfcFracRest, .seq rfcB9 k0⟩
          ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
            .ite (rfcNotDigitAt
              (.arith .add (.var "e" .u64) (.num 1 .int) .u64)) rfcRetZero .skip,
            .seq rfcFracRest (.seq rfcB9 k0)⟩ :=
        rfc_Steps_one rfc_Step_seq
      have hsteps3 : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
          .ite (rfcNotDigitAt
            (.arith .add (.var "e" .u64) (.num 1 .int) .u64)) rfcRetZero .skip,
            .seq rfcFracRest (.seq rfcB9 k0)⟩
          ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
            rfcRetZero, .seq rfcFracRest (.seq rfcB9 k0)⟩ :=
        rfc_Steps_one (rfc_Step_iteT hT)
      have hpass : RetPass (.seq rfcFracRest (.seq rfcB9 k0)) k0 :=
        fun {env m p rt v o} h => SResumeRet.seq (SResumeRet.seq h)
      have hret : rfc_Ends shippedProgram .u64 (rfcEnvAt b o i n s d e) m k0
          (.seq rfcFracRest (.seq rfcB9 k0))
          (.ret (some (.num 0 .int))) (.int 0) m :=
        rfc_Ends_ret0_u64 (k0 := k0) hpass
      have hE := rfc_Ends_steps hsteps1 (rfc_Ends_steps hsteps2 (rfc_Ends_steps hsteps3 hret))
      have hz : rfc_absOpt e (rfc_cNumTail (bs.drop e)) = 0 :=
        rfc_absOpt_cNumTail_nodigit (u := bs.drop e) (e := e) hdot_u hdfalse
      simpa [hz] using hE
  · -- no dot
    have hnodot : ¬ ((bs.drop e).get? 0 = some 0x2E) := by
      intro h
      have hb : bs.get? e = some 0x2E := by
        rw [rfc_get?_eq_drop_zero (x := bs) (e := e)]; exact h
      have hlt : e < n := by
        have hh := hb; simp only [List.get?] at hh
        have := (List.getElem?_eq_some_iff.mp hh).1; omega
      exact hdot ⟨hlt, hb⟩
    have hskip : evalCond (rfcEnvAt b o i n s d e) m rfcFracCond = .ok false := by
      rw [hcond]; simp [hdot]
    have hsteps : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
        rfcFracBranch, .seq rfcB9 k0⟩
        ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64, rfcB9, k0⟩ := by
      rw [rfcFracBranch_shape]
      refine rfc_Steps.trans (rfc_Steps_one (rfc_Step_iteF hskip)) ?_
      refine rfc_Steps.trans (rfc_Steps_one rfc_Step_skip) ?_
      exact .refl _
    have hstepsExp : rfc_Steps ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
        rfcB9, k0⟩
        ⟨rfcEnvAt b o i n s d e, m, shippedProgram, .u64,
          rfcExpBranch, .seq rfcB10 k0⟩ := rfc_Steps_one rfc_Step_seq
    have hE := rfc_Ends_steps hsteps (rfc_Ends_steps hstepsExp
      (rfc_exp_ends (bs := bs) (b := b) (o := o) (i := i) (n := n)
        (s := s) (d := d) (e := e) (m := m) (k0 := k0) hlen hn64 hbytes he))
    have hval : rfc_absOpt e (rfc_cNumTail (bs.drop e))
        = rfc_absOpt e (rfc_cNumExp (bs.drop e)) :=
      rfc_absOpt_cNumTail_nodot (u := bs.drop e) (e := e) hnodot
    simpa [hval] using hE

theorem rfc_int_ends {bs : List UInt8} {b o i n : Nat} {m : Mem} {k0 : SCont}
    (hlen : bs.length = n) (hi : i < n) (hn30 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hstart : bs.get? i = some 0x2D ∨
      ∃ d : UInt8, bs.get? i = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57) :
    rfc_Ends shippedProgram .u64 (rfcEnvAt b o i n i 0 0) m k0 k0 rfcB2
      (.int (rfc_absOpt i (rfc_cNumEnd (bs.drop i)) : Int)) m := by
  have hn64 : n < 2 ^ 64 := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have hs0le : rfc_cNumS (bs.drop i) ≤ 1 := by
    unfold rfc_cNumS; split <;> omega
  have hs : i + rfc_cNumS (bs.drop i) ≤ n := by omega
  have hs64 : i + rfc_cNumS (bs.drop i) < 2 ^ 64 := by omega
  have hstepsMinus : rfc_Steps ⟨rfcEnvAt b o i n i 0 0, m, shippedProgram, .u64,
      rfcB2, k0⟩
      ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i)) 0 0, m,
        shippedProgram, .u64, rfcB3, k0⟩ :=
    rfc_Steps.trans (rfc_Steps_one rfc_Step_seq)
      (rfc_minus_steps (bs := bs) (b := b) (o := o) (i := i) (n := n)
        (m := m) (k := k0) hlen hi hn64 hbytes)
  have hstepsDigit : rfc_Steps ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i)) 0 0, m,
      shippedProgram, .u64, rfcB3, k0⟩
      ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i)) 0 0, m,
        shippedProgram, .u64, rfcDigitIf, .seq rfcB4 k0⟩ :=
    rfc_Steps_one rfc_Step_seq
  by_cases hd : rfc_cNumDigit (bs.drop i) (rfc_cNumS (bs.drop i)) = true
  · -- a digit at the sign-adjusted cursor
    obtain ⟨c, hgetq, hdigq⟩ :=
      (rfc_cNumDigit_eq_true_iff (bs.drop i) (rfc_cNumS (bs.drop i))).mp hd
    have hgetq' : bs.get? (i + rfc_cNumS (bs.drop i)) = some c := by
      have h := hgetq
      simp only [List.get?] at h ⊢
      rwa [List.getElem?_drop] at h
    have hqlen : rfc_cNumS (bs.drop i) < (bs.drop i).length := by
      have h := hgetq; simp only [List.get?] at h
      exact (List.getElem?_eq_some_iff.mp h).1
    have hklt : i + rfc_cNumS (bs.drop i) < n := by
      rw [List.length_drop, hlen] at hqlen; omega
    have hbo : byteOf m b o (i + rfc_cNumS (bs.drop i)) = c.toNat :=
      rfc_byteOf_of hbytes (by omega) hgetq'
    have hdig : isDigitNat (byteOf m b o (i + rfc_cNumS (bs.drop i))) := by
      rw [hbo]; exact (rfc_isDigitByte_true_iff c).mp hdigq
    have hstepsDigitCont : rfc_Steps ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i)) 0 0, m,
        shippedProgram, .u64, rfcDigitIf, .seq rfcB4 k0⟩
        ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i)) 0 0, m,
          shippedProgram, .u64, rfcB4, k0⟩ :=
      rfc_digit_continue_g (bs := bs) (b := b) (o := o) (i := i) (n := n)
        (s := i + rfc_cNumS (bs.drop i)) (d := 0) (e := 0) (m := m)
        (k0 := k0) (next := rfcB4) hlen hn64 hbytes hs ⟨hklt, hdig⟩
    have hpre := rfc_numberPre_of (bs := bs) (b := b) (o := o) (n := n)
      (k := i + rfc_cNumS (bs.drop i)) (m := m) hlen hn64 hbytes hklt hdig
    have hidx : evalExpr (rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i)) 0 0) m
        (.var "s" .u64) = .ok (.int ((i + rfc_cNumS (bs.drop i) : Nat) : Int)) :=
      rfc_eval_var (m := m) (ty := .u64)
        (rfcEnvAt_s b o i n (i + rfc_cNumS (bs.drop i)) 0 0)
    obtain ⟨n1, hrun1⟩ := rfc_scan_run
      (E := rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i)) 0 0)
      (m := m) (k0 := k0) (rest := rfcB5)
      (b := b) (o := o) (n := n) (s' := i + rfc_cNumS (bs.drop i))
      (idx := .var "s" .u64)
      (rfcEnvAt_data b o i n (i + rfc_cNumS (bs.drop i)) 0 0)
      (rfcEnvAt_n b o i n (i + rfc_cNumS (bs.drop i)) 0 0)
      hidx rfl hn64 hs64 hpre
    have hstepsScan : rfc_Steps
        ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i)) 0 0, m, shippedProgram, .u64,
          rfcB4, k0⟩
        ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i)) 0 0, m, shippedProgram, .u64,
          rfcScanAt (.var "s" .u64), .seq rfcB5 k0⟩ :=
      rfc_Steps_one rfc_Step_seq
    have hres := rfc_scanStop_digitRun (bs := bs) (b := b) (o := o) (m := m)
      hbytes (i + rfc_cNumS (bs.drop i)) (by omega)
    have hresn : numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))
        = (i + rfc_cNumS (bs.drop i))
          + (digitRun (bs.drop (i + rfc_cNumS (bs.drop i)))).1.length := by
      show scanStop (byteOf m b o) n (i + rfc_cNumS (bs.drop i)) = _
      rw [← hlen]; exact hres
    have hd'le : numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i)) ≤ n := by
      rw [hresn]
      have := rfc_digitRun_len_le (bs.drop (i + rfc_cNumS (bs.drop i)))
      rw [List.length_drop, hlen] at this
      omega
    have hD : numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))
        = i + rfc_cNumRunEnd (bs.drop i) (rfc_cNumS (bs.drop i)) := by
      rw [hresn]
      unfold rfc_cNumRunEnd
      rw [show (digitRun ((bs.drop i).drop (rfc_cNumS (bs.drop i)))).1.length
          = (digitRun (bs.drop (i + rfc_cNumS (bs.drop i)))).1.length from by
        rw [List.drop_drop]]
      omega
    have hdropd : bs.drop (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i)))
        = (bs.drop i).drop (rfc_cNumRunEnd (bs.drop i) (rfc_cNumS (bs.drop i))) := by
      rw [hD, List.drop_drop]
    have hne : rfc_cNumRunEnd (bs.drop i) (rfc_cNumS (bs.drop i)) ≠ 0 :=
      rfc_cNumRunEnd_ne_zero hd
    have hstepsAfterScan : rfc_Steps
        ⟨Env.update (rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i)) 0 0) "d"
          (.int ((numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))) : Int)),
          m, shippedProgram, .u64, rfcB5, k0⟩
        ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i))
            (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))) 0, m,
          shippedProgram, .u64, rfcDZeroIf, .seq rfcB6 k0⟩ := by
      rw [rfcEnvAt_update_d (b := b) (o := o) (i := i) (n := n)
        (s := i + rfc_cNumS (bs.drop i)) (d := 0) (e := 0)
        (d' := numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i)))]
      exact rfc_Steps_one rfc_Step_seq
    have hstepsDZero : rfc_Steps
        ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i))
            (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))) 0, m,
          shippedProgram, .u64, rfcDZeroIf, .seq rfcB6 k0⟩
        ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i))
            (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))) 0, m,
          shippedProgram, .u64, rfcB6, k0⟩ := by
      refine rfc_Steps.trans (rfc_dzero_continue_g (b := b) (o := o) (i := i)
        (n := n) (s := i + rfc_cNumS (bs.drop i))
        (d := numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i)))
        (e := 0) (m := m) (k0 := k0) (next := rfcB6)
        (by have := hd'le; omega) ?_) ?_
      · intro hz; apply hne; omega
      · exact .refl _
    have hstepsLead : rfc_Steps
        ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i))
            (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))) 0, m,
          shippedProgram, .u64, rfcB6, k0⟩
        ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i))
            (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))) 0, m,
          shippedProgram, .u64, rfcLeadIf, .seq rfcB7 k0⟩ :=
      rfc_Steps_one rfc_Step_seq
    by_cases hleadcond : bs.get? (i + rfc_cNumS (bs.drop i)) = some 0x30 ∧
        i + rfc_cNumS (bs.drop i) + 1 <
          numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))
    · -- leading zero: refuse
      have hlead_lead : (bs.drop i).get? (rfc_cNumS (bs.drop i)) = some 0x30 ∧
          rfc_cNumS (bs.drop i) + 1 <
            rfc_cNumRunEnd (bs.drop i) (rfc_cNumS (bs.drop i)) := by
        have hbeq : bs.get? (i + rfc_cNumS (bs.drop i)) = some 0x30 := hleadcond.1
        have hb0 : (bs.drop i).get? (rfc_cNumS (bs.drop i))
            = bs.get? (i + rfc_cNumS (bs.drop i)) := by
          rw [rfc_get?_eq_drop_zero (x := bs) (e := i + rfc_cNumS (bs.drop i))]
          rw [show bs.drop (i + rfc_cNumS (bs.drop i))
              = (bs.drop i).drop (rfc_cNumS (bs.drop i)) from by rw [List.drop_drop]]
          exact rfc_get?_eq_drop_zero (x := bs.drop i)
            (e := rfc_cNumS (bs.drop i))
        refine ⟨by rw [hb0]; exact hbeq, ?_⟩
        have := hleadcond.2
        rw [hD] at this
        omega
      have hz : rfc_absOpt i (rfc_cNumEnd (bs.drop i)) = 0 :=
        rfc_absOpt_cNumEnd_lead (l := bs.drop i) (e := i) hd hlead_lead
      have hElead := rfc_lead_refuse (bs := bs) (b := b) (o := o) (i := i) (n := n)
        (s := i + rfc_cNumS (bs.drop i))
        (d := numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i)))
        (e := 0) (m := m) (k0 := k0) hlen hn64 hbytes hklt (by omega)
        (by have := hd'le; omega) hleadcond
      have hEscan : rfc_Ends shippedProgram .u64
          (rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i)) 0 0) m k0
          (.seq rfcB5 k0) (rfcScanAt (.var "s" .u64)) (.int 0) m :=
        rfc_Ends_run hrun1
          (rfc_Ends_steps hstepsAfterScan
            (rfc_Ends_steps hstepsDZero
              (rfc_Ends_steps hstepsLead
                (by simpa [hz] using hElead))))
      have hAll := rfc_Ends_steps (rfc_Steps.trans hstepsMinus
        (rfc_Steps.trans hstepsDigit hstepsDigitCont))
        (rfc_Ends_steps hstepsScan hEscan)
      simpa [hz] using hAll
    · -- continue with the fraction/exponent/guard tail
      have hstepsLeadCont : rfc_Steps
          ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i))
              (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))) 0, m,
            shippedProgram, .u64, rfcLeadIf, .seq rfcB7 k0⟩
          ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i))
              (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))) 0, m,
            shippedProgram, .u64, rfcB7, k0⟩ :=
        rfc_lead_continue (bs := bs) (b := b) (o := o) (i := i) (n := n)
          (s := i + rfc_cNumS (bs.drop i))
          (d := numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i)))
          (e := 0) (m := m) (k0 := k0) hlen hn64 hbytes hklt (by omega)
          (by have := hd'le; omega) hleadcond
      have hstepsAssign : rfc_Steps
          ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i))
              (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))) 0, m,
            shippedProgram, .u64, rfcB7, k0⟩
          ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i))
              (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i)))
              (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))), m,
            shippedProgram, .u64, rfcB8, k0⟩ :=
        rfc_Steps.trans (rfc_Steps_one rfc_Step_seq)
          (rfc_assignED_g (b := b) (o := o) (i := i) (n := n)
            (s := i + rfc_cNumS (bs.drop i))
            (d := numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i)))
            (e := 0) (m := m) (k0 := k0) (next := rfcB8)
            (by have := hd'le; omega))
      have hstepsFrac : rfc_Steps
          ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i))
              (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i)))
              (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))), m,
            shippedProgram, .u64, rfcB8, k0⟩
          ⟨rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i))
              (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i)))
              (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i))), m,
            shippedProgram, .u64, rfcFracBranch, .seq rfcB9 k0⟩ :=
        rfc_Steps_one rfc_Step_seq
      have hlead' : ¬ ((bs.drop i).get? (rfc_cNumS (bs.drop i)) = some 0x30 ∧
          rfc_cNumS (bs.drop i) + 1 <
            rfc_cNumRunEnd (bs.drop i) (rfc_cNumS (bs.drop i))) := by
        rintro ⟨h30, hlt⟩
        apply hleadcond
        have hbeq : bs.get? (i + rfc_cNumS (bs.drop i)) = some 0x30 := by
          rw [rfc_get?_eq_drop_zero (x := bs) (e := i + rfc_cNumS (bs.drop i))]
          rw [show bs.drop (i + rfc_cNumS (bs.drop i))
              = (bs.drop i).drop (rfc_cNumS (bs.drop i)) from by rw [List.drop_drop]]
          rw [← rfc_get?_eq_drop_zero (x := bs.drop i) (e := rfc_cNumS (bs.drop i))]
          exact h30
        refine ⟨hbeq, ?_⟩
        rw [hD]; omega
      have hval : rfc_absOpt
            (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i)))
            (rfc_cNumTail (bs.drop
              (numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i)))))
          = rfc_absOpt i (rfc_cNumEnd (bs.drop i)) := by
        rw [hdropd, hD]
        exact rfc_absOpt_cNumEnd_digit (l := bs.drop i) (e := i)
          hd hlead' hne
      have hEfrac := rfc_frac_ends (bs := bs) (b := b) (o := o) (i := i) (n := n)
        (s := i + rfc_cNumS (bs.drop i))
        (d := numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i)))
        (e := numberResult (byteOf m b o) n (i + rfc_cNumS (bs.drop i)))
        (m := m) (k0 := k0) hlen hn64 hbytes (by have := hd'le; omega) (by omega)
      have hEscan : rfc_Ends shippedProgram .u64
          (rfcEnvAt b o i n (i + rfc_cNumS (bs.drop i)) 0 0) m k0
          (.seq rfcB5 k0) (rfcScanAt (.var "s" .u64))
          (.int (rfc_absOpt i (rfc_cNumEnd (bs.drop i)) : Int)) m := by
        refine rfc_Ends_run hrun1 ?_
        refine rfc_Ends_steps hstepsAfterScan ?_
        refine rfc_Ends_steps (rfc_Steps.trans hstepsDZero hstepsLead) ?_
        refine rfc_Ends_steps hstepsLeadCont ?_
        refine rfc_Ends_steps hstepsAssign ?_
        refine rfc_Ends_steps hstepsFrac ?_
        simpa [hval] using hEfrac
      have hAll := rfc_Ends_steps (rfc_Steps.trans hstepsMinus
        (rfc_Steps.trans hstepsDigit hstepsDigitCont))
        (rfc_Ends_steps hstepsScan hEscan)
      simpa using hAll
  · -- no digit: refuse
    have hdfalse : rfc_cNumDigit (bs.drop i) (rfc_cNumS (bs.drop i)) = false :=
      Bool.eq_false_iff.mpr hd
    have hnot : ¬ (i + rfc_cNumS (bs.drop i) < n ∧
        isDigitNat (byteOf m b o (i + rfc_cNumS (bs.drop i)))) := by
      rintro ⟨hklt, hdig⟩
      have hcell := hbytes (i + rfc_cNumS (bs.drop i)) (by omega)
      have hgc : bs.get? (i + rfc_cNumS (bs.drop i)) =
          some (bs.get ⟨i + rfc_cNumS (bs.drop i), by omega⟩) :=
        List.getElem?_eq_getElem (by omega)
      have hbo : byteOf m b o (i + rfc_cNumS (bs.drop i)) =
          (bs.get ⟨i + rfc_cNumS (bs.drop i), by omega⟩).toNat := by
        rw [byteOf, hcell]
      have hdigb : isDigitByte (bs.get ⟨i + rfc_cNumS (bs.drop i), by omega⟩) = true := by
        rw [rfc_isDigitByte_true_iff]; rwa [hbo] at hdig
      have hcd : rfc_cNumDigit bs (i + rfc_cNumS (bs.drop i)) = true := by
        simp only [rfc_cNumDigit, hgc, hdigb]
      have := rfc_cNumDigit_drop bs i (rfc_cNumS (bs.drop i))
      rw [← this] at hcd
      rw [hdfalse] at hcd
      exact Bool.noConfusion hcd
    have hE := rfc_digit_refuse_g (bs := bs) (b := b) (o := o) (i := i) (n := n)
      (s := i + rfc_cNumS (bs.drop i)) (d := 0) (e := 0) (m := m)
      (k0 := k0) (next := rfcB4) hlen hn64 hbytes hs hnot
    have hAll := rfc_Ends_steps (rfc_Steps.trans hstepsMinus hstepsDigit) hE
    have hz : rfc_absOpt i (rfc_cNumEnd (bs.drop i)) = 0 :=
      rfc_absOpt_cNumEnd_nodigit (l := bs.drop i) (e := i) hdfalse
    simpa [hz] using hAll

theorem rfc_number_run_universal :
    ∀ (bs : List UInt8) (args : List Val) (m : Mem) (k : SCont), rfcNumberPre bs args m →
      ∃ (f : SFunc) (v : Val) (m' : Mem),
        shippedProgram.lookup "rfc_number" = some f ∧
          rfcNumberPost bs args m v m' ∧ BodyRun shippedProgram f args m k v m' := by
  intro bs args m k hpre
  obtain ⟨b, o, i, n, hargs, hlen, hi, hn30, hbytes, hstart⟩ := hpre
  have hn64 : n < 2 ^ 64 := by omega
  have hi64 : i < 2 ^ 64 := by omega
  obtain ⟨f, hfn⟩ : ∃ g, shippedProgram.lookup "rfc_number" = some g := ⟨_, rfl⟩
  have hparams : f.params = [("data", .ptr .u8), ("i", .u64), ("n", .u64)] := by
    have h : (shippedProgram.lookup "rfc_number").map (fun g => g.params) =
        some [("data", .ptr .u8), ("i", .u64), ("n", .u64)] := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : f.ret = .u64 := by
    have h : (shippedProgram.lookup "rfc_number").map (fun g => g.ret) = some .u64 := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbodyOf : f.body = bodyOf shippedProgram "rfc_number" := by simp [bodyOf, hfn]
  have hbody : f.body = rfcStart := by
    rw [hbodyOf, rfc_body_eq, rfcBody_start]
  have hval : rfc_absOpt i (rfc_cNumEnd (bs.drop i)) = rfcEnd bs i := by
    simpa [rfc_cNumVal, rfc_absOpt] using rfc_cNumVal_eq_rfcEnd (bs := bs) (i := i) hstart
  have hE := rfc_int_ends (bs := bs) (b := b) (o := o) (i := i) (n := n)
    (m := m) (k0 := k) hlen hi hn30 hbytes hstart
  rw [hval] at hE
  have hinit : rfc_Steps ⟨bindParams f.params args, m, shippedProgram, .u64, f.body, k⟩
      ⟨rfcEnvAt b o i n i 0 0, m, shippedProgram, .u64, rfcB2, k⟩ := by
    rw [hparams, hbody, hargs]
    simpa [rfc_bind] using rfc_init_steps (b := b) (o := o) (i := i) (n := n)
      (m := m) (k := k) hi64
  obtain ⟨n', e, env', kw, hrun, hpass, he, hcast⟩ := rfc_Ends_steps hinit hE
  refine ⟨f, .int (rfcEnd bs i), m, hfn, ?_, ?_⟩
  · exact ⟨b, o, i, n, hargs, hlen, rfl, rfl⟩
  · refine ⟨n', e, env', kw, ?_, hpass, he, ?_⟩
    · simpa [hret] using hrun
    · simpa [hret] using hcast



end RfcNumberUniversal

/-! ## The emitted `scan_token` body and its step layer -/
open Sealean (Val Mem Block Offset Env Fault Chunk Alloc)
open Sealean.Json
open Sealean.Json.Walk
open Sealean.Examples

/-! ## The emitted body -/

/-- The parameter list of `scan_token`. -/
def scan_token_params : List (String × STy) :=
  [("p", .ptr .u8), ("i", .u64), ("n", .u64)]

/-- The parameter environment of a `scan_token` call. -/
def scan_token_env (b o i n : Nat) : Env :=
  bindParams scan_token_params [.ptr b o, .int (i : Int), .int (n : Int)]

/-- The cursor expression `p[i]`. -/
def scan_token_p : SExpr := .var "p" (.ptr .u8)
def scan_token_i : SExpr := .var "i" .u64
def scan_token_n : SExpr := .var "n" .u64
def scan_token_r : SExpr := .var "r" .u64
def scan_token_byte : SExpr := .index scan_token_p scan_token_i .u8
def scan_token_rByte : SExpr := .index scan_token_p scan_token_r .u8
def scan_token_inB : SExpr := .cmp .lt scan_token_i scan_token_n
def scan_token_byteEq (k : Nat) : SExpr := .cmp .eq scan_token_byte (.num k .int)
def scan_token_byteNe (k : Nat) : SExpr := .cmp .ne scan_token_byte (.num k .int)
def scan_token_cnd (k : Nat) : SExpr := .land scan_token_inB (scan_token_byteEq k)
def scan_token_plus1 : SExpr := .arith .add scan_token_i (.num 1 .int) .u64
def scan_token_mul16 (e : SExpr) : SExpr := .arith .mul e (.num 16 .int) .u64
def scan_token_bracket : SExpr := scan_token_mul16 scan_token_plus1
def scan_token_tag (k : Nat) : SExpr := .arith .add scan_token_bracket (.num k .int) .u64
def scan_token_r16 : SExpr := scan_token_mul16 scan_token_r
def scan_token_rAdd (k : Nat) : SExpr := .arith .add scan_token_r16 (.num k .int) .u64
def scan_token_rEq (k : Nat) : SExpr := .cmp .eq scan_token_rByte (.num k .int)
def scan_token_rEqN : SExpr := .cmp .eq scan_token_r scan_token_n

/-- The eleven bytes that are not scalar bytes. -/
def scan_token_ns : List Nat := scanTokenAux_nonScalar

/-- `r == n || p[r]` is one of the eleven non-scalar bytes. -/
def scan_token_rNonScalar : SExpr :=
  scan_token_ns.foldl (fun acc k => SExpr.lor acc (scan_token_rEq k)) scan_token_rEqN

/-- The literal branch's cursor test: `p[i]` is `n`, `t` or `f`. -/
def scan_token_litHead : SExpr :=
  SExpr.lor (SExpr.lor (scan_token_byteEq 110) (scan_token_byteEq 116)) (scan_token_byteEq 102)

/-- The literal branch's entry test. -/
def scan_token_cndLit : SExpr := .land scan_token_inB scan_token_litHead

/-- The literal branch's acceptance test. -/
def scan_token_litCond : SExpr :=
  .land (.cmp .ne scan_token_r (.num 0 .int)) scan_token_rNonScalar

/-- `(p[i] != 'n') * (1 + (p[i] == 'f'))`. -/
def scan_token_litDelta : SExpr :=
  .arith .mul (scan_token_byteNe 110)
    (.arith .add (.num 1 .int) (scan_token_byteEq 102) .int) .int

/-- The literal branch's value: `r * 16 + 6 + (p[i] != 'n') * (1 + (p[i] == 'f'))`. -/
def scan_token_litVal : SExpr :=
  .arith .add (scan_token_rAdd 6) scan_token_litDelta .u64

/-- The number branch's acceptance test: a sign or digit at the cursor. -/
def scan_token_numCond : SExpr :=
  .land scan_token_inB
    (SExpr.lor (scan_token_byteEq 45)
      (SExpr.land (.cmp .le (.num 48 .int) scan_token_byte)
        (.cmp .le scan_token_byte (.num 57 .int))))

/-- The argument list of the three helper calls. -/
def scan_token_callArgs : List SExpr := [scan_token_p, scan_token_i, scan_token_n]

/-- The `if (r != 0) r = r * 16 + 9;` tail of the number branch. -/
def scan_token_numTail : SStmt :=
  .ite (.cmp .ne scan_token_r (.num 0 .int))
    (.assign (.var "r" .u64) (scan_token_rAdd 9)) .skip

/-- The `if (r != 0) r = r * 16 + 10;` tail of the string branch. -/
def scan_token_strTail : SStmt :=
  .ite (.cmp .ne scan_token_r (.num 0 .int))
    (.assign (.var "r" .u64) (scan_token_rAdd 10)) .skip

/-- The literal branch's tail. -/
def scan_token_litTail : SStmt :=
  .ite scan_token_litCond
    (.assign (.var "r" .u64) scan_token_litVal)
    (.assign (.var "r" .u64) (.num 0 .int))

def scan_token_i9 : SStmt :=
  .ite scan_token_numCond
    (.seq (.call "rfc_number" scan_token_callArgs (some ("r", .u64))) scan_token_numTail)
    .skip

def scan_token_i8 : SStmt :=
  .ite scan_token_cndLit
    (.seq (.call "literal" scan_token_callArgs (some ("r", .u64))) scan_token_litTail)
    scan_token_i9

def scan_token_i7 : SStmt :=
  .ite (scan_token_cnd 34)
    (.seq (.call "scan_string" scan_token_callArgs (some ("r", .u64))) scan_token_strTail)
    scan_token_i8

def scan_token_i6 : SStmt := .ite (scan_token_cnd 58) (.assign (.var "r" .u64) (scan_token_tag 5)) scan_token_i7
def scan_token_i5 : SStmt := .ite (scan_token_cnd 44) (.assign (.var "r" .u64) (scan_token_tag 4)) scan_token_i6
def scan_token_i4 : SStmt := .ite (scan_token_cnd 125) (.assign (.var "r" .u64) (scan_token_tag 3)) scan_token_i5
def scan_token_i3 : SStmt := .ite (scan_token_cnd 123) (.assign (.var "r" .u64) (scan_token_tag 2)) scan_token_i4
def scan_token_i2 : SStmt := .ite (scan_token_cnd 93) (.assign (.var "r" .u64) (scan_token_tag 1)) scan_token_i3
def scan_token_i1 : SStmt := .ite (scan_token_cnd 91) (.assign (.var "r" .u64) scan_token_bracket) scan_token_i2

/-- The six punctuation tests followed by the three delegating branches. -/
def scan_token_big : SStmt := scan_token_i1

/-- The recogniser's body. -/
def scan_token_body : SStmt :=
  .seq (.decl "r" .u64 (.num 0 .int))
    (.seq scan_token_big (.ret (some scan_token_r)))

def scan_token_else : SStmt → SStmt
  | .ite _ _ e => e
  | _ => .skip
def scan_token_then : SStmt → SStmt
  | .ite _ t _ => t
  | _ => .skip
def scan_token_cond : SStmt → SExpr
  | .ite c _ _ => c
  | _ => .num 0 .int
def scan_token_fst : SStmt → SStmt
  | .seq a _ => a
  | _ => .skip
def scan_token_snd : SStmt → SStmt
  | .seq _ b => b
  | _ => .skip

theorem scan_token_body_eq : bodyOf shippedProgram "scan_token" = scan_token_body := by
  decide

/-! ## Environment facts -/

theorem scan_token_env_p (b o i n : Nat) : scan_token_env b o i n "p" = some (.ptr b o) := rfl
theorem scan_token_env_i (b o i n : Nat) : scan_token_env b o i n "i" = some (.int (i : Int)) := rfl
theorem scan_token_env_n (b o i n : Nat) : scan_token_env b o i n "n" = some (.int (n : Int)) := rfl

theorem scan_token_env_upd_p (b o i n j : Nat) :
    (Env.update (scan_token_env b o i n) "r" (.int (j : Int))) "p" = some (.ptr b o) := rfl
theorem scan_token_env_upd_i (b o i n j : Nat) :
    (Env.update (scan_token_env b o i n) "r" (.int (j : Int))) "i" = some (.int (i : Int)) := rfl
theorem scan_token_env_upd_n (b o i n j : Nat) :
    (Env.update (scan_token_env b o i n) "r" (.int (j : Int))) "n" = some (.int (n : Int)) := rfl
theorem scan_token_env_upd_r (b o i n j : Nat) :
    (Env.update (scan_token_env b o i n) "r" (.int (j : Int))) "r" = some (.int (j : Int)) := by
  simp [Env.update]

/-! ## Conversions -/

theorem scan_token_cast_to_u64 (src : STy) (x : Int) :
    castVal src .u64 (.int x) =
      .ok (.int (Val.normalize 64 (Ty.interpret src.target x))) := by
  simp only [castVal, Val.cast]
  rw [if_neg (by decide : ¬ (STy.u64.target = Ty.bool)),
    if_pos (by decide : STy.u64.target.isInteger = true)]
  rfl

theorem scan_token_cast_to_int (src : STy) (x : Int) :
    castVal src .int (.int x) =
      .ok (.int (Val.normalize 32 (Ty.interpret src.target x))) := by
  simp only [castVal, Val.cast]
  rw [if_neg (by decide : ¬ (STy.int.target = Ty.bool)),
    if_pos (by decide : STy.int.target.isInteger = true)]
  rfl

theorem scan_token_signedValue32 (x : Int) (h0 : 0 ≤ x) (hx : x < 2 ^ 31) :
    Val.signedValue 32 x = x := by
  have hmod : x % (2 : Int) ^ 32 = x :=
    Int.emod_eq_of_lt h0 (by rw [show (2:Int)^32 = 4294967296 by decide]; omega)
  simp only [Val.signedValue]
  rw [show (2 : Int) ^ (32 - 1) = 2147483648 by decide]
  simp only [Val.normalize, hmod, if_pos (by omega : x < 2147483648)]

theorem scan_token_cast_u64_u64 (x : Int) (h0 : 0 ≤ x) (hx : x < 2 ^ 64) :
    castVal .u64 .u64 (.int x) = .ok (.int x) := by
  rw [scan_token_cast_to_u64 .u64 x]
  simp only [STy.target]
  have hA : Val.normalize 64 (Ty.interpret Ty.u64 x) = x := by
    show x % ((2 : Int) ^ 64) % ((2 : Int) ^ 64) = x
    rw [Int.emod_eq_of_lt h0 hx, Int.emod_eq_of_lt h0 hx]
  rw [hA]

theorem scan_token_cast_int_u64 (x : Int) (h0 : 0 ≤ x) (hx : x < 2 ^ 31) :
    castVal .int .u64 (.int x) = .ok (.int x) := by
  rw [scan_token_cast_to_u64 .int x]
  simp only [STy.target]
  have hs : Ty.interpret Ty.i32 x = x := by
    rw [show Ty.interpret Ty.i32 x = Val.signedValue 32 x from rfl]
    exact scan_token_signedValue32 x h0 hx
  have hA : Val.normalize 64 (Ty.interpret Ty.i32 x) = x := by
    rw [hs]
    show x % ((2 : Int) ^ 64) = x
    exact Int.emod_eq_of_lt h0 (by
      rw [show ((2 : Int) ^ 64) = 18446744073709551616 by decide]
      omega)
  rw [hA]

theorem scan_token_cast_int_int (x : Int) (h0 : 0 ≤ x) (hx : x < 2 ^ 31) :
    castVal .int .int (.int x) = .ok (.int x) := by
  rw [scan_token_cast_to_int .int x]
  simp only [STy.target]
  have hs : Ty.interpret Ty.i32 x = x := by
    rw [show Ty.interpret Ty.i32 x = Val.signedValue 32 x from rfl]
    exact scan_token_signedValue32 x h0 hx
  have hA : Val.normalize 32 (Ty.interpret Ty.i32 x) = x := by
    rw [hs]
    show x % ((2 : Int) ^ 32) = x
    exact Int.emod_eq_of_lt h0 (by
      rw [show ((2 : Int) ^ 32) = 4294967296 by decide]
      omega)
  rw [hA]

theorem scan_token_cast_u8_int (x : Int) (h0 : 0 ≤ x) (hx : x < 256) :
    castVal .u8 .int (.int x) = .ok (.int x) := by
  rw [scan_token_cast_to_int .u8 x]
  simp only [STy.target]
  have hs : Ty.interpret Ty.u8 x = x := by
    rw [show Ty.interpret Ty.u8 x = Val.normalize 8 x from rfl]
    show x % ((2 : Int) ^ 8) = x
    exact Int.emod_eq_of_lt h0 (by
      rw [show ((2 : Int) ^ 8) = 256 by decide]
      omega)
  have hA : Val.normalize 32 (Ty.interpret Ty.u8 x) = x := by
    rw [hs]
    show x % ((2 : Int) ^ 32) = x
    exact Int.emod_eq_of_lt h0 (by
      rw [show ((2 : Int) ^ 32) = 4294967296 by decide]
      omega)
  rw [hA]

/-! ## Expression evaluation -/

theorem scan_token_eval_num (env : Env) (m : Mem) (n : Nat) (t : STy) :
    evalExpr env m (.num n t) = .ok (.int (n : Int)) := rfl

theorem scan_token_eval_var {env : Env} {m : Mem} {x : String} {t : STy} {v : Val}
    (h : env x = some v) : evalExpr env m (.var x t) = .ok v := by
  simp [evalExpr, h]

theorem scan_token_eval_inB {env : Env} {m : Mem} {i n : Nat}
    (hiE : env "i" = some (.int (i : Int))) (hnE : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalExpr env m scan_token_inB = .ok (.int (if i < n then 1 else 0)) := by
  have him : (i : Int) % 18446744073709551616 = (i : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hi64)
  have hnm : (n : Int) % 18446744073709551616 = (n : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hn64)
  simp only [scan_token_inB, scan_token_i, scan_token_n]
  rw [show evalExpr env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) =
      (match evalExpr env m (.var "i" .u64) with
        | .error f => .error f
        | .ok va => match evalExpr env m (.var "n" .u64) with
          | .error f => .error f
          | .ok vb => match castVal .u64 .u64 va, castVal .u64 .u64 vb with
            | .ok va', .ok vb' => Val.compare .u64 .lt va' vb'
            | .error f, _ => .error f
            | _, .error f => .error f) from rfl]
  rw [scan_token_eval_var hiE, scan_token_eval_var hnE]
  dsimp only
  rw [scan_token_cast_u64_u64 (i : Int) (Int.natCast_nonneg _) (by omega),
    scan_token_cast_u64_u64 (n : Int) (Int.natCast_nonneg _) (by omega)]
  dsimp only
  by_cases h : i < n
  · have h' : ((i : Int) < (n : Int)) := by omega
    simp [Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, him, hnm, h, h']
  · have h' : ¬ ((i : Int) < (n : Int)) := by omega
    simp [Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, him, hnm, h, h']

theorem scan_token_eval_index_u8 {env : Env} {m : Mem} {b : Block} {o : Offset} {ix : SExpr}
    {j : Nat} {c : UInt8}
    (hp : env "p" = some (.ptr b o)) (hix : evalExpr env m ix = .ok (.int (j : Int)))
    (hix_ty : ix.ty = .u64) (hj64 : j < 2 ^ 64)
    (hblk : ∃ blk : Alloc, m.blocks b = some blk ∧ o + j < blk.size)
    (hc : m.cell? b (o + j) = some (.byte c)) :
    evalExpr env m (.index scan_token_p ix .u8) = .ok (.int (c.toNat : Int)) := by
  obtain ⟨blk, hblk', hlt⟩ := hblk
  have hjm : (j : Int) % 18446744073709551616 = (j : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hj64)
  have hpz : Ty.interpret Ty.u64 (j : Int) * ((Ty.sizeOf Ty.u8 : Nat) : Int) = (j : Int) := by
    simp [Ty.interpret, Ty.isSigned, Ty.bitWidth, Ty.sizeOf, Val.normalize, hjm]
  have hpad : m.ptrAdd (.ptr b o) (Ty.interpret Ty.u64 (j : Int) * ((Ty.sizeOf Ty.u8 : Nat) : Int))
      = .ok (.ptr b (o + j)) := by
    rw [hpz]
    simp only [Mem.ptrAdd]
    have ho : ¬ ((o : Int) + (j : Int) < 0) := by
      rw [← Int.natCast_add]
      exact Int.not_lt.mpr (Int.natCast_nonneg _)
    rw [if_neg ho]
    simp only [hblk']
    have hle : ((o : Int) + (j : Int)).toNat = o + j := by
      rw [← Int.natCast_add]
      exact Int.toNat_natCast (o + j)
    rw [hle]
    rw [if_pos (Nat.le_of_lt hlt)]
  rw [Fragment.frag_evalExpr_index (a := scan_token_p) (i := ix) (t := .u8) (k := (j : Int))
    (ha := scan_token_eval_var hp) (hi := hix)]
  rw [hix_ty]
  simp only [STy.target]
  rw [hpad]
  simp only [Chunk.ofTy?]
  exact jsonLexAux_mem_load_u8_byte hc

theorem scan_token_eval_byte {env : Env} {m : Mem} {b : Block} {o : Offset} {i : Nat} {c : UInt8}
    (hp : env "p" = some (.ptr b o)) (hiE : env "i" = some (.int (i : Int)))
    (hi64 : i < 2 ^ 64)
    (hblk : ∃ blk : Alloc, m.blocks b = some blk ∧ o + i < blk.size)
    (hc : m.cell? b (o + i) = some (.byte c)) :
    evalExpr env m scan_token_byte = .ok (.int (c.toNat : Int)) := by
  unfold scan_token_byte scan_token_i
  exact scan_token_eval_index_u8 (ix := .var "i" .u64) hp (scan_token_eval_var hiE) rfl hi64 hblk hc

theorem scan_token_eval_rByte {env : Env} {m : Mem} {b : Block} {o : Offset} {j : Nat} {c : UInt8}
    (hp : env "p" = some (.ptr b o)) (hrE : env "r" = some (.int (j : Int)))
    (hj64 : j < 2 ^ 64)
    (hblk : ∃ blk : Alloc, m.blocks b = some blk ∧ o + j < blk.size)
    (hc : m.cell? b (o + j) = some (.byte c)) :
    evalExpr env m scan_token_rByte = .ok (.int (c.toNat : Int)) := by
  unfold scan_token_rByte scan_token_r
  exact scan_token_eval_index_u8 (ix := .var "r" .u64) hp (scan_token_eval_var hrE) rfl hj64 hblk hc

theorem scan_token_eval_byteEq {env : Env} {m : Mem} {c : UInt8} {k : Nat}
    (hb : evalExpr env m scan_token_byte = .ok (.int (c.toNat : Int))) (hk : k < 2 ^ 31) :
    evalExpr env m (scan_token_byteEq k) = .ok (.int (if c.toNat = k then 1 else 0)) := by
  have hc0 : 0 ≤ (c.toNat : Int) := Int.natCast_nonneg _
  have hc256 : (c.toNat : Int) < 256 := by
    have := c.toNat_lt; omega
  have hk0 : 0 ≤ (k : Int) := Int.natCast_nonneg _
  have hk31 : (k : Int) < 2147483648 := by omega
  have hconv : STy.usualConversion .u8 .int = some .int := by decide
  rw [show scan_token_byteEq k = .cmp .eq scan_token_byte (.num k .int) from rfl]
  rw [Fragment.frag_evalExpr_cmp (a := scan_token_byte) (b := .num k .int) (tc := .int) hconv hb
    (scan_token_eval_num env m k .int)]
  simp only [scan_token_byte, scan_token_p, scan_token_i, SExpr.ty]
  rw [scan_token_cast_u8_int (c.toNat : Int) hc0 hc256,
    scan_token_cast_int_int (k : Int) hk0 hk31]
  simp only [Val.compare, cmpOpToVal]
  by_cases h : c.toNat = k
  · have h' : ((c.toNat : Int) = (k : Int)) := Int.ofNat_inj.mpr h
    simp [h, h']
  · have h' : ¬ ((c.toNat : Int) = (k : Int)) := fun hh => h (Int.ofNat_inj.mp hh)
    simp [h, h']

theorem scan_token_eval_byteNe {env : Env} {m : Mem} {c : UInt8} {k : Nat}
    (hb : evalExpr env m scan_token_byte = .ok (.int (c.toNat : Int))) (hk : k < 2 ^ 31) :
    evalExpr env m (scan_token_byteNe k) = .ok (.int (if c.toNat = k then 0 else 1)) := by
  have hc0 : 0 ≤ (c.toNat : Int) := Int.natCast_nonneg _
  have hc256 : (c.toNat : Int) < 256 := by
    have := c.toNat_lt; omega
  have hk0 : 0 ≤ (k : Int) := Int.natCast_nonneg _
  have hk31 : (k : Int) < 2147483648 := by omega
  have hconv : STy.usualConversion .u8 .int = some .int := by decide
  rw [show scan_token_byteNe k = .cmp .ne scan_token_byte (.num k .int) from rfl]
  rw [Fragment.frag_evalExpr_cmp (a := scan_token_byte) (b := .num k .int) (tc := .int) hconv hb
    (scan_token_eval_num env m k .int)]
  simp only [scan_token_byte, scan_token_p, scan_token_i, SExpr.ty]
  rw [scan_token_cast_u8_int (c.toNat : Int) hc0 hc256,
    scan_token_cast_int_int (k : Int) hk0 hk31]
  simp only [Val.compare, cmpOpToVal]
  by_cases h : c.toNat = k
  · have h' : ((c.toNat : Int) = (k : Int)) := Int.ofNat_inj.mpr h
    simp [h, h']
  · have h' : ¬ ((c.toNat : Int) = (k : Int)) := fun hh => h (Int.ofNat_inj.mp hh)
    simp [h, h']

theorem scan_token_eval_rEq {env : Env} {m : Mem} {c : UInt8} {k : Nat}
    (hb : evalExpr env m scan_token_rByte = .ok (.int (c.toNat : Int))) (hk : k < 2 ^ 31) :
    evalExpr env m (scan_token_rEq k) = .ok (.int (if c.toNat = k then 1 else 0)) := by
  have hc0 : 0 ≤ (c.toNat : Int) := Int.natCast_nonneg _
  have hc256 : (c.toNat : Int) < 256 := by
    have := c.toNat_lt; omega
  have hk0 : 0 ≤ (k : Int) := Int.natCast_nonneg _
  have hk31 : (k : Int) < 2147483648 := by omega
  have hconv : STy.usualConversion .u8 .int = some .int := by decide
  rw [show scan_token_rEq k = .cmp .eq scan_token_rByte (.num k .int) from rfl]
  rw [Fragment.frag_evalExpr_cmp (a := scan_token_rByte) (b := .num k .int) (tc := .int) hconv hb
    (scan_token_eval_num env m k .int)]
  simp only [scan_token_rByte, scan_token_r, scan_token_p, scan_token_i, SExpr.ty]
  rw [scan_token_cast_u8_int (c.toNat : Int) hc0 hc256,
    scan_token_cast_int_int (k : Int) hk0 hk31]
  simp only [Val.compare, cmpOpToVal]
  by_cases h : c.toNat = k
  · have h' : ((c.toNat : Int) = (k : Int)) := Int.ofNat_inj.mpr h
    simp [h, h']
  · have h' : ¬ ((c.toNat : Int) = (k : Int)) := fun hh => h (Int.ofNat_inj.mp hh)
    simp [h, h']

/-! ## Boolean operators -/

theorem scan_token_land_one_one {env : Env} {m : Mem} {a b : SExpr}
    (ha : evalExpr env m a = .ok (.int 1)) (hb : evalExpr env m b = .ok (.int 1)) :
    evalExpr env m (.land a b) = .ok (.int 1) := by
  simp [evalExpr, ha, hb, Val.truthy]

theorem scan_token_land_one_zero {env : Env} {m : Mem} {a b : SExpr}
    (ha : evalExpr env m a = .ok (.int 1)) (hb : evalExpr env m b = .ok (.int 0)) :
    evalExpr env m (.land a b) = .ok (.int 0) := by
  simp [evalExpr, ha, hb, Val.truthy]

theorem scan_token_land_zero {env : Env} {m : Mem} {a b : SExpr}
    (ha : evalExpr env m a = .ok (.int 0)) :
    evalExpr env m (.land a b) = .ok (.int 0) := by
  simp [evalExpr, ha, Val.truthy]

theorem scan_token_lor_one {env : Env} {m : Mem} {a b : SExpr}
    (ha : evalExpr env m a = .ok (.int 1)) :
    evalExpr env m (.lor a b) = .ok (.int 1) := by
  simp [evalExpr, ha, Val.truthy]

theorem scan_token_lor_zero_zero {env : Env} {m : Mem} {a b : SExpr}
    (ha : evalExpr env m a = .ok (.int 0)) (hb : evalExpr env m b = .ok (.int 0)) :
    evalExpr env m (.lor a b) = .ok (.int 0) := by
  simp [evalExpr, ha, hb, Val.truthy]

theorem scan_token_lor_zero_one {env : Env} {m : Mem} {a b : SExpr}
    (ha : evalExpr env m a = .ok (.int 0)) (hb : evalExpr env m b = .ok (.int 1)) :
    evalExpr env m (.lor a b) = .ok (.int 1) := by
  simp [evalExpr, ha, hb, Val.truthy]

theorem scan_token_lor_bool {env : Env} {m : Mem} {a b : SExpr} {p q : Bool}
    (ha : evalExpr env m a = .ok (.int (if p then 1 else 0)))
    (hb : evalExpr env m b = .ok (.int (if q then 1 else 0))) :
    evalExpr env m (.lor a b) = .ok (.int (if (p || q) then 1 else 0)) := by
  rw [show evalExpr env m (.lor a b) =
      (match evalExpr env m a with
        | .error f => .error f
        | .ok va => match Val.truthy va with
          | .error f => .error f
          | .ok true => .ok (.int 1)
          | .ok false => match evalExpr env m b with
            | .error f => .error f
            | .ok vb => match Val.truthy vb with
              | .error f => .error f
              | .ok r => .ok (.int (if r then 1 else 0))) from rfl]
  rw [ha, hb]
  cases p <;> cases q <;> simp [Val.truthy]

theorem scan_token_evalCond_true {env : Env} {m : Mem} {e : SExpr}
    (h : evalExpr env m e = .ok (.int 1)) : evalCond env m e = .ok true := by
  simp [evalCond, h, Val.truthy]

theorem scan_token_evalCond_false {env : Env} {m : Mem} {e : SExpr}
    (h : evalExpr env m e = .ok (.int 0)) : evalCond env m e = .ok false := by
  simp [evalCond, h, Val.truthy]

theorem scan_token_eval_orList {env : Env} {m : Mem} {start : SExpr} {p : Bool}
    (hs : evalExpr env m start = .ok (.int (if p then 1 else 0)))
    {c : UInt8} (hb : evalExpr env m scan_token_rByte = .ok (.int (c.toNat : Int))) :
    ∀ (l : List Nat), (∀ k, k ∈ l → k < 2 ^ 31) →
      evalExpr env m (l.foldl (fun acc k => SExpr.lor acc (scan_token_rEq k)) start) =
        .ok (.int (if (p || l.any (fun k => decide (c.toNat = k))) then 1 else 0)) := by
  intro l
  induction l generalizing start p with
  | nil =>
      intro _
      simpa using hs
  | cons k ks ih =>
      intro hl
      have hk : k < 2 ^ 31 := hl k (by simp)
      have hks : ∀ j, j ∈ ks → j < 2 ^ 31 := fun j hj => hl j (by simp [hj])
      simp only [List.foldl_cons]
      have heqk := scan_token_eval_rEq (env := env) (m := m) hb (k := k) hk
      have heqk' : evalExpr env m (scan_token_rEq k) =
          .ok (.int (if decide (c.toNat = k) then 1 else 0)) := by
        rw [heqk]
        by_cases h : c.toNat = k <;> simp [h]
      have hstep : evalExpr env m (SExpr.lor start (scan_token_rEq k)) =
          .ok (.int (if (p || decide (c.toNat = k)) then 1 else 0)) := by
        have h := scan_token_lor_bool (p := p) (q := decide (c.toNat = k)) hs heqk'
        simpa using h
      rw [ih hstep hks]
      simp only [List.any_cons, Bool.or_assoc]
      rfl


/-! ## Condition evaluation -/

theorem scan_token_eval_cnd_true {env : Env} {m : Mem} {i n : Nat} {c : UInt8} {k : Nat}
    (hiE : env "i" = some (.int (i : Int))) (hnE : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) (hin : i < n)
    (hb : evalExpr env m scan_token_byte = .ok (.int (c.toNat : Int)))
    (hck : c.toNat = k) (hk : k < 2 ^ 31) :
    evalCond env m (scan_token_cnd k) = .ok true := by
  have hinB := scan_token_eval_inB (m := m) hiE hnE hi64 hn64
  rw [if_pos hin] at hinB
  have hbe := scan_token_eval_byteEq (m := m) hb hk
  rw [if_pos hck] at hbe
  have hl := scan_token_land_one_one (a := scan_token_inB) (b := scan_token_byteEq k) hinB hbe
  exact scan_token_evalCond_true hl

theorem scan_token_eval_cnd_false {env : Env} {m : Mem} {i n : Nat} {c : UInt8} {k : Nat}
    (hiE : env "i" = some (.int (i : Int))) (hnE : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64)
    (hb : evalExpr env m scan_token_byte = .ok (.int (c.toNat : Int)))
    (hck : c.toNat ≠ k) (hk : k < 2 ^ 31) :
    evalCond env m (scan_token_cnd k) = .ok false := by
  have hinB := scan_token_eval_inB (m := m) hiE hnE hi64 hn64
  have hbe := scan_token_eval_byteEq (m := m) hb hk
  rw [if_neg hck] at hbe
  by_cases hin : i < n
  · rw [if_pos hin] at hinB
    have hl := scan_token_land_one_zero (a := scan_token_inB) (b := scan_token_byteEq k) hinB hbe
    exact scan_token_evalCond_false hl
  · rw [if_neg hin] at hinB
    have hl := scan_token_land_zero (a := scan_token_inB) (b := scan_token_byteEq k) hinB
    exact scan_token_evalCond_false hl

theorem scan_token_cmp_le_pure (k c : Nat) (hk : k < 2 ^ 31) (hc : c < 256) :
    Val.compare .i32 .le (.int (k : Int)) (.int (c : Int)) =
      .ok (.int (if k ≤ c then 1 else 0)) := by
  have h := scan_number_compare_le_i32 (k : Int) (c : Int)
    (scan_string_i32 k hk) (scan_string_i32 c (by omega))
  rw [h]
  by_cases hle : k ≤ c
  · have hle' : ((k : Int) ≤ (c : Int)) := by omega
    rw [if_pos hle, if_pos hle']
  · have hle' : ¬ ((k : Int) ≤ (c : Int)) := by omega
    rw [if_neg hle, if_neg hle']

theorem scan_token_eval_le_int {env : Env} {m : Mem} {c : UInt8} {k : Nat}
    (hk : k < 2 ^ 31) (hb : evalExpr env m scan_token_byte = .ok (.int (c.toNat : Int))) :
    evalExpr env m (.cmp .le (.num k .int) scan_token_byte) =
      .ok (.int (if k ≤ c.toNat then 1 else 0)) := by
  have hc0 : 0 ≤ (c.toNat : Int) := Int.natCast_nonneg _
  have hc256 : (c.toNat : Int) < 256 := by have := c.toNat_lt; omega
  have hk0 : 0 ≤ (k : Int) := Int.natCast_nonneg _
  have hk31 : (k : Int) < 2147483648 := by omega
  have hconv : STy.usualConversion .int .u8 = some .int := by decide
  rw [Fragment.frag_evalExpr_cmp (a := .num k .int) (b := scan_token_byte) (tc := .int) hconv
    (scan_token_eval_num env m k .int) hb]
  simp only [scan_token_byte, scan_token_p, scan_token_i, SExpr.ty]
  have hcast1 : castVal .int .int (.int (k : Int)) = .ok (.int (k : Int)) :=
    scan_token_cast_int_int (k : Int) hk0 hk31
  have hcast2 : castVal .u8 .int (.int (c.toNat : Int)) = .ok (.int (c.toNat : Int)) :=
    scan_token_cast_u8_int (c.toNat : Int) hc0 hc256
  rw [hcast1, hcast2]
  dsimp only
  exact scan_token_cmp_le_pure k c.toNat hk (by omega)

theorem scan_token_cmp_le_byte_pure (c k : Nat) (hk : k < 2 ^ 31) (hc : c < 256) :
    Val.compare .i32 .le (.int (c : Int)) (.int (k : Int)) =
      .ok (.int (if c ≤ k then 1 else 0)) := by
  have h := scan_number_compare_le_i32 (c : Int) (k : Int)
    (scan_string_i32 c (by omega)) (scan_string_i32 k hk)
  rw [h]
  by_cases hle : c ≤ k
  · have hle' : ((c : Int) ≤ (k : Int)) := by omega
    rw [if_pos hle, if_pos hle']
  · have hle' : ¬ ((c : Int) ≤ (k : Int)) := by omega
    rw [if_neg hle, if_neg hle']

theorem scan_token_eval_le_byte {env : Env} {m : Mem} {c : UInt8} {k : Nat}
    (hk : k < 2 ^ 31) (hb : evalExpr env m scan_token_byte = .ok (.int (c.toNat : Int))) :
    evalExpr env m (.cmp .le scan_token_byte (.num k .int)) =
      .ok (.int (if c.toNat ≤ k then 1 else 0)) := by
  have hc0 : 0 ≤ (c.toNat : Int) := Int.natCast_nonneg _
  have hc256 : (c.toNat : Int) < 256 := by have := c.toNat_lt; omega
  have hk0 : 0 ≤ (k : Int) := Int.natCast_nonneg _
  have hk31 : (k : Int) < 2147483648 := by omega
  have hconv : STy.usualConversion .u8 .int = some .int := by decide
  rw [Fragment.frag_evalExpr_cmp (a := scan_token_byte) (b := .num k .int) (tc := .int) hconv hb
    (scan_token_eval_num env m k .int)]
  simp only [scan_token_byte, scan_token_p, scan_token_i, SExpr.ty]
  have hcast1 : castVal .u8 .int (.int (c.toNat : Int)) = .ok (.int (c.toNat : Int)) :=
    scan_token_cast_u8_int (c.toNat : Int) hc0 hc256
  have hcast2 : castVal .int .int (.int (k : Int)) = .ok (.int (k : Int)) :=
    scan_token_cast_int_int (k : Int) hk0 hk31
  rw [hcast1, hcast2]
  dsimp only
  exact scan_token_cmp_le_byte_pure c.toNat k hk (by omega)

theorem scan_token_eval_ne_zero {env : Env} {m : Mem} {e : Nat}
    (hrE : env "r" = some (.int (e : Int))) (he64 : e < 2 ^ 64) :
    evalExpr env m (.cmp .ne scan_token_r (.num 0 .int)) =
      .ok (.int (if e = 0 then 0 else 1)) := by
  have he0 : 0 ≤ (e : Int) := Int.natCast_nonneg _
  have hconv : STy.usualConversion .u64 .int = some .u64 := by decide
  rw [Fragment.frag_evalExpr_cmp (a := scan_token_r) (b := .num 0 .int) (tc := .u64) hconv
    (scan_token_eval_var hrE) (scan_token_eval_num env m 0 .int)]
  simp only [scan_token_r, SExpr.ty]
  have hcast0 : castVal .int .u64 (.int ((0 : Nat) : Int)) = .ok (.int (0 : Int)) := by
    simpa using scan_token_cast_int_u64 (0 : Int) (by decide) (by decide)
  rw [scan_token_cast_u64_u64 (e : Int) he0 (by omega), hcast0]
  simp only [Val.compare, cmpOpToVal]
  by_cases h : e = 0
  · have h' : ((e : Int) = (0 : Int)) := by rw [h]; rfl
    simp [h, h']
  · have h' : ¬ ((e : Int) = (0 : Int)) := fun hh => h (by omega)
    simp [h, h']

theorem scan_token_eval_rEqN {env : Env} {m : Mem} {e n : Nat}
    (hrE : env "r" = some (.int (e : Int))) (hnE : env "n" = some (.int (n : Int)))
    (he64 : e < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalExpr env m scan_token_rEqN = .ok (.int (if e = n then 1 else 0)) := by
  have he0 : 0 ≤ (e : Int) := Int.natCast_nonneg _
  have hn0 : 0 ≤ (n : Int) := Int.natCast_nonneg _
  have hconv : STy.usualConversion .u64 .u64 = some .u64 := by decide
  rw [show scan_token_rEqN = .cmp .eq scan_token_r scan_token_n from rfl]
  rw [Fragment.frag_evalExpr_cmp (a := scan_token_r) (b := scan_token_n) (tc := .u64) hconv
    (scan_token_eval_var hrE) (scan_token_eval_var hnE)]
  simp only [scan_token_r, scan_token_n, SExpr.ty]
  rw [scan_token_cast_u64_u64 (e : Int) he0 (by omega), scan_token_cast_u64_u64 (n : Int) hn0 (by omega)]
  simp only [Val.compare, cmpOpToVal]
  by_cases h : e = n
  · have h' : ((e : Int) = (n : Int)) := Int.ofNat_inj.mpr h
    simp [h, h']
  · have h' : ¬ ((e : Int) = (n : Int)) := fun hh => h (Int.ofNat_inj.mp hh)
    simp [h, h']

/-! ## Step runners -/

def scan_token_retStmt : SStmt := .ret (some scan_token_r)

theorem scan_token_iteFalse_run {env : Env} {m : Mem} {k : SCont} {c : SExpr}
    {t e : SStmt} (h : evalCond env m c = .ok false) :
    SRunN ⟨env, m, shippedProgram, .u64, .ite c t e, k⟩ 1
      (.step ⟨env, m, shippedProgram, .u64, e, k⟩) :=
  SRunN.step (SStep.iteFalse h) (SRunN.zero _)

theorem scan_token_iteTrue_run {env : Env} {m : Mem} {k : SCont} {c : SExpr}
    {t e : SStmt} (h : evalCond env m c = .ok true) :
    SRunN ⟨env, m, shippedProgram, .u64, .ite c t e, k⟩ 1
      (.step ⟨env, m, shippedProgram, .u64, t, k⟩) :=
  SRunN.step (SStep.iteTrue h) (SRunN.zero _)

theorem scan_token_assign_ret {env : Env} {m : Mem} {k : SCont} {x : String} {t : STy}
    {e : SExpr} {v v' : Val}
    (he : evalExpr env m e = .ok v) (hc : castVal e.ty t v = .ok v') :
    SRunN ⟨env, m, shippedProgram, .u64, .assign (.var x t) e,
        .seq scan_token_retStmt k⟩ 1
      (.step ⟨Env.update env x v', m, shippedProgram, .u64, scan_token_retStmt, k⟩) :=
  SRunN.step (SStep.assignLocal he hc SResume.seq) (SRunN.zero _)

theorem scan_token_skip_ret {env : Env} {m : Mem} {k : SCont} :
    SRunN ⟨env, m, shippedProgram, .u64, .skip, .seq scan_token_retStmt k⟩ 1
      (.step ⟨env, m, shippedProgram, .u64, scan_token_retStmt, k⟩) :=
  SRunN.step (SStep.skipStep SResume.seq) (SRunN.zero _)

theorem scan_token_append {s s' : SState} {n : Nat} (h : SRunN s n (.step s'))
    {n' : Nat} {o : SOutcome} (h' : SRunN s' n' o) : SRunN s (n + n') o :=
  sRunN_append h h'

/-! ## The if-chain prefix -/

theorem scan_token_skip1 {env : Env} {m : Mem} {K : SCont}
    (h : evalCond env m (scan_token_cnd 91) = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i1, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i2, K⟩) :=
  ⟨1, scan_token_iteFalse_run h⟩

theorem scan_token_skip2 {env : Env} {m : Mem} {K : SCont}
    (h : evalCond env m (scan_token_cnd 93) = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i2, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i3, K⟩) :=
  ⟨1, scan_token_iteFalse_run h⟩

theorem scan_token_skip3 {env : Env} {m : Mem} {K : SCont}
    (h : evalCond env m (scan_token_cnd 123) = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i3, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i4, K⟩) :=
  ⟨1, scan_token_iteFalse_run h⟩

theorem scan_token_skip4 {env : Env} {m : Mem} {K : SCont}
    (h : evalCond env m (scan_token_cnd 125) = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i4, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i5, K⟩) :=
  ⟨1, scan_token_iteFalse_run h⟩

theorem scan_token_skip5 {env : Env} {m : Mem} {K : SCont}
    (h : evalCond env m (scan_token_cnd 44) = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i5, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i6, K⟩) :=
  ⟨1, scan_token_iteFalse_run h⟩

theorem scan_token_skip6 {env : Env} {m : Mem} {K : SCont}
    (h : evalCond env m (scan_token_cnd 58) = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i6, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i7, K⟩) :=
  ⟨1, scan_token_iteFalse_run h⟩

theorem scan_token_skip7 {env : Env} {m : Mem} {K : SCont}
    (h : evalCond env m (scan_token_cnd 34) = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i7, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i8, K⟩) :=
  ⟨1, scan_token_iteFalse_run h⟩

theorem scan_token_skip8 {env : Env} {m : Mem} {K : SCont}
    (h : evalCond env m scan_token_cndLit = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i8, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i9, K⟩) :=
  ⟨1, scan_token_iteFalse_run h⟩

/-! ## Arithmetic at the source types -/

theorem scan_token_eval_add_u64 {env : Env} {m : Mem} {a b : SExpr} {wa wb w : Int}
    (ha : evalExpr env m a = .ok (.int wa)) (hb : evalExpr env m b = .ok (.int wb))
    (hca : castVal a.ty .u64 (.int wa) = .ok (.int wa))
    (hcb : castVal b.ty .u64 (.int wb) = .ok (.int wb))
    (h : Val.arith .u64 .add (.int wa) (.int wb) = .ok (.int w)) :
    evalExpr env m (.arith .add a b .u64) = .ok (.int w) := by
  rw [Fragment.frag_evalExpr_arith ha hb]
  simp only [hca, hcb]
  exact h

theorem scan_token_eval_mul_u64 {env : Env} {m : Mem} {a b : SExpr} {wa wb w : Int}
    (ha : evalExpr env m a = .ok (.int wa)) (hb : evalExpr env m b = .ok (.int wb))
    (hca : castVal a.ty .u64 (.int wa) = .ok (.int wa))
    (hcb : castVal b.ty .u64 (.int wb) = .ok (.int wb))
    (h : Val.arith .u64 .mul (.int wa) (.int wb) = .ok (.int w)) :
    evalExpr env m (.arith .mul a b .u64) = .ok (.int w) := by
  rw [Fragment.frag_evalExpr_arith ha hb]
  simp only [hca, hcb]
  exact h

theorem scan_token_eval_add_i32 {env : Env} {m : Mem} {a b : SExpr} {wa wb w : Int}
    (ha : evalExpr env m a = .ok (.int wa)) (hb : evalExpr env m b = .ok (.int wb))
    (hca : castVal a.ty .int (.int wa) = .ok (.int wa))
    (hcb : castVal b.ty .int (.int wb) = .ok (.int wb))
    (h : Val.arith .i32 .add (.int wa) (.int wb) = .ok (.int w)) :
    evalExpr env m (.arith .add a b .int) = .ok (.int w) := by
  rw [Fragment.frag_evalExpr_arith ha hb]
  simp only [hca, hcb]
  exact h

theorem scan_token_eval_mul_i32 {env : Env} {m : Mem} {a b : SExpr} {wa wb w : Int}
    (ha : evalExpr env m a = .ok (.int wa)) (hb : evalExpr env m b = .ok (.int wb))
    (hca : castVal a.ty .int (.int wa) = .ok (.int wa))
    (hcb : castVal b.ty .int (.int wb) = .ok (.int wb))
    (h : Val.arith .i32 .mul (.int wa) (.int wb) = .ok (.int w)) :
    evalExpr env m (.arith .mul a b .int) = .ok (.int w) := by
  rw [Fragment.frag_evalExpr_arith ha hb]
  simp only [hca, hcb]
  exact h
/-! ## Bounds from the byte assertion -/

theorem scan_token_cell_block_at {m : Mem} {b : Block} {o : Offset} {i : Nat} {bs : Bytes}
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m) (hi : i < bs.length) :
    ∃ blk : Alloc, m.blocks b = some blk ∧ o + i < blk.size := by
  have hc := hbytes i hi
  obtain ⟨blk, hb, hs⟩ := jsonLexAux_cell_bounds hc
  exact ⟨blk, hb, hs⟩

theorem scan_token_bytes_block_bound {m : Mem} {b : Block} {o : Offset} {bs : Bytes}
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m) (hpos : 0 < bs.length) :
    ∃ blk : Alloc, m.blocks b = some blk ∧ o + bs.length ≤ blk.size := by
  obtain ⟨blk, hb, hs⟩ := scan_token_cell_block_at hbytes (i := bs.length - 1) (by omega)
  have hlen : bs.length = (bs.length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  refine ⟨blk, hb, ?_⟩
  rw [hlen, ← Nat.add_assoc]
  exact Nat.succ_le_of_lt hs

theorem scan_token_bytes_inBounds {m : Mem} {b : Block} {o : Offset} {bs : Bytes}
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m) (hpos : 0 < bs.length) :
    m.inBounds b o bs.length = true := by
  obtain ⟨blk, hb, hs⟩ := scan_token_bytes_block_bound hbytes hpos
  simp only [Mem.inBounds, hb]
  exact decide_eq_true hs

/-! ## Arithmetic expressions -/

theorem scan_token_eval_plus1 {env : Env} {m : Mem} {i : Nat}
    (hiE : env "i" = some (.int (i : Int))) (hi : i + 1 < 2 ^ 64) :
    evalExpr env m scan_token_plus1 = .ok (.int ((i + 1 : Nat) : Int)) := by
  have h0 : (0 : Int) ≤ (i : Int) := Int.natCast_nonneg _
  have h1 : 0 ≤ (1 : Int) := by decide
  have h2 : (i : Int) < 2 ^ 64 := by omega
  rw [show scan_token_plus1 = .arith .add scan_token_i (.num 1 .int) .u64 from rfl]
  exact scan_token_eval_add_u64 (a := scan_token_i) (b := .num 1 .int) (wa := (i : Int)) (wb := 1)
    (scan_token_eval_var hiE) (scan_token_eval_num env m 1 .int)
    (scan_token_cast_u64_u64 (i : Int) h0 h2)
    (scan_token_cast_int_u64 1 (by decide) (by decide))
    (by
      have := scanTokenAux_val_add_nat i 1 (by omega) (by decide) (by omega)
      rw [show ((i + 1 : Nat) : Int) = ((i : Int) + 1) by omega]
      exact this)

theorem scan_token_eval_bracket {env : Env} {m : Mem} {i : Nat}
    (hiE : env "i" = some (.int (i : Int))) (hi : i + 1 < 2 ^ 64)
    (hm : (i + 1) * 16 < 2 ^ 64) :
    evalExpr env m scan_token_bracket = .ok (.int ((i + 1) * 16 : Nat)) := by
  have hp := scan_token_eval_plus1 (m := m) hiE hi
  have h0 : (0 : Int) ≤ ((i + 1 : Nat) : Int) := Int.natCast_nonneg _
  have h2 : ((i + 1 : Nat) : Int) < 2 ^ 64 := by omega
  rw [show scan_token_bracket = .arith .mul scan_token_plus1 (.num 16 .int) .u64 from rfl]
  exact scan_token_eval_mul_u64 (a := scan_token_plus1) (b := .num 16 .int)
    (wa := ((i + 1 : Nat) : Int)) (wb := 16) hp (scan_token_eval_num env m 16 .int)
    (scan_token_cast_u64_u64 ((i + 1 : Nat) : Int) h0 h2)
    (scan_token_cast_int_u64 16 (by decide) (by decide))
    (scanTokenAux_val_mul_nat (i + 1) 16 (by omega) (by decide) hm)

theorem scan_token_eval_tag {env : Env} {m : Mem} {i : Nat} {t : Nat}
    (hiE : env "i" = some (.int (i : Int))) (hi : i + 1 < 2 ^ 64)
    (hm : (i + 1) * 16 < 2 ^ 64) (ht : (i + 1) * 16 + t < 2 ^ 64) (ht31 : t < 2 ^ 31) :
    evalExpr env m (scan_token_tag t) = .ok (.int ((i + 1) * 16 + t : Nat)) := by
  have hb := scan_token_eval_bracket (m := m) hiE hi hm
  have h0 : (0 : Int) ≤ ((i + 1) * 16 : Nat) := Int.natCast_nonneg _
  have h2 : (((i + 1) * 16 : Nat) : Int) < 2 ^ 64 := by omega
  rw [show scan_token_tag t = .arith .add scan_token_bracket (.num t .int) .u64 from rfl]
  exact scan_token_eval_add_u64 (a := scan_token_bracket) (b := .num t .int)
    (wa := (((i + 1) * 16 : Nat) : Int)) (wb := (t : Int)) hb
    (scan_token_eval_num env m t .int)
    (scan_token_cast_u64_u64 (((i + 1) * 16 : Nat) : Int) h0 h2)
    (scan_token_cast_int_u64 (t : Int) (Int.natCast_nonneg _) (by omega))
    (scanTokenAux_val_add_nat ((i + 1) * 16) t (by omega) (by omega) ht)

theorem scan_token_eval_r16 {env : Env} {m : Mem} {e : Nat}
    (hrE : env "r" = some (.int (e : Int))) (he : e * 16 < 2 ^ 64) :
    evalExpr env m scan_token_r16 = .ok (.int (e * 16 : Nat)) := by
  have h0 : (0 : Int) ≤ (e : Int) := Int.natCast_nonneg _
  have h2 : (e : Int) < 2 ^ 64 := by omega
  rw [show scan_token_r16 = .arith .mul scan_token_r (.num 16 .int) .u64 from rfl]
  exact scan_token_eval_mul_u64 (a := scan_token_r) (b := .num 16 .int) (wa := (e : Int)) (wb := 16)
    (scan_token_eval_var hrE) (scan_token_eval_num env m 16 .int)
    (scan_token_cast_u64_u64 (e : Int) h0 h2)
    (scan_token_cast_int_u64 16 (by decide) (by decide))
    (scanTokenAux_val_mul_nat e 16 (by omega) (by decide) he)

theorem scan_token_eval_rAdd {env : Env} {m : Mem} {e : Nat} {t : Nat}
    (hrE : env "r" = some (.int (e : Int))) (he : e * 16 < 2 ^ 64)
    (ht : e * 16 + t < 2 ^ 64) (ht31 : t < 2 ^ 31) :
    evalExpr env m (scan_token_rAdd t) = .ok (.int (e * 16 + t : Nat)) := by
  have hb := scan_token_eval_r16 (m := m) hrE he
  have h0 : (0 : Int) ≤ ((e * 16 : Nat) : Int) := Int.natCast_nonneg _
  have h2 : (((e * 16 : Nat) : Int)) < 2 ^ 64 := by omega
  rw [show scan_token_rAdd t = .arith .add scan_token_r16 (.num t .int) .u64 from rfl]
  exact scan_token_eval_add_u64 (a := scan_token_r16) (b := .num t .int)
    (wa := (((e * 16 : Nat) : Int))) (wb := (t : Int)) hb
    (scan_token_eval_num env m t .int)
    (scan_token_cast_u64_u64 (((e * 16 : Nat) : Int)) h0 h2)
    (scan_token_cast_int_u64 (t : Int) (Int.natCast_nonneg _) (by omega))
    (scanTokenAux_val_add_nat (e * 16) t (by omega) (by omega) ht)

/-! ## Words -/

theorem scan_token_word_openBracket {bs : Bytes} {i : Nat}
    (h : tokenAt bs i = some ⟨.openBracket, i, i + 1⟩) :
    scanTokenWord bs i = (i + 1) * 16 := by
  rw [jsonLexAux_scanTokenWord_some h]
  simp [kindTag]

theorem scan_token_word_closeBracket {bs : Bytes} {i : Nat}
    (h : tokenAt bs i = some ⟨.closeBracket, i, i + 1⟩) :
    scanTokenWord bs i = (i + 1) * 16 + 1 := by
  rw [jsonLexAux_scanTokenWord_some h]
  simp [kindTag]

theorem scan_token_word_openBrace {bs : Bytes} {i : Nat}
    (h : tokenAt bs i = some ⟨.openBrace, i, i + 1⟩) :
    scanTokenWord bs i = (i + 1) * 16 + 2 := by
  rw [jsonLexAux_scanTokenWord_some h]
  simp [kindTag]

theorem scan_token_word_closeBrace {bs : Bytes} {i : Nat}
    (h : tokenAt bs i = some ⟨.closeBrace, i, i + 1⟩) :
    scanTokenWord bs i = (i + 1) * 16 + 3 := by
  rw [jsonLexAux_scanTokenWord_some h]
  simp [kindTag]

theorem scan_token_word_comma {bs : Bytes} {i : Nat}
    (h : tokenAt bs i = some ⟨.comma, i, i + 1⟩) :
    scanTokenWord bs i = (i + 1) * 16 + 4 := by
  rw [jsonLexAux_scanTokenWord_some h]
  simp [kindTag]

theorem scan_token_word_colon {bs : Bytes} {i : Nat}
    (h : tokenAt bs i = some ⟨.colon, i, i + 1⟩) :
    scanTokenWord bs i = (i + 1) * 16 + 5 := by
  rw [jsonLexAux_scanTokenWord_some h]
  simp [kindTag]

/-! ## Assignment arm -/

theorem scan_token_arm_assign {env : Env} {m : Mem} {k : SCont} {c e : SExpr} {e' : SStmt}
    {w : Nat}
    (hcond : evalCond env m c = .ok true)
    (he : evalExpr env m e = .ok (.int (w : Int)))
    (hc : castVal e.ty .u64 (.int (w : Int)) = .ok (.int (w : Int))) :
    SRunN ⟨env, m, shippedProgram, .u64, .ite c (.assign (.var "r" .u64) e) e',
        .seq scan_token_retStmt k⟩ 2
      (.step ⟨Env.update env "r" (.int (w : Int)), m, shippedProgram, .u64,
        scan_token_retStmt, k⟩) := by
  refine SRunN.step (SStep.iteTrue hcond) ?_
  exact scan_token_assign_ret he hc

/-! ## Cumulative skip lemmas -/

theorem scan_token_skip_to2 {env : Env} {m : Mem} {K : SCont}
    (h1 : evalCond env m (scan_token_cnd 91) = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i1, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i2, K⟩) := scan_token_skip1 h1

theorem scan_token_skip_to3 {env : Env} {m : Mem} {K : SCont}
    (h1 : evalCond env m (scan_token_cnd 91) = .ok false)
    (h2 : evalCond env m (scan_token_cnd 93) = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i1, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i3, K⟩) := by
  obtain ⟨n1, hr1⟩ := scan_token_skip_to2 (K := K) h1
  obtain ⟨n2, hr2⟩ := scan_token_skip2 (K := K) h2
  exact ⟨n1 + n2, sRunN_append hr1 hr2⟩

theorem scan_token_skip_to4 {env : Env} {m : Mem} {K : SCont}
    (h1 : evalCond env m (scan_token_cnd 91) = .ok false)
    (h2 : evalCond env m (scan_token_cnd 93) = .ok false)
    (h3 : evalCond env m (scan_token_cnd 123) = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i1, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i4, K⟩) := by
  obtain ⟨n1, hr1⟩ := scan_token_skip_to3 (K := K) h1 h2
  obtain ⟨n2, hr2⟩ := scan_token_skip3 (K := K) h3
  exact ⟨n1 + n2, sRunN_append hr1 hr2⟩

theorem scan_token_skip_to5 {env : Env} {m : Mem} {K : SCont}
    (h1 : evalCond env m (scan_token_cnd 91) = .ok false)
    (h2 : evalCond env m (scan_token_cnd 93) = .ok false)
    (h3 : evalCond env m (scan_token_cnd 123) = .ok false)
    (h4 : evalCond env m (scan_token_cnd 125) = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i1, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i5, K⟩) := by
  obtain ⟨n1, hr1⟩ := scan_token_skip_to4 (K := K) h1 h2 h3
  obtain ⟨n2, hr2⟩ := scan_token_skip4 (K := K) h4
  exact ⟨n1 + n2, sRunN_append hr1 hr2⟩

theorem scan_token_skip_to6 {env : Env} {m : Mem} {K : SCont}
    (h1 : evalCond env m (scan_token_cnd 91) = .ok false)
    (h2 : evalCond env m (scan_token_cnd 93) = .ok false)
    (h3 : evalCond env m (scan_token_cnd 123) = .ok false)
    (h4 : evalCond env m (scan_token_cnd 125) = .ok false)
    (h5 : evalCond env m (scan_token_cnd 44) = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i1, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i6, K⟩) := by
  obtain ⟨n1, hr1⟩ := scan_token_skip_to5 (K := K) h1 h2 h3 h4
  obtain ⟨n2, hr2⟩ := scan_token_skip5 (K := K) h5
  exact ⟨n1 + n2, sRunN_append hr1 hr2⟩

theorem scan_token_skip_to7 {env : Env} {m : Mem} {K : SCont}
    (h1 : evalCond env m (scan_token_cnd 91) = .ok false)
    (h2 : evalCond env m (scan_token_cnd 93) = .ok false)
    (h3 : evalCond env m (scan_token_cnd 123) = .ok false)
    (h4 : evalCond env m (scan_token_cnd 125) = .ok false)
    (h5 : evalCond env m (scan_token_cnd 44) = .ok false)
    (h6 : evalCond env m (scan_token_cnd 58) = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i1, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i7, K⟩) := by
  obtain ⟨n1, hr1⟩ := scan_token_skip_to6 (K := K) h1 h2 h3 h4 h5
  obtain ⟨n2, hr2⟩ := scan_token_skip6 (K := K) h6
  exact ⟨n1 + n2, sRunN_append hr1 hr2⟩

theorem scan_token_skip_to8 {env : Env} {m : Mem} {K : SCont}
    (h1 : evalCond env m (scan_token_cnd 91) = .ok false)
    (h2 : evalCond env m (scan_token_cnd 93) = .ok false)
    (h3 : evalCond env m (scan_token_cnd 123) = .ok false)
    (h4 : evalCond env m (scan_token_cnd 125) = .ok false)
    (h5 : evalCond env m (scan_token_cnd 44) = .ok false)
    (h6 : evalCond env m (scan_token_cnd 58) = .ok false)
    (h7 : evalCond env m (scan_token_cnd 34) = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i1, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i8, K⟩) := by
  obtain ⟨n1, hr1⟩ := scan_token_skip_to7 (K := K) h1 h2 h3 h4 h5 h6
  obtain ⟨n2, hr2⟩ := scan_token_skip7 (K := K) h7
  exact ⟨n1 + n2, sRunN_append hr1 hr2⟩

theorem scan_token_skip_to9 {env : Env} {m : Mem} {K : SCont}
    (h1 : evalCond env m (scan_token_cnd 91) = .ok false)
    (h2 : evalCond env m (scan_token_cnd 93) = .ok false)
    (h3 : evalCond env m (scan_token_cnd 123) = .ok false)
    (h4 : evalCond env m (scan_token_cnd 125) = .ok false)
    (h5 : evalCond env m (scan_token_cnd 44) = .ok false)
    (h6 : evalCond env m (scan_token_cnd 58) = .ok false)
    (h7 : evalCond env m (scan_token_cnd 34) = .ok false)
    (h8 : evalCond env m scan_token_cndLit = .ok false) :
    ∃ n, SRunN ⟨env, m, shippedProgram, .u64, scan_token_i1, K⟩ n
      (.step ⟨env, m, shippedProgram, .u64, scan_token_i9, K⟩) := by
  obtain ⟨n1, hr1⟩ := scan_token_skip_to8 (K := K) h1 h2 h3 h4 h5 h6 h7
  obtain ⟨n2, hr2⟩ := scan_token_skip8 (K := K) h8
  exact ⟨n1 + n2, sRunN_append hr1 hr2⟩

/-! ## The post-declaration environment -/

def scan_token_envU (b o i n : Nat) : Env := Env.update (scan_token_env b o i n) "r" (.int 0)

theorem scan_token_envU_p (b o i n : Nat) : scan_token_envU b o i n "p" = some (.ptr b o) :=
  scan_token_env_upd_p b o i n 0
theorem scan_token_envU_i (b o i n : Nat) : scan_token_envU b o i n "i" = some (.int (i : Int)) :=
  scan_token_env_upd_i b o i n 0
theorem scan_token_envU_n (b o i n : Nat) : scan_token_envU b o i n "n" = some (.int (n : Int)) :=
  scan_token_env_upd_n b o i n 0
theorem scan_token_envU_r (b o i n : Nat) : scan_token_envU b o i n "r" = some (.int 0) :=
  scan_token_env_upd_r b o i n 0

theorem scan_token_envU_upd_r (b o i n j : Nat) :
    ((scan_token_envU b o i n).update "r" (.int (j : Int))) "r" = some (.int (j : Int)) := by
  simp [Env.update]

theorem scan_token_bounds {i n : Nat} (hi : i < n) (h8 : n < 2 ^ 30) :
    i + 1 < 2 ^ 64 ∧ (i + 1) * 16 < 2 ^ 64 ∧ n < 2 ^ 64 ∧ n + 6 < 2 ^ 64 ∧
      i < 2 ^ 64 := by
  have h1 : i + 1 < 2 ^ 30 := by omega
  have h2 : (i + 1) * 16 < 2 ^ 34 := by
    have h := Nat.mul_lt_mul_of_pos_right h1 (by decide : 0 < 16)
    have he : (2 : Nat) ^ 30 * 16 = 2 ^ 34 := by decide
    omega
  have h3 : n < 2 ^ 31 := by omega
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem scan_token_condF {env : Env} {m : Mem} {i n : Nat} {c : UInt8} {k : Nat}
    (hiE : env "i" = some (.int (i : Int))) (hnE : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64)
    (hb : evalExpr env m scan_token_byte = .ok (.int (c.toNat : Int))) (hck : c.toNat ≠ k)
    (hk : k < 2 ^ 31) :
    evalCond env m (scan_token_cnd k) = .ok false :=
  scan_token_eval_cnd_false hiE hnE hi64 hn64 hb hck hk

theorem scan_token_condT {env : Env} {m : Mem} {i n : Nat} {c : UInt8} {k : Nat}
    (hiE : env "i" = some (.int (i : Int))) (hnE : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) (hin : i < n)
    (hb : evalExpr env m scan_token_byte = .ok (.int (c.toNat : Int))) (hck : c.toNat = k)
    (hk : k < 2 ^ 31) :
    evalCond env m (scan_token_cnd k) = .ok true :=
  scan_token_eval_cnd_true hiE hnE hi64 hn64 hin hb hck hk

/-! ## The number branch's `tokenAt` -/

theorem scan_token_tokenAt_number {bs : Bytes} {i : Nat} {c : UInt8}
    (hget : bs.get? i = some c)
    (hbound : c.toNat = 45 ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) :
    tokenAt bs i =
      (if RfcNumber (runOf bs i) then some ⟨.number, i, scalarEnd bs i⟩ else none) := by
  have hne : ∀ k : UInt8, k.toNat ≠ 45 → (k.toNat < 48 ∨ 57 < k.toNat) → c ≠ k := by
    intro k hk45 hkout heq
    have hb' := hbound
    rw [heq] at hb'
    rcases hb' with h | ⟨h1, h2⟩
    · exact hk45 h
    · rcases hkout with h3 | h3 <;> omega
  have hspec : c ≠ 0x5B ∧ c ≠ 0x5D ∧ c ≠ 0x7B ∧ c ≠ 0x7D ∧ c ≠ 0x2C ∧
      c ≠ 0x3A ∧ c ≠ 0x22 ∧ c ≠ 0x74 ∧ c ≠ 0x66 ∧ c ≠ 0x6E :=
    ⟨hne 0x5B (by decide) (by decide), hne 0x5D (by decide) (by decide),
     hne 0x7B (by decide) (by decide), hne 0x7D (by decide) (by decide),
     hne 0x2C (by decide) (by decide), hne 0x3A (by decide) (by decide),
     hne 0x22 (by decide) (by decide), hne 0x74 (by decide) (by decide),
     hne 0x66 (by decide) (by decide), hne 0x6E (by decide) (by decide)⟩
  have hnum : (c == 0x2D || isDigitByte c) = true := by
    rcases hbound with h | ⟨h1, h2⟩
    · have hbeq : (c == 0x2D) = true := by
        rw [beq_iff_eq, ← UInt8.toNat_inj, h]
        decide
      simp [hbeq]
    · have hbeq : isDigitByte c = true := by
        unfold isDigitByte
        rw [decide_eq_true_eq]
        exact ⟨h1, h2⟩
      simp [hbeq]
  have hb1 : (c == 0x5B) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.1 (beq_iff_eq.mp hh))
  have hb2 : (c == 0x5D) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.1 (beq_iff_eq.mp hh))
  have hb3 : (c == 0x7B) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.2.1 (beq_iff_eq.mp hh))
  have hb4 : (c == 0x7D) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.2.2.1 (beq_iff_eq.mp hh))
  have hb5 : (c == 0x2C) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.2.2.2.1 (beq_iff_eq.mp hh))
  have hb6 : (c == 0x3A) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.2.2.2.2.1 (beq_iff_eq.mp hh))
  have hb7 : isQuoteB c = false := by
    show (c == 0x22) = false
    exact Bool.eq_false_iff.mpr (fun hh => hspec.2.2.2.2.2.2.1 (beq_iff_eq.mp hh))
  have hb8 : (c == 0x74) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.2.2.2.2.2.2.1 (beq_iff_eq.mp hh))
  have hb9 : (c == 0x66) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.2.2.2.2.2.2.2.1 (beq_iff_eq.mp hh))
  have hb10 : (c == 0x6E) = false :=
    Bool.eq_false_iff.mpr (fun hh => hspec.2.2.2.2.2.2.2.2.2 (beq_iff_eq.mp hh))
  simp [tokenAt, hget, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hnum]

/-! ## The punctuation arms -/

theorem scan_token_arm_91 {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m) (hget : bs.get? i = some 0x5B) :
    ∃ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1, .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) ∧
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  obtain ⟨hi1, hm16, -, -, -⟩ := scan_token_bounds hi h8
  have hp := scan_token_envU_p b o i n
  have hiE := scan_token_envU_i b o i n
  have hnE := scan_token_envU_n b o i n
  have hcell : m.cell? b (o + i) = some (.byte 0x5B) := by
    have := scanTokenAux_bytes_get? hbytes (by omega) hget
    simpa using this
  have hbE := scan_token_eval_byte (m := m) hp hiE hi64
    (scan_token_cell_block_at hbytes (i := i) (by omega)) hcell
  have hcond := scan_token_condT hiE hnE hi64 hn64 hi hbE (by decide : (0x5B : UInt8).toNat = 91) (by decide)
  have hval := scan_token_eval_bracket (m := m) hiE hi1 hm16
  have hcast : castVal scan_token_bracket.ty .u64 (.int (((i + 1) * 16 : Nat) : Int)) =
      .ok (.int (((i + 1) * 16 : Nat) : Int)) :=
    scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
  refine ⟨2, Env.update (scan_token_envU b o i n) "r" (.int (((i + 1) * 16 : Nat) : Int)), ?_, ?_⟩
  · exact scan_token_arm_assign hcond hval hcast
  · simp only [scan_token_r, evalExpr, scan_token_envU_upd_r]
    rw [scan_token_word_openBracket (scanTokenAux_tokenAt_openBracket hget rfl)]

theorem scan_token_arm_93 {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m) (hget : bs.get? i = some 0x5D) :
    ∃ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1, .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) ∧
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  obtain ⟨hi1, hm16, -, -, -⟩ := scan_token_bounds hi h8
  have hp := scan_token_envU_p b o i n
  have hiE := scan_token_envU_i b o i n
  have hnE := scan_token_envU_n b o i n
  have hcell : m.cell? b (o + i) = some (.byte 0x5D) := by
    have := scanTokenAux_bytes_get? hbytes (by omega) hget
    simpa using this
  have hbE := scan_token_eval_byte (m := m) hp hiE hi64
    (scan_token_cell_block_at hbytes (i := i) (by omega)) hcell
  have hf1 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x5D : UInt8).toNat ≠ 91) (by decide)
  obtain ⟨ns, hs⟩ := scan_token_skip_to2 (K := .seq scan_token_retStmt k) hf1
  have hcond := scan_token_condT hiE hnE hi64 hn64 hi hbE (by decide : (0x5D : UInt8).toNat = 93) (by decide)
  have hval := scan_token_eval_tag (m := m) (t := 1) hiE hi1 hm16 (by omega) (by decide)
  have hcast : castVal (scan_token_tag 1).ty .u64 (.int (((i + 1) * 16 + 1 : Nat) : Int)) =
      .ok (.int (((i + 1) * 16 + 1 : Nat) : Int)) :=
    scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
  have harm := scan_token_arm_assign (k := k) (e' := scan_token_i3) hcond hval hcast
  refine ⟨ns + 2, Env.update (scan_token_envU b o i n) "r" (.int (((i + 1) * 16 + 1 : Nat) : Int)),
    ?_, ?_⟩
  · exact sRunN_append hs harm
  · simp only [scan_token_r, evalExpr, scan_token_envU_upd_r]
    rw [scan_token_word_closeBracket (scanTokenAux_tokenAt_closeBracket hget rfl)]

theorem scan_token_arm_123 {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m) (hget : bs.get? i = some 0x7B) :
    ∃ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1, .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) ∧
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  obtain ⟨hi1, hm16, -, -, -⟩ := scan_token_bounds hi h8
  have hp := scan_token_envU_p b o i n
  have hiE := scan_token_envU_i b o i n
  have hnE := scan_token_envU_n b o i n
  have hcell : m.cell? b (o + i) = some (.byte 0x7B) := by
    have := scanTokenAux_bytes_get? hbytes (by omega) hget
    simpa using this
  have hbE := scan_token_eval_byte (m := m) hp hiE hi64
    (scan_token_cell_block_at hbytes (i := i) (by omega)) hcell
  have hf1 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x7B : UInt8).toNat ≠ 91) (by decide)
  have hf2 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x7B : UInt8).toNat ≠ 93) (by decide)
  obtain ⟨ns, hs⟩ := scan_token_skip_to3 (K := .seq scan_token_retStmt k) hf1 hf2
  have hcond := scan_token_condT hiE hnE hi64 hn64 hi hbE (by decide : (0x7B : UInt8).toNat = 123) (by decide)
  have hval := scan_token_eval_tag (m := m) (t := 2) hiE hi1 hm16 (by omega) (by decide)
  have hcast : castVal (scan_token_tag 2).ty .u64 (.int (((i + 1) * 16 + 2 : Nat) : Int)) =
      .ok (.int (((i + 1) * 16 + 2 : Nat) : Int)) :=
    scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
  have harm := scan_token_arm_assign (k := k) (e' := scan_token_i4) hcond hval hcast
  refine ⟨ns + 2, Env.update (scan_token_envU b o i n) "r" (.int (((i + 1) * 16 + 2 : Nat) : Int)),
    ?_, ?_⟩
  · exact sRunN_append hs harm
  · simp only [scan_token_r, evalExpr, scan_token_envU_upd_r]
    rw [scan_token_word_openBrace (scanTokenAux_tokenAt_openBrace hget rfl)]

theorem scan_token_arm_125 {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m) (hget : bs.get? i = some 0x7D) :
    ∃ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1, .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) ∧
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  obtain ⟨hi1, hm16, -, -, -⟩ := scan_token_bounds hi h8
  have hp := scan_token_envU_p b o i n
  have hiE := scan_token_envU_i b o i n
  have hnE := scan_token_envU_n b o i n
  have hcell : m.cell? b (o + i) = some (.byte 0x7D) := by
    have := scanTokenAux_bytes_get? hbytes (by omega) hget
    simpa using this
  have hbE := scan_token_eval_byte (m := m) hp hiE hi64
    (scan_token_cell_block_at hbytes (i := i) (by omega)) hcell
  have hf1 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x7D : UInt8).toNat ≠ 91) (by decide)
  have hf2 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x7D : UInt8).toNat ≠ 93) (by decide)
  have hf3 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x7D : UInt8).toNat ≠ 123) (by decide)
  obtain ⟨ns, hs⟩ := scan_token_skip_to4 (K := .seq scan_token_retStmt k) hf1 hf2 hf3
  have hcond := scan_token_condT hiE hnE hi64 hn64 hi hbE (by decide : (0x7D : UInt8).toNat = 125) (by decide)
  have hval := scan_token_eval_tag (m := m) (t := 3) hiE hi1 hm16 (by omega) (by decide)
  have hcast : castVal (scan_token_tag 3).ty .u64 (.int (((i + 1) * 16 + 3 : Nat) : Int)) =
      .ok (.int (((i + 1) * 16 + 3 : Nat) : Int)) :=
    scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
  have harm := scan_token_arm_assign (k := k) (e' := scan_token_i5) hcond hval hcast
  refine ⟨ns + 2, Env.update (scan_token_envU b o i n) "r" (.int (((i + 1) * 16 + 3 : Nat) : Int)),
    ?_, ?_⟩
  · exact sRunN_append hs harm
  · simp only [scan_token_r, evalExpr, scan_token_envU_upd_r]
    rw [scan_token_word_closeBrace (scanTokenAux_tokenAt_closeBrace hget rfl)]

theorem scan_token_arm_44 {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m) (hget : bs.get? i = some 0x2C) :
    ∃ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1, .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) ∧
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  obtain ⟨hi1, hm16, -, -, -⟩ := scan_token_bounds hi h8
  have hp := scan_token_envU_p b o i n
  have hiE := scan_token_envU_i b o i n
  have hnE := scan_token_envU_n b o i n
  have hcell : m.cell? b (o + i) = some (.byte 0x2C) := by
    have := scanTokenAux_bytes_get? hbytes (by omega) hget
    simpa using this
  have hbE := scan_token_eval_byte (m := m) hp hiE hi64
    (scan_token_cell_block_at hbytes (i := i) (by omega)) hcell
  have hf1 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x2C : UInt8).toNat ≠ 91) (by decide)
  have hf2 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x2C : UInt8).toNat ≠ 93) (by decide)
  have hf3 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x2C : UInt8).toNat ≠ 123) (by decide)
  have hf4 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x2C : UInt8).toNat ≠ 125) (by decide)
  obtain ⟨ns, hs⟩ := scan_token_skip_to5 (K := .seq scan_token_retStmt k) hf1 hf2 hf3 hf4
  have hcond := scan_token_condT hiE hnE hi64 hn64 hi hbE (by decide : (0x2C : UInt8).toNat = 44) (by decide)
  have hval := scan_token_eval_tag (m := m) (t := 4) hiE hi1 hm16 (by omega) (by decide)
  have hcast : castVal (scan_token_tag 4).ty .u64 (.int (((i + 1) * 16 + 4 : Nat) : Int)) =
      .ok (.int (((i + 1) * 16 + 4 : Nat) : Int)) :=
    scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
  have harm := scan_token_arm_assign (k := k) (e' := scan_token_i6) hcond hval hcast
  refine ⟨ns + 2, Env.update (scan_token_envU b o i n) "r" (.int (((i + 1) * 16 + 4 : Nat) : Int)),
    ?_, ?_⟩
  · exact sRunN_append hs harm
  · simp only [scan_token_r, evalExpr, scan_token_envU_upd_r]
    rw [scan_token_word_comma (scanTokenAux_tokenAt_comma hget rfl)]

theorem scan_token_arm_58 {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m) (hget : bs.get? i = some 0x3A) :
    ∃ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1, .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) ∧
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  obtain ⟨hi1, hm16, -, -, -⟩ := scan_token_bounds hi h8
  have hp := scan_token_envU_p b o i n
  have hiE := scan_token_envU_i b o i n
  have hnE := scan_token_envU_n b o i n
  have hcell : m.cell? b (o + i) = some (.byte 0x3A) := by
    have := scanTokenAux_bytes_get? hbytes (by omega) hget
    simpa using this
  have hbE := scan_token_eval_byte (m := m) hp hiE hi64
    (scan_token_cell_block_at hbytes (i := i) (by omega)) hcell
  have hf1 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x3A : UInt8).toNat ≠ 91) (by decide)
  have hf2 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x3A : UInt8).toNat ≠ 93) (by decide)
  have hf3 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x3A : UInt8).toNat ≠ 123) (by decide)
  have hf4 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x3A : UInt8).toNat ≠ 125) (by decide)
  have hf5 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x3A : UInt8).toNat ≠ 44) (by decide)
  obtain ⟨ns, hs⟩ := scan_token_skip_to6 (K := .seq scan_token_retStmt k) hf1 hf2 hf3 hf4 hf5
  have hcond := scan_token_condT hiE hnE hi64 hn64 hi hbE (by decide : (0x3A : UInt8).toNat = 58) (by decide)
  have hval := scan_token_eval_tag (m := m) (t := 5) hiE hi1 hm16 (by omega) (by decide)
  have hcast : castVal (scan_token_tag 5).ty .u64 (.int (((i + 1) * 16 + 5 : Nat) : Int)) =
      .ok (.int (((i + 1) * 16 + 5 : Nat) : Int)) :=
    scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
  have harm := scan_token_arm_assign (k := k) (e' := scan_token_i7) hcond hval hcast
  refine ⟨ns + 2, Env.update (scan_token_envU b o i n) "r" (.int (((i + 1) * 16 + 5 : Nat) : Int)),
    ?_, ?_⟩
  · exact sRunN_append hs harm
  · simp only [scan_token_r, evalExpr, scan_token_envU_upd_r]
    rw [scan_token_word_colon (scanTokenAux_tokenAt_colon hget rfl)]


/-! ## The delegating `scan_token` arms -/

open Sealean (Val Mem Block Offset Env Fault Chunk Alloc)
open Sealean.Json
open Sealean.Json.Walk
open Sealean.Examples
open Sealean.Contracts

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-- The three arguments of the delegating calls as `scan_token` evaluates them. -/
theorem scan_token_evalArgs_scan_string (env : Env) (m : Mem) (b o i n : Nat)
    (hp : env "p" = some (.ptr b o)) (hiE : env "i" = some (.int (i : Int)))
    (hnE : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalArgs env m scan_token_callArgs [.ptr .u8, .u64, .u64] =
      .ok [.ptr b o, .int (i : Int), .int (n : Int)] := by
  have hptr : castVal (.ptr .u8) (.ptr .u8) (.ptr b o) = .ok (.ptr b o) := rfl
  have hi' : castVal .u64 .u64 (.int (i : Int)) = .ok (.int (i : Int)) :=
    scan_token_cast_u64_u64 (i : Int) (Int.natCast_nonneg _) (by omega)
  have hn' : castVal .u64 .u64 (.int (n : Int)) = .ok (.int (n : Int)) :=
    scan_token_cast_u64_u64 (n : Int) (Int.natCast_nonneg _) (by omega)
  simp [scan_token_callArgs, evalArgs, evalExpr, SExpr.ty, scan_token_p, scan_token_i,
    scan_token_n, hp, hiE, hnE, hptr, hi', hn']

/-- The `scan_string` call's precondition from the recogniser's inputs. -/
theorem scan_token_scanPre_of {b o i n : Nat} {bs : Bytes} {m : Mem}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some 0x22) :
    scanPre bs [.ptr b o, .int (i : Int), .int (n : Int)] m := by
  have hpos : 0 < bs.length := by omega
  obtain ⟨blk, hblk, hsized⟩ := scan_token_bytes_block_bound hbytes hpos
  have hsized' : o + n ≤ blk.size := by
    rw [hlen]
    exact hsized
  exact ⟨b, o, i, n, rfl, hlen.symm, hi, by omega, by omega,
    ⟨blk, hblk, hsized'⟩, hbytes, hget⟩

/-- The string arm of `scan_token`: the delegating `scan_string` call followed by
the `if (r != 0) r = r * 16 + 10` tail. -/
theorem scan_token_arm_string {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some 0x22) :
    ∃ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1, .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) ∧
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hiLen : i < bs.length := by omega
  have hp := scan_token_envU_p b o i n
  have hiE := scan_token_envU_i b o i n
  have hnE := scan_token_envU_n b o i n
  have hcell : m.cell? b (o + i) = some (.byte 0x22) := by
    have := scanTokenAux_bytes_get? hbytes hiLen hget
    simpa using this
  have hbE := scan_token_eval_byte (m := m) hp hiE hi64
    (scan_token_cell_block_at hbytes hiLen) hcell
  have hf1 := scan_token_condF hiE hnE hi64 hn64 hbE
    (by decide : (0x22 : UInt8).toNat ≠ 91) (by decide)
  have hf2 := scan_token_condF hiE hnE hi64 hn64 hbE
    (by decide : (0x22 : UInt8).toNat ≠ 93) (by decide)
  have hf3 := scan_token_condF hiE hnE hi64 hn64 hbE
    (by decide : (0x22 : UInt8).toNat ≠ 123) (by decide)
  have hf4 := scan_token_condF hiE hnE hi64 hn64 hbE
    (by decide : (0x22 : UInt8).toNat ≠ 125) (by decide)
  have hf5 := scan_token_condF hiE hnE hi64 hn64 hbE
    (by decide : (0x22 : UInt8).toNat ≠ 44) (by decide)
  have hf6 := scan_token_condF hiE hnE hi64 hn64 hbE
    (by decide : (0x22 : UInt8).toNat ≠ 58) (by decide)
  obtain ⟨ns, hs⟩ := scan_token_skip_to7 (K := .seq scan_token_retStmt k) hf1 hf2 hf3 hf4 hf5 hf6
  have hcond := scan_token_condT hiE hnE hi64 hn64 hi hbE
    (by decide : (0x22 : UInt8).toNat = 34) (by decide)
  have htrue : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i7,
      .seq scan_token_retStmt k⟩ 1
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
        .seq (.call "scan_string" scan_token_callArgs (some ("r", .u64))) scan_token_strTail,
        .seq scan_token_retStmt k⟩) :=
    scan_token_iteTrue_run hcond
  have hseq : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
      .seq (.call "scan_string" scan_token_callArgs (some ("r", .u64))) scan_token_strTail,
      .seq scan_token_retStmt k⟩ 1
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
        .call "scan_string" scan_token_callArgs (some ("r", .u64)),
        .seq scan_token_strTail (.seq scan_token_retStmt k)⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  have hpre : scanPre bs [.ptr b o, .int (i : Int), .int (n : Int)] m :=
    scan_token_scanPre_of hi hlen h8 hbytes hget
  obtain ⟨f, v, m', hfn, hpost, hbody⟩ :=
    scan_string_run_universal bs [.ptr b o, .int (i : Int), .int (n : Int)] m
      (.frame (scan_token_envU b o i n) (some ("r", .u64)) .u64
        (.seq scan_token_strTail (.seq scan_token_retStmt k))) hpre
  have hparams : f.params = [("p", .ptr .u8), ("start", .u64), ("n", .u64)] := by
    have h : (shippedProgram.lookup "scan_string").map (fun g => g.params) =
        some [("p", .ptr .u8), ("start", .u64), ("n", .u64)] := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hretf : f.ret = .u64 := by
    have h : (shippedProgram.lookup "scan_string").map (fun g => g.ret) = some .u64 := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hargs : evalArgs (scan_token_envU b o i n) m scan_token_callArgs (f.params.map (·.2)) =
      .ok [.ptr b o, .int (i : Int), .int (n : Int)] := by
    rw [hparams]
    simpa using scan_token_evalArgs_scan_string (scan_token_envU b o i n) m b o i n hp hiE hnE hi64 hn64
  obtain ⟨_, hcases⟩ := scanTokenAux_scanPost_drop (start := i) hpost
  rcases hcases with ⟨kk, hscan, hv, hm'⟩ | ⟨hscan, hv, hm'⟩
  · -- a closing quote was found: the word is `(i + 1 + kk) * 16 + 10`
    subst hv
    subst m'
    have hspan : i + 1 + kk ≤ bs.length := scanTokenAux_scanAhead_bound hiLen hscan
    have he64 : i + 1 + kk < 2 ^ 64 := by omega
    have hne : i + 1 + kk ≠ 0 := by
      have := scanAhead_pos hscan
      omega
    have hneE := scan_token_eval_ne_zero
      (env := Env.update (scan_token_envU b o i n) "r" (.int ((i + 1 + kk : Nat) : Int)))
      (m := m) (e := i + 1 + kk) (by simp [Env.update]) he64
    have hneE' : evalExpr (Env.update (scan_token_envU b o i n) "r" (.int ((i + 1 + kk : Nat) : Int)))
        m (.cmp .ne scan_token_r (.num 0 .int)) = .ok (.int 1) := by
      simpa [hne] using hneE
    have hcondT := scan_token_evalCond_true hneE'
    have hrE : (Env.update (scan_token_envU b o i n) "r" (.int ((i + 1 + kk : Nat) : Int))) "r" =
        some (.int ((i + 1 + kk : Nat) : Int)) := by simp [Env.update]
    have he16 : (i + 1 + kk) * 16 < 2 ^ 64 := by omega
    have het : (i + 1 + kk) * 16 + 10 < 2 ^ 64 := by omega
    have hvalE := scan_token_eval_rAdd (m := m) (e := i + 1 + kk) (t := 10) hrE he16 het
      (by decide)
    have hcastA : castVal (scan_token_rAdd 10).ty .u64
        (.int (((i + 1 + kk) * 16 + 10 : Nat) : Int)) =
        .ok (.int (((i + 1 + kk) * 16 + 10 : Nat) : Int)) :=
      scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
    obtain ⟨nbody, e, envb, kw, hrunb, hpass, hev, hcastb⟩ := hbody
    have hfinalcast : castVal f.ret .u64 (.int ((i + 1 + kk : Nat) : Int)) =
        .ok (.int ((i + 1 + kk : Nat) : Int)) := by
      rw [hretf]
      exact scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
    obtain ⟨ncall, hcall⟩ := sStep_call_body_run_some
      (p := shippedProgram) (fname := "scan_string") (f := f)
      (argsText := scan_token_callArgs) (env := scan_token_envU b o i n) (m := m)
      (retTy := .u64) (x := "r") (t := .u64) (rest := scan_token_strTail)
      (k := .seq scan_token_retStmt k) (vs := [.ptr b o, .int (i : Int), .int (n : Int)])
      (n := nbody) (e := e) (env' := envb) (kw := kw)
      (v := .int ((i + 1 + kk : Nat) : Int)) (vRet := .int ((i + 1 + kk : Nat) : Int))
      (v' := .int ((i + 1 + kk : Nat) : Int)) (m' := m)
      hfn hargs hrunb hpass hev hcastb hfinalcast
    have htail := scan_token_arm_assign
      (env := Env.update (scan_token_envU b o i n) "r" (.int ((i + 1 + kk : Nat) : Int)))
      (m := m) (k := k) (c := .cmp .ne scan_token_r (.num 0 .int))
      (e := scan_token_rAdd 10) (e' := .skip) (w := (i + 1 + kk) * 16 + 10)
      hcondT hvalE hcastA
    have hword : scanTokenWord bs i = (i + 1 + kk) * 16 + 10 :=
      scanTokenAux_word_string (scanTokenAux_tokenAt_string_some hget rfl hscan hspan)
    have hrun := sRunN_append (sRunN_append (sRunN_append (sRunN_append hs htrue) hseq) hcall) htail
    have hval : evalExpr (Env.update (Env.update (scan_token_envU b o i n) "r"
        (.int ((i + 1 + kk : Nat) : Int))) "r" (.int (((i + 1 + kk) * 16 + 10 : Nat) : Int)))
        m scan_token_r = .ok (.int (((i + 1 + kk) * 16 + 10 : Nat) : Int)) := by
      simp [scan_token_r, evalExpr, Env.update]
    exact ⟨_, _, hrun, by rw [hword]; exact hval⟩
  · -- no closing quote: the tail is a skip and the word is `0`
    subst hv
    subst m'
    have hneE := scan_token_eval_ne_zero
      (env := Env.update (scan_token_envU b o i n) "r" (.int (0 : Int)))
      (m := m) (e := 0) (by simp [Env.update]) (by decide)
    have hneE' : evalExpr (Env.update (scan_token_envU b o i n) "r" (.int (0 : Int)))
        m (.cmp .ne scan_token_r (.num 0 .int)) = .ok (.int 0) := by
      simpa using hneE
    have hcondF := scan_token_evalCond_false hneE'
    have hfalse : SRunN ⟨Env.update (scan_token_envU b o i n) "r" (.int (0 : Int)), m,
        shippedProgram, .u64, scan_token_strTail, .seq scan_token_retStmt k⟩ 1
        (.step ⟨Env.update (scan_token_envU b o i n) "r" (.int (0 : Int)), m,
          shippedProgram, .u64, .skip, .seq scan_token_retStmt k⟩) :=
      scan_token_iteFalse_run hcondF
    have hskip := scan_token_skip_ret
      (env := Env.update (scan_token_envU b o i n) "r" (.int (0 : Int))) (m := m) (k := k)
    obtain ⟨nbody, e, envb, kw, hrunb, hpass, hev, hcastb⟩ := hbody
    have hfinalcast : castVal f.ret .u64 (.int (0 : Int)) = .ok (.int (0 : Int)) := by
      rw [hretf]
      exact scan_token_cast_u64_u64 _ (by decide) (by decide)
    obtain ⟨ncall, hcall⟩ := sStep_call_body_run_some
      (p := shippedProgram) (fname := "scan_string") (f := f)
      (argsText := scan_token_callArgs) (env := scan_token_envU b o i n) (m := m)
      (retTy := .u64) (x := "r") (t := .u64) (rest := scan_token_strTail)
      (k := .seq scan_token_retStmt k) (vs := [.ptr b o, .int (i : Int), .int (n : Int)])
      (n := nbody) (e := e) (env' := envb) (kw := kw)
      (v := .int 0) (vRet := .int 0) (v' := .int 0) (m' := m)
      hfn hargs hrunb hpass hev hcastb hfinalcast
    have hword : scanTokenWord bs i = 0 :=
      scanTokenAux_word_none (scanTokenAux_tokenAt_string_none hget rfl hscan)
    have hrun := sRunN_append (sRunN_append (sRunN_append (sRunN_append hs htrue) hseq) hcall)
      (sRunN_append hfalse hskip)
    have hval : evalExpr (Env.update (scan_token_envU b o i n) "r" (.int (0 : Int)))
        m scan_token_r = .ok (.int 0) := by
      simp [scan_token_r, evalExpr, Env.update]
    exact ⟨_, _, hrun, by rw [hword]; exact hval⟩

open Sealean (Val Mem Block Offset Env Fault Chunk Alloc)
open Sealean.Json
open Sealean.Json.Walk
open Sealean.Examples
open Sealean.Contracts

/-! ## Generic bridges -/

theorem scan_token_compare_lt_self (t : Ty) (x : Int) :
    Val.compare t .lt (.int x) (.int x) = .ok (.int 0) := by
  have h : ¬ (t.interpret x < t.interpret x) := by omega
  simp [Val.compare, h]

/-- The cursor test when the cursor and the length agree: still zero, without
any bound on the length. -/
theorem scan_token_eval_inB_eq {env : Env} {m : Mem} {i n : Nat}
    (hiE : env "i" = some (.int (i : Int))) (hnE : env "n" = some (.int (n : Int)))
    (heq : i = n) :
    evalExpr env m scan_token_inB = .ok (.int 0) := by
  have hni : (n : Int) = (i : Int) := by omega
  rw [show scan_token_inB = .cmp .lt (.var "i" .u64) (.var "n" .u64) from rfl]
  rw [show evalExpr env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) =
      (match evalExpr env m (.var "i" .u64) with
        | .error f => .error f
        | .ok va => match evalExpr env m (.var "n" .u64) with
          | .error f => .error f
          | .ok vb => match castVal .u64 .u64 va, castVal .u64 .u64 vb with
            | .ok va', .ok vb' => Val.compare .u64 .lt va' vb'
            | .error f, _ => .error f
            | _, .error f => .error f) from rfl]
  rw [scan_token_eval_var hiE, scan_token_eval_var hnE]
  dsimp only
  rw [hni]
  rw [scan_token_cast_to_u64 .u64 (i : Int)]
  dsimp only
  exact scan_token_compare_lt_self _ _

/-- The three-argument call list of `scan_token`. -/
theorem scan_token_evalArgs_call {env : Env} {m : Mem} {b : Block} {o : Offset} {i n : Nat}
    (hp : env "p" = some (.ptr b o)) (hiE : env "i" = some (.int (i : Int)))
    (hnE : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalArgs env m scan_token_callArgs [.ptr .u8, .u64, .u64] =
      .ok [.ptr b o, .int (i : Int), .int (n : Int)] := by
  have hpc : castVal (.ptr .u8) (.ptr .u8) (.ptr b o) = .ok (.ptr b o) := rfl
  have hic : castVal .u64 .u64 (.int (i : Int)) = .ok (.int (i : Int)) :=
    scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
  have hnc : castVal .u64 .u64 (.int (n : Int)) = .ok (.int (n : Int)) :=
    scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
  simp [evalArgs, evalExpr, SExpr.ty, scan_token_callArgs, scan_token_p, scan_token_i,
    scan_token_n, hp, hiE, hnE, hpc, hic, hnc]

/-- The literal-head test is false when the byte is none of `n`, `t`, `f`. -/
theorem scan_token_eval_cndLit_false {env : Env} {m : Mem} {c : UInt8}
    (hb : evalExpr env m scan_token_byte = .ok (.int (c.toNat : Int)))
    (hinB : evalExpr env m scan_token_inB = .ok (.int 1))
    (h110 : c.toNat ≠ 110) (h116 : c.toNat ≠ 116) (h102 : c.toNat ≠ 102) :
    evalCond env m scan_token_cndLit = .ok false := by
  have h1 : evalExpr env m (scan_token_byteEq 110) = .ok (.int 0) := by
    rw [scan_token_eval_byteEq (m := m) hb (by decide), if_neg h110]
  have h2 : evalExpr env m (scan_token_byteEq 116) = .ok (.int 0) := by
    rw [scan_token_eval_byteEq (m := m) hb (by decide), if_neg h116]
  have h3 : evalExpr env m (scan_token_byteEq 102) = .ok (.int 0) := by
    rw [scan_token_eval_byteEq (m := m) hb (by decide), if_neg h102]
  have h12 := scan_token_lor_zero_zero (a := scan_token_byteEq 110)
    (b := scan_token_byteEq 116) h1 h2
  have hhead : evalExpr env m scan_token_litHead = .ok (.int 0) := by
    unfold scan_token_litHead
    exact scan_token_lor_zero_zero h12 h3
  exact scan_token_evalCond_false (scan_token_land_one_zero hinB hhead)

/-- The number test is true on a minus or a decimal digit. -/
theorem scan_token_eval_numCond_true {env : Env} {m : Mem} {c : UInt8}
    (hb : evalExpr env m scan_token_byte = .ok (.int (c.toNat : Int)))
    (hinB : evalExpr env m scan_token_inB = .ok (.int 1))
    (hbound : c.toNat = 45 ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) :
    evalCond env m scan_token_numCond = .ok true := by
  have hle1 := scan_token_eval_le_int (m := m) (c := c) (k := 48) (by decide) hb
  have hle2 := scan_token_eval_le_byte (m := m) (c := c) (k := 57) (by decide) hb
  have he45 := scan_token_eval_byteEq (m := m) (c := c) (k := 45) hb (by decide)
  have hinner : evalExpr env m (SExpr.lor (scan_token_byteEq 45)
      (SExpr.land (.cmp .le (.num 48 .int) scan_token_byte)
        (.cmp .le scan_token_byte (.num 57 .int)))) = .ok (.int 1) := by
    rcases hbound with h45 | ⟨h48, h57⟩
    · have h1 : evalExpr env m (scan_token_byteEq 45) = .ok (.int 1) := by
        rw [he45, if_pos h45]
      exact scan_token_lor_one h1
    · have h0 : evalExpr env m (scan_token_byteEq 45) = .ok (.int 0) := by
        rw [he45, if_neg (by omega : c.toNat ≠ 45)]
      have h1 : evalExpr env m (.cmp .le (.num 48 .int) scan_token_byte) = .ok (.int 1) := by
        rw [hle1, if_pos h48]
      have h2 : evalExpr env m (.cmp .le scan_token_byte (.num 57 .int)) = .ok (.int 1) := by
        rw [hle2, if_pos h57]
      exact scan_token_lor_zero_one h0 (scan_token_land_one_one h1 h2)
  exact scan_token_evalCond_true (scan_token_land_one_one hinB hinner)

/-- The number test is false away from the minus sign and the decimal digits. -/
theorem scan_token_eval_numCond_false {env : Env} {m : Mem} {c : UInt8}
    (hb : evalExpr env m scan_token_byte = .ok (.int (c.toNat : Int)))
    (hinB : evalExpr env m scan_token_inB = .ok (.int 1))
    (h45 : c.toNat ≠ 45) (hdig : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) :
    evalCond env m scan_token_numCond = .ok false := by
  have hle1 := scan_token_eval_le_int (m := m) (c := c) (k := 48) (by decide) hb
  have hle2 := scan_token_eval_le_byte (m := m) (c := c) (k := 57) (by decide) hb
  have he45 := scan_token_eval_byteEq (m := m) (c := c) (k := 45) hb (by decide)
  have h0 : evalExpr env m (scan_token_byteEq 45) = .ok (.int 0) := by
    rw [he45, if_neg h45]
  have hland0 : evalExpr env m (SExpr.land (.cmp .le (.num 48 .int) scan_token_byte)
      (.cmp .le scan_token_byte (.num 57 .int))) = .ok (.int 0) := by
    by_cases h48 : 48 ≤ c.toNat
    · have h57 : ¬ c.toNat ≤ 57 := fun hh => hdig ⟨h48, hh⟩
      have h1 : evalExpr env m (.cmp .le (.num 48 .int) scan_token_byte) = .ok (.int 1) := by
        rw [hle1, if_pos h48]
      have h2 : evalExpr env m (.cmp .le scan_token_byte (.num 57 .int)) = .ok (.int 0) := by
        rw [hle2, if_neg h57]
      exact scan_token_land_one_zero h1 h2
    · have h1 : evalExpr env m (.cmp .le (.num 48 .int) scan_token_byte) = .ok (.int 0) := by
        rw [hle1, if_neg h48]
      exact scan_token_land_zero h1
  have hinner := scan_token_lor_zero_zero (a := scan_token_byteEq 45)
    (b := SExpr.land (.cmp .le (.num 48 .int) scan_token_byte)
      (.cmp .le scan_token_byte (.num 57 .int))) h0 hland0
  exact scan_token_evalCond_false (scan_token_land_one_zero hinB hinner)

/-! ## The helper's parameter and return types -/

theorem scan_token_rfc_params {f : SFunc}
    (hfn : shippedProgram.lookup "rfc_number" = some f) :
    f.params.map (·.2) = [.ptr .u8, .u64, .u64] := by
  have h : (shippedProgram.lookup "rfc_number").map (fun g => g.params.map (·.2)) =
      some [.ptr .u8, .u64, .u64] := by decide
  rw [hfn] at h
  exact Option.some.inj h

theorem scan_token_rfc_ret {f : SFunc}
    (hfn : shippedProgram.lookup "rfc_number" = some f) :
    f.ret = .u64 := by
  have h : (shippedProgram.lookup "rfc_number").map (fun g => g.ret) = some .u64 := by decide
  rw [hfn] at h
  exact Option.some.inj h

/-! ## The number branch -/

theorem scan_token_arm_number {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont} {c : UInt8}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some c) (hnum : (c == 0x2D || isDigitByte c) = true) :
    ∃ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1, .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) ∧
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hilen : i < bs.length := by omega
  have hp := scan_token_envU_p b o i n
  have hiE := scan_token_envU_i b o i n
  have hnE := scan_token_envU_n b o i n
  have hcell : m.cell? b (o + i) = some (.byte c) := by
    have := scanTokenAux_bytes_get? hbytes hilen hget
    simpa using this
  have hbE := scan_token_eval_byte (m := m) hp hiE hi64
    (scan_token_cell_block_at hbytes hilen) hcell
  have hbound : c.toNat = 45 ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
    cases h : (c == 0x2D) with
    | true =>
        left
        have hc : c = 0x2D := beq_iff_eq.mp h
        rw [hc]
        decide
    | false =>
        right
        have hd : isDigitByte c = true := by
          have hh := hnum
          rw [h] at hh
          simpa using hh
        unfold isDigitByte at hd
        exact of_decide_eq_true hd
  have h91 : c.toNat ≠ 91 := by rcases hbound with h | ⟨h1, h2⟩ <;> omega
  have h93 : c.toNat ≠ 93 := by rcases hbound with h | ⟨h1, h2⟩ <;> omega
  have h123 : c.toNat ≠ 123 := by rcases hbound with h | ⟨h1, h2⟩ <;> omega
  have h125 : c.toNat ≠ 125 := by rcases hbound with h | ⟨h1, h2⟩ <;> omega
  have h44 : c.toNat ≠ 44 := by rcases hbound with h | ⟨h1, h2⟩ <;> omega
  have h58 : c.toNat ≠ 58 := by rcases hbound with h | ⟨h1, h2⟩ <;> omega
  have h34 : c.toNat ≠ 34 := by rcases hbound with h | ⟨h1, h2⟩ <;> omega
  have hinB1 : evalExpr (scan_token_envU b o i n) m scan_token_inB = .ok (.int 1) := by
    rw [scan_token_eval_inB (env := scan_token_envU b o i n) (m := m) hiE hnE hi64 hn64,
      if_pos hi]
  have hlit0 : evalCond (scan_token_envU b o i n) m scan_token_cndLit = .ok false :=
    scan_token_eval_cndLit_false (m := m) hbE hinB1
      (by omega : c.toNat ≠ 110) (by omega : c.toNat ≠ 116) (by omega : c.toNat ≠ 102)
  have hnumC : evalCond (scan_token_envU b o i n) m scan_token_numCond = .ok true :=
    scan_token_eval_numCond_true (m := m) hbE hinB1 hbound
  have hf1 := scan_token_condF hiE hnE hi64 hn64 hbE h91 (by decide)
  have hf2 := scan_token_condF hiE hnE hi64 hn64 hbE h93 (by decide)
  have hf3 := scan_token_condF hiE hnE hi64 hn64 hbE h123 (by decide)
  have hf4 := scan_token_condF hiE hnE hi64 hn64 hbE h125 (by decide)
  have hf5 := scan_token_condF hiE hnE hi64 hn64 hbE h44 (by decide)
  have hf6 := scan_token_condF hiE hnE hi64 hn64 hbE h58 (by decide)
  have hf7 := scan_token_condF hiE hnE hi64 hn64 hbE h34 (by decide)
  obtain ⟨ns, hs⟩ := scan_token_skip_to9 (K := .seq scan_token_retStmt k) hf1 hf2 hf3 hf4 hf5 hf6 hf7 hlit0
  have hstart : bs.get? i = some 0x2D ∨
      ∃ d : UInt8, bs.get? i = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
    rcases hbound with h45 | ⟨h1, h2⟩
    · left
      have hc : c = 0x2D := by
        apply UInt8.toNat_inj.mp
        rw [h45]
        decide
      rw [hc] at hget
      exact hget
    · exact Or.inr ⟨c, hget, h1, h2⟩
  have hpre : rfcNumberPre bs [.ptr b o, .int (i : Int), .int (n : Int)] m :=
    ⟨b, o, i, n, rfl, hlen.symm, hi, h8, hbytes, hstart⟩
  obtain ⟨f, v, m', hfn, hpost, hbody⟩ :=
    rfc_number_run_universal bs [.ptr b o, .int (i : Int), .int (n : Int)] m
      (.frame (scan_token_envU b o i n) (some ("r", .u64)) .u64
        (.seq scan_token_numTail (.seq scan_token_retStmt k))) hpre
  obtain ⟨b', o', i', n', hargs', hlen', hm', hv⟩ := hpost
  obtain ⟨-, -, hii, -⟩ := scanTokenAux_args_eq hargs'.symm
  rw [hii] at hv
  rw [hm', hv] at hbody
  obtain ⟨nrun, eret, envr, kw, hrunBody, hpass, he, hretCast⟩ := hbody
  have hleN : rfcEnd bs i ≤ n := by
    have hle1 : rfcEnd bs i ≤ scalarEnd bs i := rfcEnd_le_scalarEnd bs i
    have hle2 : scalarEnd bs i ≤ bs.length := scalarEnd_le_length (by omega)
    omega
  have hb64 : rfcEnd bs i < 2 ^ 64 := by omega
  have hr30 : rfcEnd bs i < 2 ^ 30 := by omega
  have hparams := scan_token_rfc_params hfn
  have hret := scan_token_rfc_ret hfn
  have hargs0 := scan_token_evalArgs_call (env := scan_token_envU b o i n) (m := m) hp hiE hnE hi64 hn64
  have hargsNat : evalArgs (scan_token_envU b o i n) m scan_token_callArgs (f.params.map (·.2)) =
      .ok [.ptr b o, .int (i : Int), .int (n : Int)] := by
    rw [hparams]
    exact hargs0
  have hcallCast : castVal f.ret .u64 (.int (rfcEnd bs i : Int)) = .ok (.int (rfcEnd bs i : Int)) := by
    rw [hret]
    exact scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
  obtain ⟨nc, hcall⟩ := sStep_call_body_run_some
    (p := shippedProgram) (fname := "rfc_number") (argsText := scan_token_callArgs)
    (env := scan_token_envU b o i n) (m := m) (retTy := .u64) (x := "r") (t := .u64)
    (rest := scan_token_numTail) (k := .seq scan_token_retStmt k)
    (vs := [.ptr b o, .int (i : Int), .int (n : Int)])
    (n := nrun) (e := eret) (env' := envr) (kw := kw)
    (v := .int (rfcEnd bs i : Int)) (vRet := .int (rfcEnd bs i : Int))
    (v' := .int (rfcEnd bs i : Int)) (m' := m)
    hfn hargsNat hrunBody hpass he hretCast hcallCast
  have hite9 : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i9,
      .seq scan_token_retStmt k⟩ 1
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
        .seq (.call "rfc_number" scan_token_callArgs (some ("r", .u64))) scan_token_numTail,
        .seq scan_token_retStmt k⟩) :=
    scan_token_iteTrue_run hnumC
  have hseq9 : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
      .seq (.call "rfc_number" scan_token_callArgs (some ("r", .u64))) scan_token_numTail,
      .seq scan_token_retStmt k⟩ 1
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
        .call "rfc_number" scan_token_callArgs (some ("r", .u64)),
        .seq scan_token_numTail (.seq scan_token_retStmt k)⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  have hcall' : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
      .call "rfc_number" scan_token_callArgs (some ("r", .u64)),
      .seq scan_token_numTail (.seq scan_token_retStmt k)⟩ nc
      (.step ⟨Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int)), m,
        shippedProgram, .u64, scan_token_numTail, .seq scan_token_retStmt k⟩) := hcall
  have hrfceq : rfcEnd bs i =
      if RfcNumber (runOf bs i) then scalarEnd bs i else 0 := by
    unfold rfcEnd
    cases hb : RfcNumber (runOf bs i)
    · rw [show tokenAt bs i = none by
        rw [scan_token_tokenAt_number hget hbound]
        simp [hb]]
      simp
    · rw [show tokenAt bs i = some ⟨.number, i, scalarEnd bs i⟩ by
        rw [scan_token_tokenAt_number hget hbound]
        simp [hb]]
      simp
  cases hb : RfcNumber (runOf bs i)
  · have h0 : rfcEnd bs i = 0 := by
      rw [hrfceq]
      simp [hb]
    have hrE0 : (Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int))) "r" =
        some (.int (rfcEnd bs i : Int)) := by
      simp [Env.update]
    have hene := scan_token_eval_ne_zero
      (env := Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int)))
      (m := m) (e := rfcEnd bs i) hrE0 hb64
    have hzero : evalExpr (Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int))) m
        (.cmp .ne scan_token_r (.num 0 .int)) = .ok (.int 0) := by
      rw [hene, if_pos h0]
    have hcondF := scan_token_evalCond_false hzero
    have htail : SRunN ⟨Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int)),
        m, shippedProgram, .u64, scan_token_numTail, .seq scan_token_retStmt k⟩ 2
        (.step ⟨Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int)),
          m, shippedProgram, .u64, scan_token_retStmt, k⟩) :=
      sRunN_append (scan_token_iteFalse_run hcondF) (scan_token_skip_ret (env := Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int))) (m := m) (k := k))
    have hword : scanTokenWord bs i = 0 :=
      scanTokenAux_word_none (by
        rw [scan_token_tokenAt_number hget hbound]
        simp [hb])
    have hrun := sRunN_append hs (sRunN_append hite9 (sRunN_append hseq9 (sRunN_append hcall' htail)))
    have hfinal : evalExpr (Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int))) m
        scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
      rw [hword, h0]
      simp [scan_token_r, evalExpr, Env.update]
    exact ⟨_, Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int)), hrun, hfinal⟩
  · have hgt : i < scalarEnd bs i := by
      apply scalarEnd_gt_of_runOf_ne_nil
      intro hnil
      rw [hnil, RfcNumber_nil] at hb
      exact Bool.noConfusion hb
    have hscalar : rfcEnd bs i = scalarEnd bs i := by
      rw [hrfceq]
      simp [hb]
    have hjne : rfcEnd bs i ≠ 0 := by
      rw [hscalar]
      omega
    have hrE0 : (Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int))) "r" =
        some (.int (rfcEnd bs i : Int)) := by
      simp [Env.update]
    have hene := scan_token_eval_ne_zero
      (env := Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int)))
      (m := m) (e := rfcEnd bs i) hrE0 hb64
    have hne1 : evalExpr (Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int))) m
        (.cmp .ne scan_token_r (.num 0 .int)) = .ok (.int 1) := by
      rw [hene, if_neg hjne]
    have hcondT := scan_token_evalCond_true hne1
    have hrAdd : evalExpr (Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int))) m
        (scan_token_rAdd 9) = .ok (.int ((rfcEnd bs i * 16 + 9 : Nat) : Int)) :=
      scan_token_eval_rAdd
        (env := Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int)))
        (m := m) (e := rfcEnd bs i) (t := 9) hrE0 (by omega) (by omega) (by decide)
    have hcastW : castVal (scan_token_rAdd 9).ty .u64
        (.int ((rfcEnd bs i * 16 + 9 : Nat) : Int)) =
        .ok (.int ((rfcEnd bs i * 16 + 9 : Nat) : Int)) :=
      scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
    have hassign := scan_token_assign_ret
      (env := Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int)))
      (m := m) (k := k) (x := "r") (t := .u64) (e := scan_token_rAdd 9)
      (v := .int ((rfcEnd bs i * 16 + 9 : Nat) : Int))
      (v' := .int ((rfcEnd bs i * 16 + 9 : Nat) : Int)) hrAdd hcastW
    have htail : SRunN ⟨Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int)),
        m, shippedProgram, .u64, scan_token_numTail, .seq scan_token_retStmt k⟩ 2
        (.step ⟨Env.update (Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int)))
          "r" (.int ((rfcEnd bs i * 16 + 9 : Nat) : Int)), m, shippedProgram, .u64,
          scan_token_retStmt, k⟩) :=
      sRunN_append (scan_token_iteTrue_run hcondT) hassign
    have hword : scanTokenWord bs i = scalarEnd bs i * 16 + 9 := by
      have htk : tokenAt bs i = some ⟨.number, i, scalarEnd bs i⟩ := by
        rw [scan_token_tokenAt_number hget hbound]
        simp [hb]
      have hw := jsonLexAux_scanTokenWord_some htk
      simpa [kindTag] using hw
    have hrun := sRunN_append hs (sRunN_append hite9 (sRunN_append hseq9 (sRunN_append hcall' htail)))
    have hfinal : evalExpr (Env.update (Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int)))
        "r" (.int ((rfcEnd bs i * 16 + 9 : Nat) : Int))) m
        scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
      rw [hword, hscalar]
      simp [scan_token_r, evalExpr, Env.update]
    exact ⟨_, Env.update (Env.update (scan_token_envU b o i n) "r" (.int (rfcEnd bs i : Int)))
      "r" (.int ((rfcEnd bs i * 16 + 9 : Nat) : Int)), hrun, hfinal⟩

/-! ## The fall-through branch -/

theorem scan_token_arm_other {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont} {c : UInt8}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some c)
    (h91 : c.toNat ≠ 91) (h93 : c.toNat ≠ 93) (h123 : c.toNat ≠ 123)
    (h125 : c.toNat ≠ 125) (h44 : c.toNat ≠ 44) (h58 : c.toNat ≠ 58)
    (hquote : isQuoteB c = false) (h116 : c.toNat ≠ 116) (h102 : c.toNat ≠ 102)
    (h110 : c.toNat ≠ 110) (hnum : (c == 0x2D || isDigitByte c) = false) :
    ∃ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1, .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) ∧
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hilen : i < bs.length := by omega
  have hp := scan_token_envU_p b o i n
  have hiE := scan_token_envU_i b o i n
  have hnE := scan_token_envU_n b o i n
  have hcell : m.cell? b (o + i) = some (.byte c) := by
    have := scanTokenAux_bytes_get? hbytes hilen hget
    simpa using this
  have hbE := scan_token_eval_byte (m := m) hp hiE hi64
    (scan_token_cell_block_at hbytes hilen) hcell
  have hinB1 : evalExpr (scan_token_envU b o i n) m scan_token_inB = .ok (.int 1) := by
    rw [scan_token_eval_inB (env := scan_token_envU b o i n) (m := m) hiE hnE hi64 hn64,
      if_pos hi]
  have h45b : (c == 0x2D) = false := by
    cases h : (c == 0x2D) with
    | false => rfl
    | true =>
        exfalso
        have hc := hnum
        rw [h] at hc
        simp at hc
  have hdigb : isDigitByte c = false := by
    cases h : isDigitByte c with
    | false => rfl
    | true =>
        exfalso
        have hc := hnum
        rw [h45b, h] at hc
        simp at hc
  have h45 : c.toNat ≠ 45 := by
    intro h45e
    have htrue : (c == 0x2D) = true := by
      rw [beq_iff_eq]
      apply UInt8.toNat_inj.mp
      rw [h45e]
      decide
    rw [h45b] at htrue
    exact Bool.noConfusion htrue
  have hdig : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
    intro hh
    have htrue : isDigitByte c = true := by
      unfold isDigitByte
      exact decide_eq_true hh
    rw [hdigb] at htrue
    exact Bool.noConfusion htrue
  have h34 : c.toNat ≠ 34 := by
    intro h34e
    have hc : c = 0x22 := by
      apply UInt8.toNat_inj.mp
      rw [h34e]
      decide
    have hq : isQuoteB c = true := by
      show (c == 0x22) = true
      rw [hc]
      decide
    rw [hq] at hquote
    exact Bool.noConfusion hquote
  have hlit0 : evalCond (scan_token_envU b o i n) m scan_token_cndLit = .ok false :=
    scan_token_eval_cndLit_false (m := m) hbE hinB1 h110 h116 h102
  have hnumC : evalCond (scan_token_envU b o i n) m scan_token_numCond = .ok false :=
    scan_token_eval_numCond_false (m := m) hbE hinB1 h45 hdig
  have hf1 := scan_token_condF hiE hnE hi64 hn64 hbE h91 (by decide)
  have hf2 := scan_token_condF hiE hnE hi64 hn64 hbE h93 (by decide)
  have hf3 := scan_token_condF hiE hnE hi64 hn64 hbE h123 (by decide)
  have hf4 := scan_token_condF hiE hnE hi64 hn64 hbE h125 (by decide)
  have hf5 := scan_token_condF hiE hnE hi64 hn64 hbE h44 (by decide)
  have hf6 := scan_token_condF hiE hnE hi64 hn64 hbE h58 (by decide)
  have hf7 := scan_token_condF hiE hnE hi64 hn64 hbE h34 (by decide)
  obtain ⟨ns, hs⟩ := scan_token_skip_to9 (K := .seq scan_token_retStmt k) hf1 hf2 hf3 hf4 hf5 hf6 hf7 hlit0
  have hite : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i9,
      .seq scan_token_retStmt k⟩ 1
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64, .skip,
        .seq scan_token_retStmt k⟩) :=
    scan_token_iteFalse_run hnumC
  have hskip := scan_token_skip_ret (env := scan_token_envU b o i n) (m := m) (k := k)
  have htok : tokenAt bs i = none :=
    scanTokenAux_tokenAt_none hget h91 h93 h123 h125 h44 h58 h34 h116 h102 h110 h45 hdig
  have hword : scanTokenWord bs i = 0 := scanTokenAux_word_none htok
  have hrun := sRunN_append hs (sRunN_append hite hskip)
  have hfinal : evalExpr (scan_token_envU b o i n) m scan_token_r =
      .ok (.int (scanTokenWord bs i : Int)) := by
    rw [hword]
    simp [scan_token_r, evalExpr, scan_token_envU_r]
  exact ⟨_, scan_token_envU b o i n, hrun, hfinal⟩

/-! ## The out-of-range branch -/

theorem scan_token_arm_none {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont}
    (hin : ¬ i < n) (hile : i ≤ n) (hlen : n = bs.length) :
    ∃ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1, .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) ∧
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
  have hieq : i = n := by omega
  have hiE := scan_token_envU_i b o i n
  have hnE := scan_token_envU_n b o i n
  have hinB0 : evalExpr (scan_token_envU b o i n) m scan_token_inB = .ok (.int 0) :=
    scan_token_eval_inB_eq (env := scan_token_envU b o i n) (m := m) (i := i) (n := n) hiE hnE hieq
  have hf1 : evalCond (scan_token_envU b o i n) m (scan_token_cnd 91) = .ok false := by
    apply scan_token_evalCond_false
    exact scan_token_land_zero (a := scan_token_inB) hinB0
  have hf2 : evalCond (scan_token_envU b o i n) m (scan_token_cnd 93) = .ok false := by
    apply scan_token_evalCond_false
    exact scan_token_land_zero (a := scan_token_inB) hinB0
  have hf3 : evalCond (scan_token_envU b o i n) m (scan_token_cnd 123) = .ok false := by
    apply scan_token_evalCond_false
    exact scan_token_land_zero (a := scan_token_inB) hinB0
  have hf4 : evalCond (scan_token_envU b o i n) m (scan_token_cnd 125) = .ok false := by
    apply scan_token_evalCond_false
    exact scan_token_land_zero (a := scan_token_inB) hinB0
  have hf5 : evalCond (scan_token_envU b o i n) m (scan_token_cnd 44) = .ok false := by
    apply scan_token_evalCond_false
    exact scan_token_land_zero (a := scan_token_inB) hinB0
  have hf6 : evalCond (scan_token_envU b o i n) m (scan_token_cnd 58) = .ok false := by
    apply scan_token_evalCond_false
    exact scan_token_land_zero (a := scan_token_inB) hinB0
  have hf7 : evalCond (scan_token_envU b o i n) m (scan_token_cnd 34) = .ok false := by
    apply scan_token_evalCond_false
    exact scan_token_land_zero (a := scan_token_inB) hinB0
  have hlit0 : evalCond (scan_token_envU b o i n) m scan_token_cndLit = .ok false := by
    apply scan_token_evalCond_false
    exact scan_token_land_zero (a := scan_token_inB) hinB0
  have hnumC : evalCond (scan_token_envU b o i n) m scan_token_numCond = .ok false := by
    apply scan_token_evalCond_false
    exact scan_token_land_zero (a := scan_token_inB) hinB0
  obtain ⟨ns, hs⟩ := scan_token_skip_to9 (K := .seq scan_token_retStmt k) hf1 hf2 hf3 hf4 hf5 hf6 hf7 hlit0
  have hite : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i9,
      .seq scan_token_retStmt k⟩ 1
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64, .skip,
        .seq scan_token_retStmt k⟩) :=
    scan_token_iteFalse_run hnumC
  have hskip := scan_token_skip_ret (env := scan_token_envU b o i n) (m := m) (k := k)
  have hgetNone : bs.get? i = none := by
    cases h : bs.get? i with
    | none => rfl
    | some a =>
        exfalso
        have hlt := get?_some_lt h
        omega
  have htok : tokenAt bs i = none := by
    unfold tokenAt
    rw [hgetNone]
  have hword : scanTokenWord bs i = 0 := scanTokenAux_word_none htok
  have hrun := sRunN_append hs (sRunN_append hite hskip)
  have hfinal : evalExpr (scan_token_envU b o i n) m scan_token_r =
      .ok (.int (scanTokenWord bs i : Int)) := by
    rw [hword]
    simp [scan_token_r, evalExpr, scan_token_envU_r]
  exact ⟨_, scan_token_envU b o i n, hrun, hfinal⟩

/-! ## The literal arm of `scan_token` -/

open Sealean (Val Mem Block Offset Env Fault Chunk Alloc)
open Sealean.Json
open Sealean.Json.Walk
open Sealean.Examples
open Sealean.Contracts

/-! ### Shared helpers -/

theorem scan_token_envU_upd_p (b o i n j : Nat) :
    ((scan_token_envU b o i n).update "r" (.int (j : Int))) "p" = some (.ptr b o) := by
  simp [scan_token_envU, scan_token_env, scan_token_params, bindParams, Env.update]

theorem scan_token_envU_upd_i (b o i n j : Nat) :
    ((scan_token_envU b o i n).update "r" (.int (j : Int))) "i" = some (.int (i : Int)) := by
  simp [scan_token_envU, scan_token_env, scan_token_params, bindParams, Env.update]

theorem scan_token_envU_upd_n (b o i n j : Nat) :
    ((scan_token_envU b o i n).update "r" (.int (j : Int))) "n" = some (.int (n : Int)) := by
  simp [scan_token_envU, scan_token_env, scan_token_params, bindParams, Env.update]

theorem scan_token_evalArgs_lit (b o i n : Nat) (m : Mem)
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalArgs (scan_token_envU b o i n) m scan_token_callArgs [.ptr .u8, .u64, .u64] =
      .ok [.ptr b o, .int (i : Int), .int (n : Int)] := by
  have hp := scan_token_envU_p b o i n
  have hiE := scan_token_envU_i b o i n
  have hnE := scan_token_envU_n b o i n
  have hptr : castVal (.ptr .u8) (.ptr .u8) (.ptr b o) = .ok (.ptr b o) := rfl
  have hci : castVal .u64 .u64 (.int (i : Int)) = .ok (.int (i : Int)) :=
    scan_token_cast_u64_u64 _ (by omega) (by omega)
  have hcn : castVal .u64 .u64 (.int (n : Int)) = .ok (.int (n : Int)) :=
    scan_token_cast_u64_u64 _ (by omega) (by omega)
  simp [evalArgs, evalExpr, SExpr.ty, scan_token_callArgs, scan_token_p, scan_token_i,
    scan_token_n, hp, hiE, hnE, hptr, hci, hcn]

theorem scan_token_orList_one {env : Env} {m : Mem} {start : SExpr}
    (hs : evalExpr env m start = .ok (.int 1)) :
    ∀ l : List Nat,
      evalExpr env m (l.foldl (fun acc k => SExpr.lor acc (scan_token_rEq k)) start) =
        .ok (.int 1)
  | [] => hs
  | k :: ks => by
      simp only [List.foldl_cons]
      exact scan_token_orList_one (start := SExpr.lor start (scan_token_rEq k))
        (scan_token_lor_one hs) ks

theorem scan_token_nonScalar_any_true (c : UInt8) (h : isScalarByte c = false) :
    scanTokenAux_nonScalar.any (fun k => decide (c.toNat = k)) = true := by
  cases hb : scanTokenAux_nonScalar.any (fun k => decide (c.toNat = k)) with
  | false =>
      have hs := scanTokenAux_any_nonScalar_false hb
      rw [hs] at h
      exact Bool.noConfusion h
  | true => rfl

theorem scan_token_litHead_true_of (env : Env) (m : Mem) (c : UInt8)
    (hb : evalExpr env m scan_token_byte = .ok (.int (c.toNat : Int)))
    (hc : c.toNat = 116 ∨ c.toNat = 102 ∨ c.toNat = 110) :
    evalExpr env m scan_token_litHead = .ok (.int 1) := by
  have e110 := scan_token_eval_byteEq hb (k := 110) (by decide)
  have e116 := scan_token_eval_byteEq hb (k := 116) (by decide)
  have e102 := scan_token_eval_byteEq hb (k := 102) (by decide)
  rcases hc with h | h | h
  · simp only [h] at e110 e116 e102
    simp at e110 e116 e102
    unfold scan_token_litHead
    exact scan_token_lor_one (a := SExpr.lor (scan_token_byteEq 110) (scan_token_byteEq 116))
      (scan_token_lor_zero_one (a := scan_token_byteEq 110) (b := scan_token_byteEq 116) e110 e116)
  · simp only [h] at e110 e116 e102
    simp at e110 e116 e102
    unfold scan_token_litHead
    exact scan_token_lor_zero_one
      (scan_token_lor_zero_zero (a := scan_token_byteEq 110) (b := scan_token_byteEq 116) e110 e116)
      e102
  · simp only [h] at e110 e116 e102
    simp at e110 e116 e102
    unfold scan_token_litHead
    exact scan_token_lor_one (a := SExpr.lor (scan_token_byteEq 110) (scan_token_byteEq 116))
      (scan_token_lor_one (a := scan_token_byteEq 110) (b := scan_token_byteEq 116) e110)

theorem scan_token_numCond_zero_of (env : Env) (m : Mem) (c : UInt8)
    (hinB : evalExpr env m scan_token_inB = .ok (.int 1))
    (hb : evalExpr env m scan_token_byte = .ok (.int (c.toNat : Int)))
    (hc : c.toNat = 116 ∨ c.toNat = 102 ∨ c.toNat = 110) :
    evalExpr env m scan_token_numCond = .ok (.int 0) := by
  have e45 := scan_token_eval_byteEq hb (k := 45) (by decide)
  have le48 := scan_token_eval_le_int (m := m) (k := 48) (by decide) hb
  have le57 := scan_token_eval_le_byte (m := m) (k := 57) (by decide) hb
  rcases hc with h | h | h <;>
    simp only [h] at e45 le48 le57 <;>
    simp at e45 le48 le57
  · unfold scan_token_numCond
    exact scan_token_land_one_zero hinB
      (scan_token_lor_zero_zero e45
        (scan_token_land_one_zero (a := SExpr.cmp .le (.num 48 .int) scan_token_byte) le48 le57))
  · unfold scan_token_numCond
    exact scan_token_land_one_zero hinB
      (scan_token_lor_zero_zero e45
        (scan_token_land_one_zero (a := SExpr.cmp .le (.num 48 .int) scan_token_byte) le48 le57))
  · unfold scan_token_numCond
    exact scan_token_land_one_zero hinB
      (scan_token_lor_zero_zero e45
        (scan_token_land_one_zero (a := SExpr.cmp .le (.num 48 .int) scan_token_byte) le48 le57))

theorem scan_token_litVal_eval {E : Env} {m : Mem} {e a q : Nat}
    (hrE : E "r" = some (.int (e : Int)))
    (hne : evalExpr E m (scan_token_byteNe 110) = .ok (.int (a : Int)))
    (heq : evalExpr E m (scan_token_byteEq 102) = .ok (.int (q : Int)))
    (ha : a < 2 ^ 31) (hq1 : 1 + q < 2 ^ 31)
    (hadd : Val.arith .i32 .add (.int 1) (.int (q : Int)) = .ok (.int ((1 + q : Nat) : Int)))
    (hmul : Val.arith .i32 .mul (.int (a : Int)) (.int ((1 + q : Nat) : Int)) =
        .ok (.int ((a * (1 + q) : Nat) : Int)))
    (he64 : e * 16 < 2 ^ 64) (he1 : e * 16 + 6 < 2 ^ 64)
    (ht : a * (1 + q) < 2 ^ 31) (ht64 : e * 16 + 6 + a * (1 + q) < 2 ^ 64) :
    evalExpr E m scan_token_litVal = .ok (.int ((e * 16 + 6 + a * (1 + q) : Nat) : Int)) := by
  have hq : q < 2 ^ 31 := by omega
  have hqI : ((q : Int) < 2 ^ 31) := by exact_mod_cast hq
  have hcast1 : castVal (SExpr.num 1 STy.int).ty .int (.int (1 : Int)) = .ok (.int (1 : Int)) :=
    scan_token_cast_int_int 1 (by decide) (by decide)
  have hcastq : castVal (scan_token_byteEq 102).ty .int (.int (q : Int)) = .ok (.int (q : Int)) := by
    show castVal .int .int (.int (q : Int)) = .ok (.int (q : Int))
    exact scan_token_cast_int_int _ (Int.natCast_nonneg _) hqI
  have hAdd := scan_token_eval_add_i32 (a := .num 1 .int) (b := scan_token_byteEq 102)
    (wa := 1) (wb := (q : Int)) (w := ((1 + q : Nat) : Int))
    (scan_token_eval_num E m 1 .int) heq hcast1 hcastq hadd
  have hcasta : castVal (scan_token_byteNe 110).ty .int (.int (a : Int)) = .ok (.int (a : Int)) := by
    show castVal .int .int (.int (a : Int)) = .ok (.int (a : Int))
    exact scan_token_cast_int_int _ (Int.natCast_nonneg _) (by omega : ((a : Int) < 2 ^ 31))
  have h1q : (((1 + q : Nat) : Int) < 2 ^ 31) := by exact_mod_cast hq1
  have hcastb : castVal (SExpr.arith .add (.num 1 .int) (scan_token_byteEq 102) .int).ty .int
      (.int ((1 + q : Nat) : Int)) = .ok (.int ((1 + q : Nat) : Int)) := by
    show castVal .int .int (.int ((1 + q : Nat) : Int)) = .ok (.int ((1 + q : Nat) : Int))
    exact scan_token_cast_int_int _ (Int.natCast_nonneg _) h1q
  have hMul := scan_token_eval_mul_i32 (a := scan_token_byteNe 110)
    (b := SExpr.arith .add (.num 1 .int) (scan_token_byteEq 102) .int)
    (wa := (a : Int)) (wb := ((1 + q : Nat) : Int)) (w := ((a * (1 + q) : Nat) : Int))
    hne hAdd hcasta hcastb hmul
  have hR := scan_token_eval_rAdd (m := m) (e := e) (t := 6) hrE he64 (by omega) (by decide)
  have hcastR : castVal (scan_token_rAdd 6).ty .u64 (.int ((e * 16 + 6 : Nat) : Int)) =
      .ok (.int ((e * 16 + 6 : Nat) : Int)) := by
    show castVal .u64 .u64 (.int _) = .ok (.int _)
    exact scan_token_cast_u64_u64 _ (by omega) (by omega)
  have hcastD : castVal (scan_token_litDelta).ty .u64 (.int ((a * (1 + q) : Nat) : Int)) =
      .ok (.int ((a * (1 + q) : Nat) : Int)) := by
    show castVal .int .u64 (.int _) = .ok (.int _)
    exact scan_token_cast_int_u64 _ (by omega) (by omega)
  exact scan_token_eval_add_u64 (a := scan_token_rAdd 6) (b := scan_token_litDelta)
    (wa := ((e * 16 + 6 : Nat) : Int)) (wb := ((a * (1 + q) : Nat) : Int))
    (w := ((e * 16 + 6 + a * (1 + q) : Nat) : Int)) hR hMul hcastR hcastD
    (scanTokenAux_val_add_nat (e * 16 + 6) (a * (1 + q)) he1
      (Nat.lt_of_lt_of_le ht (by decide : 2 ^ 31 ≤ 2 ^ 64)) ht64)


theorem scan_token_arm_literal_true {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some 0x74) :
    ∃ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1, .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) ∧
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hpos : 0 < bs.length := by omega
  have hbl : i < bs.length := by omega
  have hp := scan_token_envU_p b o i n
  have hiE := scan_token_envU_i b o i n
  have hnE := scan_token_envU_n b o i n
  have hcell : m.cell? b (o + i) = some (.byte 0x74) := by
    have := scanTokenAux_bytes_get? hbytes hbl hget
    simpa using this
  have hbE := scan_token_eval_byte (m := m) hp hiE hi64
    (scan_token_cell_block_at hbytes hbl) hcell
  have hf1 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x74 : UInt8).toNat ≠ 91) (by decide)
  have hf2 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x74 : UInt8).toNat ≠ 93) (by decide)
  have hf3 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x74 : UInt8).toNat ≠ 123) (by decide)
  have hf4 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x74 : UInt8).toNat ≠ 125) (by decide)
  have hf5 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x74 : UInt8).toNat ≠ 44) (by decide)
  have hf6 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x74 : UInt8).toNat ≠ 58) (by decide)
  have hf7 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x74 : UInt8).toNat ≠ 34) (by decide)
  obtain ⟨ns, hs⟩ := scan_token_skip_to8 (K := .seq scan_token_retStmt k) hf1 hf2 hf3 hf4 hf5 hf6 hf7
  have hinB := scan_token_eval_inB (m := m) hiE hnE hi64 hn64
  rw [if_pos hi] at hinB
  have hlh := scan_token_litHead_true_of (c := 0x74) (hb := hbE) (hc := by decide)
  have hnum0 := scan_token_numCond_zero_of (c := 0x74) (hinB := hinB) (hb := hbE) (hc := by decide)
  have hcndLitE : evalExpr (scan_token_envU b o i n) m scan_token_cndLit = .ok (.int 1) := by
    unfold scan_token_cndLit
    exact scan_token_land_one_one hinB hlh
  have hcndLit := scan_token_evalCond_true hcndLitE
  let cont : SCont := .seq scan_token_retStmt k
  have hstep1 : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i8, cont⟩ 1
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
        .seq (.call "literal" scan_token_callArgs (some ("r", .u64))) scan_token_litTail, cont⟩) :=
    scan_token_iteTrue_run hcndLit
  have hstep2 : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
      .seq (.call "literal" scan_token_callArgs (some ("r", .u64))) scan_token_litTail, cont⟩ 1
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
        .call "literal" scan_token_callArgs (some ("r", .u64)), .seq scan_token_litTail cont⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  have hpre : literalPre [.ptr b o, .int (i : Int), .int (n : Int)] m :=
    ⟨b, o, i, n, rfl, by omega, hn64, by omega,
      (by rw [hlen]; exact scan_token_bytes_inBounds hbytes hpos),
      fun k hk => ⟨bs.get ⟨k, by omega⟩, hbytes k (by omega)⟩⟩
  obtain ⟨f, v, m2, hfn, hpost, nb, eb, ecb, kwb, hbody, hpass, he, hcast⟩ :=
    literal_run_universal [.ptr b o, .int (i : Int), .int (n : Int)] m
      (.frame (scan_token_envU b o i n) (some ("r", .u64)) .u64 (.seq scan_token_litTail cont)) hpre
  obtain ⟨b2, o2, i2, n2, hargs2, hin2, hn2, hv2, hm2⟩ := hpost
  have hargs2' := hargs2
  simp only [List.cons.injEq, and_true] at hargs2'
  obtain ⟨hbp, hip, hnp⟩ := hargs2'
  have hb2 : b2 = b := (Val.ptr.inj hbp).1.symm
  have ho2 : o2 = o := (Val.ptr.inj hbp).2.symm
  have hi2 : i2 = i := Int.ofNat.inj (Val.int.inj hip).symm
  have hn2 : n2 = n := Int.ofNat.inj (Val.int.inj hnp).symm
  subst b2
  subst o2
  subst i2
  subst n2
  subst m2
  subst v
  let e : Nat := literalResult m b o i n
  have hee : e = literalResult m b o i n := rfl
  have he_le_n : e ≤ n := by
    rw [hee]
    unfold literalResult
    by_cases h1 : i + 4 ≤ n ∧ literalReads m b (o + i) literalBytesNull = true
    · rw [if_pos h1]; omega
    · by_cases h2 : i + 4 ≤ n ∧ literalReads m b (o + i) literalBytesTrue = true
      · rw [if_neg h1, if_pos h2]; omega
      · by_cases h3 : i + 5 ≤ n ∧ literalReads m b (o + i) literalBytesFalse = true
        · rw [if_neg h1, if_neg h2, if_pos h3]; omega
        · rw [if_neg h1, if_neg h2, if_neg h3]; omega
  have he64 : e < 2 ^ 64 := by omega
  have hparams : f.params.map (·.2) = [.ptr .u8, .u64, .u64] := by
    have h : (shippedProgram.lookup "literal").map (fun g => g.params.map (·.2)) =
        some [.ptr .u8, .u64, .u64] := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : f.ret = .u64 := by
    have h : (shippedProgram.lookup "literal").map (fun g => g.ret) = some .u64 := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hargse : evalArgs (scan_token_envU b o i n) m scan_token_callArgs (f.params.map (·.2)) =
      .ok [.ptr b o, .int (i : Int), .int (n : Int)] := by
    rw [hparams]
    exact scan_token_evalArgs_lit b o i n m hi64 hn64
  have hcast2 : castVal f.ret .u64 (.int (e : Int)) = .ok (.int (e : Int)) := by
    rw [hret]
    show castVal .u64 .u64 (.int _) = .ok (.int _)
    exact scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
  obtain ⟨nc, hcallRaw⟩ := sStep_call_body_run_some
    (p := shippedProgram) (fname := "literal") (argsText := scan_token_callArgs)
    (env := scan_token_envU b o i n) (m := m) (retTy := .u64)
    (x := "r") (t := .u64) (rest := scan_token_litTail) (k := cont)
    (vs := [.ptr b o, .int (i : Int), .int (n : Int)])
    (v := .int (e : Int)) (vRet := .int (e : Int)) (v' := .int (e : Int))
    (e := eb) (env' := ecb) (kw := kwb) (m' := m)
    hfn hargse hbody hpass he hcast hcast2
  let E : Env := Env.update (scan_token_envU b o i n) "r" (.int (e : Int))
  have hcall : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
      .call "literal" scan_token_callArgs (some ("r", .u64)), .seq scan_token_litTail cont⟩ nc
      (.step ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩) := hcallRaw
  have hrE : E "r" = some (.int (e : Int)) := by simp [E, Env.update]
  by_cases he0 : e = 0
  · have hzero : literalResult m b o i n = 0 := by simpa [e] using he0
    have hne0 : evalExpr E m (.cmp .ne scan_token_r (.num 0 .int)) = .ok (.int 0) := by
      have h := scan_token_eval_ne_zero (m := m) (e := e) hrE (by omega)
      simpa [he0] using h
    have hcond : evalCond E m scan_token_litCond = .ok false := by
      unfold scan_token_litCond
      exact scan_token_evalCond_false
        (scan_token_land_zero (a := SExpr.cmp .ne scan_token_r (.num 0 .int)) hne0)
    have hcast0 : castVal (SExpr.num 0 STy.int).ty .u64 (.int (0 : Int)) = .ok (.int (0 : Int)) := by
      show castVal .int .u64 (.int (0 : Int)) = .ok (.int (0 : Int))
      exact scan_token_cast_int_u64 (0 : Int) (by decide) (by decide)
    have htail : SRunN ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩ 2
        (.step ⟨Env.update E "r" (.int (0 : Int)), m, shippedProgram, .u64, scan_token_retStmt, k⟩) := by
      have hite : SRunN ⟨E, m, shippedProgram, .u64,
          .ite scan_token_litCond (.assign (.var "r" .u64) scan_token_litVal)
            (.assign (.var "r" .u64) (.num 0 .int)), cont⟩ 1
          (.step ⟨E, m, shippedProgram, .u64, .assign (.var "r" .u64) (.num 0 .int), cont⟩) :=
        scan_token_iteFalse_run hcond
      exact scan_token_append hite (scan_token_assign_ret (scan_token_eval_num E m 0 .int) hcast0)
    have hword : scanTokenWord bs i = 0 :=
      scanTokenAux_word_zero_of_literal hbl hlen hget hcell hbytes (by decide) hzero
    exact ⟨_, _, sRunN_append hs (sRunN_append hstep1 (sRunN_append hstep2 (sRunN_append hcall htail))),
      by rw [hword]; exact scan_token_eval_var (by simp [Env.update])⟩
  · have hne1 : evalExpr E m (.cmp .ne scan_token_r (.num 0 .int)) = .ok (.int 1) := by
      have h := scan_token_eval_ne_zero (m := m) (e := e) hrE (by omega)
      simpa [he0] using h
    have hpE := scan_token_envU_upd_p b o i n e
    have hiE' := scan_token_envU_upd_i b o i n e
    have hnE' := scan_token_envU_upd_n b o i n e
    have hbE' := scan_token_eval_byte (m := m) hpE hiE' hi64
      (scan_token_cell_block_at hbytes hbl) hcell
    have hneA : evalExpr E m (scan_token_byteNe 110) = .ok (.int (1 : Int)) := by
      have h := scan_token_eval_byteNe (m := m) hbE' (k := 110) (by decide)
      simpa using h
    have heqQ : evalExpr E m (scan_token_byteEq 102) = .ok (.int (0 : Int)) := by
      have h := scan_token_eval_byteEq (m := m) hbE' (k := 102) (by decide)
      simpa using h
    have hval : evalExpr E m scan_token_litVal = .ok (.int ((e * 16 + 6 + 1 : Nat) : Int)) := by
      have h := scan_token_litVal_eval (E := E) (m := m) (e := e) (a := 1) (q := 0)
        hrE hneA heqQ (by decide) (by decide) (by rfl) (by rfl)
        (by omega) (by omega) (by decide) (by omega)
      simpa using h
    have hrEqN := scan_token_eval_rEqN (m := m) hrE hnE' (by omega) (by omega)
    by_cases hen : e = n
    · have hrns : evalExpr E m scan_token_rNonScalar = .ok (.int 1) := by
        have hrEqN1 : evalExpr E m scan_token_rEqN = .ok (.int 1) := by simpa [hen] using hrEqN
        unfold scan_token_rNonScalar scan_token_ns
        exact scan_token_orList_one hrEqN1 scanTokenAux_nonScalar
      have hcond : evalCond E m scan_token_litCond = .ok true := by
        unfold scan_token_litCond
        exact scan_token_evalCond_true (scan_token_land_one_one hne1 hrns)
      have hres : e = i + 4 := by
        rw [hee]
        exact scanTokenAux_literalResult_true_val m b o i n (by simpa using hcell) (by rw [← hee]; exact he0)
      obtain ⟨hspan, hreads⟩ := scanTokenAux_literalResult_true_reads m b o i n (by simpa using hcell) (by rw [← hee]; exact hres)
      have hspanb : i + literalBytesTrue.length ≤ bs.length := by
        rw [show literalBytesTrue.length = 4 from rfl]
        rw [← hlen]
        exact hspan
      have hgetlit := scanTokenAux_literal_get_of_reads hbytes hreads hspanb
      have htake := scanTokenAux_take_drop_eq literalBytesTrue hspanb hgetlit
      have hbnd : i + literalBytesTrue.length = bs.length ∨
          ∃ d : UInt8, bs.get? (i + literalBytesTrue.length) = some d ∧ isScalarByte d = false := by
        left
        show i + literalBytesTrue.length = bs.length
        rw [show literalBytesTrue.length = 4 from rfl]
        omega
      have hsc := scanTokenAux_scalarEnd_eq_of_lit_boundary (len := literalBytesTrue.length) rfl hspanb
        hgetlit scanTokenAux_allScalar_true hbnd
      have hrun : runOf bs i = literalBytesTrue := by
        unfold runOf
        rw [hsc, Nat.add_sub_cancel_left]
        exact htake
      have hsce : scalarEnd bs i = e := by
        rw [hsc, hres, show literalBytesTrue.length = 4 from rfl]
      have hword : scanTokenWord bs i = e * 16 + 7 := by
        rw [scanTokenAux_word_true (scanTokenAux_tokenAt_true hget rfl hrun), hsce]
      have htail : SRunN ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩ 2
          (.step ⟨Env.update E "r" (.int ((e * 16 + 6 + 1 : Nat) : Int)), m, shippedProgram, .u64,
            scan_token_retStmt, k⟩) := by
        have hite : SRunN ⟨E, m, shippedProgram, .u64,
            .ite scan_token_litCond (.assign (.var "r" .u64) scan_token_litVal)
              (.assign (.var "r" .u64) (.num 0 .int)), cont⟩ 1
            (.step ⟨E, m, shippedProgram, .u64, .assign (.var "r" .u64) scan_token_litVal, cont⟩) :=
          scan_token_iteTrue_run hcond
        exact scan_token_append hite (scan_token_assign_ret hval (by
          show castVal .u64 .u64 (.int _) = .ok (.int _)
          exact scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)))
      have hw : (e * 16 + 6 + 1 : Nat) = scanTokenWord bs i := by
        rw [hword]
      exact ⟨_, _, sRunN_append hs (sRunN_append hstep1 (sRunN_append hstep2 (sRunN_append hcall htail))),
        by rw [hw]; exact scan_token_eval_var (by simp [Env.update])⟩
    · have hlt : e < n := by omega
      have hblE : e < bs.length := by omega
      have hcellE := hbytes e hblE
      have hbR := scan_token_eval_rByte (m := m) hpE hrE (by omega)
        (scan_token_cell_block_at hbytes hblE) hcellE
      have hrEqN0 : evalExpr E m scan_token_rEqN = .ok (.int 0) := by simpa [hen] using hrEqN
      have hrns := scan_token_eval_orList (m := m) (start := scan_token_rEqN) (p := false)
        (by simpa using hrEqN0) hbR scanTokenAux_nonScalar (by decide)
      have hrns' : evalExpr E m scan_token_rNonScalar =
          .ok (.int (if scanTokenAux_nonScalar.any
            (fun k => decide ((bs.get ⟨e, hblE⟩).toNat = k)) then 1 else 0)) := by
        simpa [scan_token_rNonScalar, scan_token_ns] using hrns
      by_cases hany : scanTokenAux_nonScalar.any
          (fun k => decide ((bs.get ⟨e, hblE⟩).toNat = k)) = true
      · have hrns1 : evalExpr E m scan_token_rNonScalar = .ok (.int 1) := by
          rw [hrns', if_pos hany]
        have hcond : evalCond E m scan_token_litCond = .ok true := by
          unfold scan_token_litCond
          exact scan_token_evalCond_true (scan_token_land_one_one hne1 hrns1)
        have hres : e = i + 4 := by
          rw [hee]
          exact scanTokenAux_literalResult_true_val m b o i n (by simpa using hcell) (by rw [← hee]; exact he0)
        obtain ⟨hspan, hreads⟩ := scanTokenAux_literalResult_true_reads m b o i n (by simpa using hcell) (by rw [← hee]; exact hres)
        have hspanb : i + literalBytesTrue.length ≤ bs.length := by
          rw [show literalBytesTrue.length = 4 from rfl]
          rw [← hlen]
          exact hspan
        have hgetlit := scanTokenAux_literal_get_of_reads hbytes hreads hspanb
        have htake := scanTokenAux_take_drop_eq literalBytesTrue hspanb hgetlit
        have hi_len : i + literalBytesTrue.length = e := by
          rw [show literalBytesTrue.length = 4 from rfl]
          omega
        have hbnd : i + literalBytesTrue.length = bs.length ∨
            ∃ d : UInt8, bs.get? (i + literalBytesTrue.length) = some d ∧ isScalarByte d = false := by
          right
          refine ⟨bs.get ⟨e, hblE⟩, ?_, scanTokenAux_scalar_false_of_any hany⟩
          rw [hi_len]
          simp only [List.get?]
          exact List.getElem?_eq_getElem hblE
        have hsc := scanTokenAux_scalarEnd_eq_of_lit_boundary (len := literalBytesTrue.length) rfl hspanb
          hgetlit scanTokenAux_allScalar_true hbnd
        have hrun : runOf bs i = literalBytesTrue := by
          unfold runOf
          rw [hsc, Nat.add_sub_cancel_left]
          exact htake
        have hsce : scalarEnd bs i = e := by
          rw [hsc, hres, show literalBytesTrue.length = 4 from rfl]
        have hword : scanTokenWord bs i = e * 16 + 7 := by
          rw [scanTokenAux_word_true (scanTokenAux_tokenAt_true hget rfl hrun), hsce]
        have htail : SRunN ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩ 2
            (.step ⟨Env.update E "r" (.int ((e * 16 + 6 + 1 : Nat) : Int)), m, shippedProgram, .u64,
              scan_token_retStmt, k⟩) := by
          have hite : SRunN ⟨E, m, shippedProgram, .u64,
              .ite scan_token_litCond (.assign (.var "r" .u64) scan_token_litVal)
                (.assign (.var "r" .u64) (.num 0 .int)), cont⟩ 1
              (.step ⟨E, m, shippedProgram, .u64, .assign (.var "r" .u64) scan_token_litVal, cont⟩) :=
            scan_token_iteTrue_run hcond
          exact scan_token_append hite (scan_token_assign_ret hval (by
            show castVal .u64 .u64 (.int _) = .ok (.int _)
            exact scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)))
        have hw : (e * 16 + 6 + 1 : Nat) = scanTokenWord bs i := by
          rw [hword]
        exact ⟨_, _, sRunN_append hs (sRunN_append hstep1 (sRunN_append hstep2 (sRunN_append hcall htail))),
          by rw [hw]; exact scan_token_eval_var (by simp [Env.update])⟩
      · have hanyF : scanTokenAux_nonScalar.any
            (fun k => decide ((bs.get ⟨e, hblE⟩).toNat = k)) = false := by
          cases hb : scanTokenAux_nonScalar.any
              (fun k => decide ((bs.get ⟨e, hblE⟩).toNat = k))
          · rfl
          · exact absurd hb hany
        have hrns0 : evalExpr E m scan_token_rNonScalar = .ok (.int 0) := by
          rw [hrns', if_neg hany]
        have hcond : evalCond E m scan_token_litCond = .ok false := by
          unfold scan_token_litCond
          exact scan_token_evalCond_false
            (scan_token_land_one_zero (a := SExpr.cmp .ne scan_token_r (.num 0 .int)) hne1 hrns0)
        have hres : e = i + 4 := by
          rw [hee]
          exact scanTokenAux_literalResult_true_val m b o i n (by simpa using hcell) (by rw [← hee]; exact he0)
        obtain ⟨hspan, hreads⟩ := scanTokenAux_literalResult_true_reads m b o i n (by simpa using hcell) (by rw [← hee]; exact hres)
        have hspanb : i + literalBytesTrue.length ≤ bs.length := by
          rw [show literalBytesTrue.length = 4 from rfl]
          rw [← hlen]
          exact hspan
        have hgetlit := scanTokenAux_literal_get_of_reads hbytes hreads hspanb
        have hscal : isScalarByte (bs.get ⟨e, hblE⟩) = true :=
          scanTokenAux_any_nonScalar_false hanyF
        have hrunne : runOf bs i ≠ literalBytesTrue := by
          intro hrun
          have hl := runOf_length bs i
          rw [hrun] at hl
          rw [show literalBytesTrue.length = 4 from rfl] at hl
          have hsc : scalarEnd bs i = e := by omega
          have hgt := scanTokenAux_scalarEnd_gt_of_prefix (bs := bs) (i := i) (e := e)
            (c := bs.get ⟨e, hblE⟩)
            (by simp only [List.get?]; exact List.getElem?_eq_getElem hblE) hscal (by omega)
            (fun k hk => by
              have hklen : k < literalBytesTrue.length := by
                rw [show literalBytesTrue.length = 4 from rfl]
                omega
              refine ⟨literalBytesTrue.get ⟨k, hklen⟩, ?_,
                scanTokenAux_allScalar_true _ (List.getElem_mem hklen)⟩
              rw [hgetlit k hklen]
              simp only [List.get?]
              exact List.getElem?_eq_getElem hklen)
          omega
        have hword : scanTokenWord bs i = 0 :=
          scanTokenAux_word_none (scanTokenAux_tokenAt_true_none hget rfl hrunne)
        have hcast0 : castVal (SExpr.num 0 STy.int).ty .u64 (.int (0 : Int)) = .ok (.int (0 : Int)) := by
          show castVal .int .u64 (.int (0 : Int)) = .ok (.int (0 : Int))
          exact scan_token_cast_int_u64 (0 : Int) (by decide) (by decide)
        have htail : SRunN ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩ 2
            (.step ⟨Env.update E "r" (.int (0 : Int)), m, shippedProgram, .u64, scan_token_retStmt, k⟩) := by
          have hite : SRunN ⟨E, m, shippedProgram, .u64,
              .ite scan_token_litCond (.assign (.var "r" .u64) scan_token_litVal)
                (.assign (.var "r" .u64) (.num 0 .int)), cont⟩ 1
              (.step ⟨E, m, shippedProgram, .u64, .assign (.var "r" .u64) (.num 0 .int), cont⟩) :=
            scan_token_iteFalse_run hcond
          exact scan_token_append hite (scan_token_assign_ret (scan_token_eval_num E m 0 .int) hcast0)
        exact ⟨_, _, sRunN_append hs (sRunN_append hstep1 (sRunN_append hstep2 (sRunN_append hcall htail))),
          by rw [hword]; exact scan_token_eval_var (by simp [Env.update])⟩

theorem scan_token_arm_literal_false {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some 0x66) :
    ∃ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1, .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) ∧
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hpos : 0 < bs.length := by omega
  have hbl : i < bs.length := by omega
  have hp := scan_token_envU_p b o i n
  have hiE := scan_token_envU_i b o i n
  have hnE := scan_token_envU_n b o i n
  have hcell : m.cell? b (o + i) = some (.byte 0x66) := by
    have := scanTokenAux_bytes_get? hbytes hbl hget
    simpa using this
  have hbE := scan_token_eval_byte (m := m) hp hiE hi64
    (scan_token_cell_block_at hbytes hbl) hcell
  have hf1 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x66 : UInt8).toNat ≠ 91) (by decide)
  have hf2 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x66 : UInt8).toNat ≠ 93) (by decide)
  have hf3 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x66 : UInt8).toNat ≠ 123) (by decide)
  have hf4 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x66 : UInt8).toNat ≠ 125) (by decide)
  have hf5 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x66 : UInt8).toNat ≠ 44) (by decide)
  have hf6 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x66 : UInt8).toNat ≠ 58) (by decide)
  have hf7 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x66 : UInt8).toNat ≠ 34) (by decide)
  obtain ⟨ns, hs⟩ := scan_token_skip_to8 (K := .seq scan_token_retStmt k) hf1 hf2 hf3 hf4 hf5 hf6 hf7
  have hinB := scan_token_eval_inB (m := m) hiE hnE hi64 hn64
  rw [if_pos hi] at hinB
  have hlh := scan_token_litHead_true_of (c := 0x66) (hb := hbE) (hc := by decide)
  have hnum0 := scan_token_numCond_zero_of (c := 0x66) (hinB := hinB) (hb := hbE) (hc := by decide)
  have hcndLitE : evalExpr (scan_token_envU b o i n) m scan_token_cndLit = .ok (.int 1) := by
    unfold scan_token_cndLit
    exact scan_token_land_one_one hinB hlh
  have hcndLit := scan_token_evalCond_true hcndLitE
  let cont : SCont := .seq scan_token_retStmt k
  have hstep1 : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i8, cont⟩ 1
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
        .seq (.call "literal" scan_token_callArgs (some ("r", .u64))) scan_token_litTail, cont⟩) :=
    scan_token_iteTrue_run hcndLit
  have hstep2 : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
      .seq (.call "literal" scan_token_callArgs (some ("r", .u64))) scan_token_litTail, cont⟩ 1
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
        .call "literal" scan_token_callArgs (some ("r", .u64)), .seq scan_token_litTail cont⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  have hpre : literalPre [.ptr b o, .int (i : Int), .int (n : Int)] m :=
    ⟨b, o, i, n, rfl, by omega, hn64, by omega,
      (by rw [hlen]; exact scan_token_bytes_inBounds hbytes hpos),
      fun k hk => ⟨bs.get ⟨k, by omega⟩, hbytes k (by omega)⟩⟩
  obtain ⟨f, v, m2, hfn, hpost, nb, eb, ecb, kwb, hbody, hpass, he, hcast⟩ :=
    literal_run_universal [.ptr b o, .int (i : Int), .int (n : Int)] m
      (.frame (scan_token_envU b o i n) (some ("r", .u64)) .u64 (.seq scan_token_litTail cont)) hpre
  obtain ⟨b2, o2, i2, n2, hargs2, hin2, hn2, hv2, hm2⟩ := hpost
  have hargs2' := hargs2
  simp only [List.cons.injEq, and_true] at hargs2'
  obtain ⟨hbp, hip, hnp⟩ := hargs2'
  have hb2 : b2 = b := (Val.ptr.inj hbp).1.symm
  have ho2 : o2 = o := (Val.ptr.inj hbp).2.symm
  have hi2 : i2 = i := Int.ofNat.inj (Val.int.inj hip).symm
  have hn2 : n2 = n := Int.ofNat.inj (Val.int.inj hnp).symm
  subst b2
  subst o2
  subst i2
  subst n2
  subst m2
  subst v
  let e : Nat := literalResult m b o i n
  have hee : e = literalResult m b o i n := rfl
  have he_le_n : e ≤ n := by
    rw [hee]
    unfold literalResult
    by_cases h1 : i + 4 ≤ n ∧ literalReads m b (o + i) literalBytesNull = true
    · rw [if_pos h1]; omega
    · by_cases h2 : i + 4 ≤ n ∧ literalReads m b (o + i) literalBytesTrue = true
      · rw [if_neg h1, if_pos h2]; omega
      · by_cases h3 : i + 5 ≤ n ∧ literalReads m b (o + i) literalBytesFalse = true
        · rw [if_neg h1, if_neg h2, if_pos h3]; omega
        · rw [if_neg h1, if_neg h2, if_neg h3]; omega
  have he64 : e < 2 ^ 64 := by omega
  have hparams : f.params.map (·.2) = [.ptr .u8, .u64, .u64] := by
    have h : (shippedProgram.lookup "literal").map (fun g => g.params.map (·.2)) =
        some [.ptr .u8, .u64, .u64] := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : f.ret = .u64 := by
    have h : (shippedProgram.lookup "literal").map (fun g => g.ret) = some .u64 := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hargse : evalArgs (scan_token_envU b o i n) m scan_token_callArgs (f.params.map (·.2)) =
      .ok [.ptr b o, .int (i : Int), .int (n : Int)] := by
    rw [hparams]
    exact scan_token_evalArgs_lit b o i n m hi64 hn64
  have hcast2 : castVal f.ret .u64 (.int (e : Int)) = .ok (.int (e : Int)) := by
    rw [hret]
    show castVal .u64 .u64 (.int _) = .ok (.int _)
    exact scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
  obtain ⟨nc, hcallRaw⟩ := sStep_call_body_run_some
    (p := shippedProgram) (fname := "literal") (argsText := scan_token_callArgs)
    (env := scan_token_envU b o i n) (m := m) (retTy := .u64)
    (x := "r") (t := .u64) (rest := scan_token_litTail) (k := cont)
    (vs := [.ptr b o, .int (i : Int), .int (n : Int)])
    (v := .int (e : Int)) (vRet := .int (e : Int)) (v' := .int (e : Int))
    (e := eb) (env' := ecb) (kw := kwb) (m' := m)
    hfn hargse hbody hpass he hcast hcast2
  let E : Env := Env.update (scan_token_envU b o i n) "r" (.int (e : Int))
  have hcall : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
      .call "literal" scan_token_callArgs (some ("r", .u64)), .seq scan_token_litTail cont⟩ nc
      (.step ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩) := hcallRaw
  have hrE : E "r" = some (.int (e : Int)) := by simp [E, Env.update]
  by_cases he0 : e = 0
  · have hzero : literalResult m b o i n = 0 := by simpa [e] using he0
    have hne0 : evalExpr E m (.cmp .ne scan_token_r (.num 0 .int)) = .ok (.int 0) := by
      have h := scan_token_eval_ne_zero (m := m) (e := e) hrE (by omega)
      simpa [he0] using h
    have hcond : evalCond E m scan_token_litCond = .ok false := by
      unfold scan_token_litCond
      exact scan_token_evalCond_false
        (scan_token_land_zero (a := SExpr.cmp .ne scan_token_r (.num 0 .int)) hne0)
    have hcast0 : castVal (SExpr.num 0 STy.int).ty .u64 (.int (0 : Int)) = .ok (.int (0 : Int)) := by
      show castVal .int .u64 (.int (0 : Int)) = .ok (.int (0 : Int))
      exact scan_token_cast_int_u64 (0 : Int) (by decide) (by decide)
    have htail : SRunN ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩ 2
        (.step ⟨Env.update E "r" (.int (0 : Int)), m, shippedProgram, .u64, scan_token_retStmt, k⟩) := by
      have hite : SRunN ⟨E, m, shippedProgram, .u64,
          .ite scan_token_litCond (.assign (.var "r" .u64) scan_token_litVal)
            (.assign (.var "r" .u64) (.num 0 .int)), cont⟩ 1
          (.step ⟨E, m, shippedProgram, .u64, .assign (.var "r" .u64) (.num 0 .int), cont⟩) :=
        scan_token_iteFalse_run hcond
      exact scan_token_append hite (scan_token_assign_ret (scan_token_eval_num E m 0 .int) hcast0)
    have hword : scanTokenWord bs i = 0 :=
      scanTokenAux_word_zero_of_literal hbl hlen hget hcell hbytes (by decide) hzero
    exact ⟨_, _, sRunN_append hs (sRunN_append hstep1 (sRunN_append hstep2 (sRunN_append hcall htail))),
      by rw [hword]; exact scan_token_eval_var (by simp [Env.update])⟩
  · have hne1 : evalExpr E m (.cmp .ne scan_token_r (.num 0 .int)) = .ok (.int 1) := by
      have h := scan_token_eval_ne_zero (m := m) (e := e) hrE (by omega)
      simpa [he0] using h
    have hpE := scan_token_envU_upd_p b o i n e
    have hiE' := scan_token_envU_upd_i b o i n e
    have hnE' := scan_token_envU_upd_n b o i n e
    have hbE' := scan_token_eval_byte (m := m) hpE hiE' hi64
      (scan_token_cell_block_at hbytes hbl) hcell
    have hneA : evalExpr E m (scan_token_byteNe 110) = .ok (.int (1 : Int)) := by
      have h := scan_token_eval_byteNe (m := m) hbE' (k := 110) (by decide)
      simpa using h
    have heqQ : evalExpr E m (scan_token_byteEq 102) = .ok (.int (1 : Int)) := by
      have h := scan_token_eval_byteEq (m := m) hbE' (k := 102) (by decide)
      simpa using h
    have hval : evalExpr E m scan_token_litVal = .ok (.int ((e * 16 + 6 + 2 : Nat) : Int)) := by
      have h := scan_token_litVal_eval (E := E) (m := m) (e := e) (a := 1) (q := 1)
        hrE hneA heqQ (by decide) (by decide) (by rfl) (by rfl)
        (by omega) (by omega) (by decide) (by omega)
      simpa using h
    have hrEqN := scan_token_eval_rEqN (m := m) hrE hnE' (by omega) (by omega)
    by_cases hen : e = n
    · have hrns : evalExpr E m scan_token_rNonScalar = .ok (.int 1) := by
        have hrEqN1 : evalExpr E m scan_token_rEqN = .ok (.int 1) := by simpa [hen] using hrEqN
        unfold scan_token_rNonScalar scan_token_ns
        exact scan_token_orList_one hrEqN1 scanTokenAux_nonScalar
      have hcond : evalCond E m scan_token_litCond = .ok true := by
        unfold scan_token_litCond
        exact scan_token_evalCond_true (scan_token_land_one_one hne1 hrns)
      have hres : e = i + 5 := by
        rw [hee]
        exact scanTokenAux_literalResult_false_val m b o i n (by simpa using hcell) (by rw [← hee]; exact he0)
      obtain ⟨hspan, hreads⟩ := scanTokenAux_literalResult_false_reads m b o i n (by simpa using hcell) (by rw [← hee]; exact hres)
      have hspanb : i + literalBytesFalse.length ≤ bs.length := by
        rw [show literalBytesFalse.length = 5 from rfl]
        rw [← hlen]
        exact hspan
      have hgetlit := scanTokenAux_literal_get_of_reads hbytes hreads hspanb
      have htake := scanTokenAux_take_drop_eq literalBytesFalse hspanb hgetlit
      have hbnd : i + literalBytesFalse.length = bs.length ∨
          ∃ d : UInt8, bs.get? (i + literalBytesFalse.length) = some d ∧ isScalarByte d = false := by
        left
        show i + literalBytesFalse.length = bs.length
        rw [show literalBytesFalse.length = 5 from rfl]
        omega
      have hsc := scanTokenAux_scalarEnd_eq_of_lit_boundary (len := literalBytesFalse.length) rfl hspanb
        hgetlit scanTokenAux_allScalar_false hbnd
      have hrun : runOf bs i = literalBytesFalse := by
        unfold runOf
        rw [hsc, Nat.add_sub_cancel_left]
        exact htake
      have hsce : scalarEnd bs i = e := by
        rw [hsc, hres, show literalBytesFalse.length = 5 from rfl]
      have hword : scanTokenWord bs i = e * 16 + 8 := by
        rw [scanTokenAux_word_false (scanTokenAux_tokenAt_false hget rfl hrun), hsce]
      have htail : SRunN ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩ 2
          (.step ⟨Env.update E "r" (.int ((e * 16 + 6 + 2 : Nat) : Int)), m, shippedProgram, .u64,
            scan_token_retStmt, k⟩) := by
        have hite : SRunN ⟨E, m, shippedProgram, .u64,
            .ite scan_token_litCond (.assign (.var "r" .u64) scan_token_litVal)
              (.assign (.var "r" .u64) (.num 0 .int)), cont⟩ 1
            (.step ⟨E, m, shippedProgram, .u64, .assign (.var "r" .u64) scan_token_litVal, cont⟩) :=
          scan_token_iteTrue_run hcond
        exact scan_token_append hite (scan_token_assign_ret hval (by
          show castVal .u64 .u64 (.int _) = .ok (.int _)
          exact scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)))
      have hw : (e * 16 + 6 + 2 : Nat) = scanTokenWord bs i := by
        rw [hword]
      exact ⟨_, _, sRunN_append hs (sRunN_append hstep1 (sRunN_append hstep2 (sRunN_append hcall htail))),
        by rw [hw]; exact scan_token_eval_var (by simp [Env.update])⟩
    · have hlt : e < n := by omega
      have hblE : e < bs.length := by omega
      have hcellE := hbytes e hblE
      have hbR := scan_token_eval_rByte (m := m) hpE hrE (by omega)
        (scan_token_cell_block_at hbytes hblE) hcellE
      have hrEqN0 : evalExpr E m scan_token_rEqN = .ok (.int 0) := by simpa [hen] using hrEqN
      have hrns := scan_token_eval_orList (m := m) (start := scan_token_rEqN) (p := false)
        (by simpa using hrEqN0) hbR scanTokenAux_nonScalar (by decide)
      have hrns' : evalExpr E m scan_token_rNonScalar =
          .ok (.int (if scanTokenAux_nonScalar.any
            (fun k => decide ((bs.get ⟨e, hblE⟩).toNat = k)) then 1 else 0)) := by
        simpa [scan_token_rNonScalar, scan_token_ns] using hrns
      by_cases hany : scanTokenAux_nonScalar.any
          (fun k => decide ((bs.get ⟨e, hblE⟩).toNat = k)) = true
      · have hrns1 : evalExpr E m scan_token_rNonScalar = .ok (.int 1) := by
          rw [hrns', if_pos hany]
        have hcond : evalCond E m scan_token_litCond = .ok true := by
          unfold scan_token_litCond
          exact scan_token_evalCond_true (scan_token_land_one_one hne1 hrns1)
        have hres : e = i + 5 := by
          rw [hee]
          exact scanTokenAux_literalResult_false_val m b o i n (by simpa using hcell) (by rw [← hee]; exact he0)
        obtain ⟨hspan, hreads⟩ := scanTokenAux_literalResult_false_reads m b o i n (by simpa using hcell) (by rw [← hee]; exact hres)
        have hspanb : i + literalBytesFalse.length ≤ bs.length := by
          rw [show literalBytesFalse.length = 5 from rfl]
          rw [← hlen]
          exact hspan
        have hgetlit := scanTokenAux_literal_get_of_reads hbytes hreads hspanb
        have htake := scanTokenAux_take_drop_eq literalBytesFalse hspanb hgetlit
        have hi_len : i + literalBytesFalse.length = e := by
          rw [show literalBytesFalse.length = 5 from rfl]
          omega
        have hbnd : i + literalBytesFalse.length = bs.length ∨
            ∃ d : UInt8, bs.get? (i + literalBytesFalse.length) = some d ∧ isScalarByte d = false := by
          right
          refine ⟨bs.get ⟨e, hblE⟩, ?_, scanTokenAux_scalar_false_of_any hany⟩
          rw [hi_len]
          simp only [List.get?]
          exact List.getElem?_eq_getElem hblE
        have hsc := scanTokenAux_scalarEnd_eq_of_lit_boundary (len := literalBytesFalse.length) rfl hspanb
          hgetlit scanTokenAux_allScalar_false hbnd
        have hrun : runOf bs i = literalBytesFalse := by
          unfold runOf
          rw [hsc, Nat.add_sub_cancel_left]
          exact htake
        have hsce : scalarEnd bs i = e := by
          rw [hsc, hres, show literalBytesFalse.length = 5 from rfl]
        have hword : scanTokenWord bs i = e * 16 + 8 := by
          rw [scanTokenAux_word_false (scanTokenAux_tokenAt_false hget rfl hrun), hsce]
        have htail : SRunN ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩ 2
            (.step ⟨Env.update E "r" (.int ((e * 16 + 6 + 2 : Nat) : Int)), m, shippedProgram, .u64,
              scan_token_retStmt, k⟩) := by
          have hite : SRunN ⟨E, m, shippedProgram, .u64,
              .ite scan_token_litCond (.assign (.var "r" .u64) scan_token_litVal)
                (.assign (.var "r" .u64) (.num 0 .int)), cont⟩ 1
              (.step ⟨E, m, shippedProgram, .u64, .assign (.var "r" .u64) scan_token_litVal, cont⟩) :=
            scan_token_iteTrue_run hcond
          exact scan_token_append hite (scan_token_assign_ret hval (by
            show castVal .u64 .u64 (.int _) = .ok (.int _)
            exact scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)))
        have hw : (e * 16 + 6 + 2 : Nat) = scanTokenWord bs i := by
          rw [hword]
        exact ⟨_, _, sRunN_append hs (sRunN_append hstep1 (sRunN_append hstep2 (sRunN_append hcall htail))),
          by rw [hw]; exact scan_token_eval_var (by simp [Env.update])⟩
      · have hanyF : scanTokenAux_nonScalar.any
            (fun k => decide ((bs.get ⟨e, hblE⟩).toNat = k)) = false := by
          cases hb : scanTokenAux_nonScalar.any
              (fun k => decide ((bs.get ⟨e, hblE⟩).toNat = k))
          · rfl
          · exact absurd hb hany
        have hrns0 : evalExpr E m scan_token_rNonScalar = .ok (.int 0) := by
          rw [hrns', if_neg hany]
        have hcond : evalCond E m scan_token_litCond = .ok false := by
          unfold scan_token_litCond
          exact scan_token_evalCond_false
            (scan_token_land_one_zero (a := SExpr.cmp .ne scan_token_r (.num 0 .int)) hne1 hrns0)
        have hres : e = i + 5 := by
          rw [hee]
          exact scanTokenAux_literalResult_false_val m b o i n (by simpa using hcell) (by rw [← hee]; exact he0)
        obtain ⟨hspan, hreads⟩ := scanTokenAux_literalResult_false_reads m b o i n (by simpa using hcell) (by rw [← hee]; exact hres)
        have hspanb : i + literalBytesFalse.length ≤ bs.length := by
          rw [show literalBytesFalse.length = 5 from rfl]
          rw [← hlen]
          exact hspan
        have hgetlit := scanTokenAux_literal_get_of_reads hbytes hreads hspanb
        have hscal : isScalarByte (bs.get ⟨e, hblE⟩) = true :=
          scanTokenAux_any_nonScalar_false hanyF
        have hrunne : runOf bs i ≠ literalBytesFalse := by
          intro hrun
          have hl := runOf_length bs i
          rw [hrun] at hl
          rw [show literalBytesFalse.length = 5 from rfl] at hl
          have hsc : scalarEnd bs i = e := by omega
          have hgt := scanTokenAux_scalarEnd_gt_of_prefix (bs := bs) (i := i) (e := e)
            (c := bs.get ⟨e, hblE⟩)
            (by simp only [List.get?]; exact List.getElem?_eq_getElem hblE) hscal (by omega)
            (fun k hk => by
              have hklen : k < literalBytesFalse.length := by
                rw [show literalBytesFalse.length = 5 from rfl]
                omega
              refine ⟨literalBytesFalse.get ⟨k, hklen⟩, ?_,
                scanTokenAux_allScalar_false _ (List.getElem_mem hklen)⟩
              rw [hgetlit k hklen]
              simp only [List.get?]
              exact List.getElem?_eq_getElem hklen)
          omega
        have hword : scanTokenWord bs i = 0 :=
          scanTokenAux_word_none (scanTokenAux_tokenAt_false_none hget rfl hrunne)
        have hcast0 : castVal (SExpr.num 0 STy.int).ty .u64 (.int (0 : Int)) = .ok (.int (0 : Int)) := by
          show castVal .int .u64 (.int (0 : Int)) = .ok (.int (0 : Int))
          exact scan_token_cast_int_u64 (0 : Int) (by decide) (by decide)
        have htail : SRunN ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩ 2
            (.step ⟨Env.update E "r" (.int (0 : Int)), m, shippedProgram, .u64, scan_token_retStmt, k⟩) := by
          have hite : SRunN ⟨E, m, shippedProgram, .u64,
              .ite scan_token_litCond (.assign (.var "r" .u64) scan_token_litVal)
                (.assign (.var "r" .u64) (.num 0 .int)), cont⟩ 1
              (.step ⟨E, m, shippedProgram, .u64, .assign (.var "r" .u64) (.num 0 .int), cont⟩) :=
            scan_token_iteFalse_run hcond
          exact scan_token_append hite (scan_token_assign_ret (scan_token_eval_num E m 0 .int) hcast0)
        exact ⟨_, _, sRunN_append hs (sRunN_append hstep1 (sRunN_append hstep2 (sRunN_append hcall htail))),
          by rw [hword]; exact scan_token_eval_var (by simp [Env.update])⟩

theorem scan_token_arm_literal_null {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some 0x6E) :
    ∃ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1, .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) ∧
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hpos : 0 < bs.length := by omega
  have hbl : i < bs.length := by omega
  have hp := scan_token_envU_p b o i n
  have hiE := scan_token_envU_i b o i n
  have hnE := scan_token_envU_n b o i n
  have hcell : m.cell? b (o + i) = some (.byte 0x6E) := by
    have := scanTokenAux_bytes_get? hbytes hbl hget
    simpa using this
  have hbE := scan_token_eval_byte (m := m) hp hiE hi64
    (scan_token_cell_block_at hbytes hbl) hcell
  have hf1 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x6E : UInt8).toNat ≠ 91) (by decide)
  have hf2 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x6E : UInt8).toNat ≠ 93) (by decide)
  have hf3 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x6E : UInt8).toNat ≠ 123) (by decide)
  have hf4 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x6E : UInt8).toNat ≠ 125) (by decide)
  have hf5 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x6E : UInt8).toNat ≠ 44) (by decide)
  have hf6 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x6E : UInt8).toNat ≠ 58) (by decide)
  have hf7 := scan_token_condF hiE hnE hi64 hn64 hbE (by decide : (0x6E : UInt8).toNat ≠ 34) (by decide)
  obtain ⟨ns, hs⟩ := scan_token_skip_to8 (K := .seq scan_token_retStmt k) hf1 hf2 hf3 hf4 hf5 hf6 hf7
  have hinB := scan_token_eval_inB (m := m) hiE hnE hi64 hn64
  rw [if_pos hi] at hinB
  have hlh := scan_token_litHead_true_of (c := 0x6E) (hb := hbE) (hc := by decide)
  have hnum0 := scan_token_numCond_zero_of (c := 0x6E) (hinB := hinB) (hb := hbE) (hc := by decide)
  have hcndLitE : evalExpr (scan_token_envU b o i n) m scan_token_cndLit = .ok (.int 1) := by
    unfold scan_token_cndLit
    exact scan_token_land_one_one hinB hlh
  have hcndLit := scan_token_evalCond_true hcndLitE
  let cont : SCont := .seq scan_token_retStmt k
  have hstep1 : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i8, cont⟩ 1
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
        .seq (.call "literal" scan_token_callArgs (some ("r", .u64))) scan_token_litTail, cont⟩) :=
    scan_token_iteTrue_run hcndLit
  have hstep2 : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
      .seq (.call "literal" scan_token_callArgs (some ("r", .u64))) scan_token_litTail, cont⟩ 1
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
        .call "literal" scan_token_callArgs (some ("r", .u64)), .seq scan_token_litTail cont⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  have hpre : literalPre [.ptr b o, .int (i : Int), .int (n : Int)] m :=
    ⟨b, o, i, n, rfl, by omega, hn64, by omega,
      (by rw [hlen]; exact scan_token_bytes_inBounds hbytes hpos),
      fun k hk => ⟨bs.get ⟨k, by omega⟩, hbytes k (by omega)⟩⟩
  obtain ⟨f, v, m2, hfn, hpost, nb, eb, ecb, kwb, hbody, hpass, he, hcast⟩ :=
    literal_run_universal [.ptr b o, .int (i : Int), .int (n : Int)] m
      (.frame (scan_token_envU b o i n) (some ("r", .u64)) .u64 (.seq scan_token_litTail cont)) hpre
  obtain ⟨b2, o2, i2, n2, hargs2, hin2, hn2, hv2, hm2⟩ := hpost
  have hargs2' := hargs2
  simp only [List.cons.injEq, and_true] at hargs2'
  obtain ⟨hbp, hip, hnp⟩ := hargs2'
  have hb2 : b2 = b := (Val.ptr.inj hbp).1.symm
  have ho2 : o2 = o := (Val.ptr.inj hbp).2.symm
  have hi2 : i2 = i := Int.ofNat.inj (Val.int.inj hip).symm
  have hn2 : n2 = n := Int.ofNat.inj (Val.int.inj hnp).symm
  subst b2
  subst o2
  subst i2
  subst n2
  subst m2
  subst v
  let e : Nat := literalResult m b o i n
  have hee : e = literalResult m b o i n := rfl
  have he_le_n : e ≤ n := by
    rw [hee]
    unfold literalResult
    by_cases h1 : i + 4 ≤ n ∧ literalReads m b (o + i) literalBytesNull = true
    · rw [if_pos h1]; omega
    · by_cases h2 : i + 4 ≤ n ∧ literalReads m b (o + i) literalBytesTrue = true
      · rw [if_neg h1, if_pos h2]; omega
      · by_cases h3 : i + 5 ≤ n ∧ literalReads m b (o + i) literalBytesFalse = true
        · rw [if_neg h1, if_neg h2, if_pos h3]; omega
        · rw [if_neg h1, if_neg h2, if_neg h3]; omega
  have he64 : e < 2 ^ 64 := by omega
  have hparams : f.params.map (·.2) = [.ptr .u8, .u64, .u64] := by
    have h : (shippedProgram.lookup "literal").map (fun g => g.params.map (·.2)) =
        some [.ptr .u8, .u64, .u64] := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : f.ret = .u64 := by
    have h : (shippedProgram.lookup "literal").map (fun g => g.ret) = some .u64 := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hargse : evalArgs (scan_token_envU b o i n) m scan_token_callArgs (f.params.map (·.2)) =
      .ok [.ptr b o, .int (i : Int), .int (n : Int)] := by
    rw [hparams]
    exact scan_token_evalArgs_lit b o i n m hi64 hn64
  have hcast2 : castVal f.ret .u64 (.int (e : Int)) = .ok (.int (e : Int)) := by
    rw [hret]
    show castVal .u64 .u64 (.int _) = .ok (.int _)
    exact scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)
  obtain ⟨nc, hcallRaw⟩ := sStep_call_body_run_some
    (p := shippedProgram) (fname := "literal") (argsText := scan_token_callArgs)
    (env := scan_token_envU b o i n) (m := m) (retTy := .u64)
    (x := "r") (t := .u64) (rest := scan_token_litTail) (k := cont)
    (vs := [.ptr b o, .int (i : Int), .int (n : Int)])
    (v := .int (e : Int)) (vRet := .int (e : Int)) (v' := .int (e : Int))
    (e := eb) (env' := ecb) (kw := kwb) (m' := m)
    hfn hargse hbody hpass he hcast hcast2
  let E : Env := Env.update (scan_token_envU b o i n) "r" (.int (e : Int))
  have hcall : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
      .call "literal" scan_token_callArgs (some ("r", .u64)), .seq scan_token_litTail cont⟩ nc
      (.step ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩) := hcallRaw
  have hrE : E "r" = some (.int (e : Int)) := by simp [E, Env.update]
  by_cases he0 : e = 0
  · have hzero : literalResult m b o i n = 0 := by simpa [e] using he0
    have hne0 : evalExpr E m (.cmp .ne scan_token_r (.num 0 .int)) = .ok (.int 0) := by
      have h := scan_token_eval_ne_zero (m := m) (e := e) hrE (by omega)
      simpa [he0] using h
    have hcond : evalCond E m scan_token_litCond = .ok false := by
      unfold scan_token_litCond
      exact scan_token_evalCond_false
        (scan_token_land_zero (a := SExpr.cmp .ne scan_token_r (.num 0 .int)) hne0)
    have hcast0 : castVal (SExpr.num 0 STy.int).ty .u64 (.int (0 : Int)) = .ok (.int (0 : Int)) := by
      show castVal .int .u64 (.int (0 : Int)) = .ok (.int (0 : Int))
      exact scan_token_cast_int_u64 (0 : Int) (by decide) (by decide)
    have htail : SRunN ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩ 2
        (.step ⟨Env.update E "r" (.int (0 : Int)), m, shippedProgram, .u64, scan_token_retStmt, k⟩) := by
      have hite : SRunN ⟨E, m, shippedProgram, .u64,
          .ite scan_token_litCond (.assign (.var "r" .u64) scan_token_litVal)
            (.assign (.var "r" .u64) (.num 0 .int)), cont⟩ 1
          (.step ⟨E, m, shippedProgram, .u64, .assign (.var "r" .u64) (.num 0 .int), cont⟩) :=
        scan_token_iteFalse_run hcond
      exact scan_token_append hite (scan_token_assign_ret (scan_token_eval_num E m 0 .int) hcast0)
    have hword : scanTokenWord bs i = 0 :=
      scanTokenAux_word_zero_of_literal hbl hlen hget hcell hbytes (by decide) hzero
    exact ⟨_, _, sRunN_append hs (sRunN_append hstep1 (sRunN_append hstep2 (sRunN_append hcall htail))),
      by rw [hword]; exact scan_token_eval_var (by simp [Env.update])⟩
  · have hne1 : evalExpr E m (.cmp .ne scan_token_r (.num 0 .int)) = .ok (.int 1) := by
      have h := scan_token_eval_ne_zero (m := m) (e := e) hrE (by omega)
      simpa [he0] using h
    have hpE := scan_token_envU_upd_p b o i n e
    have hiE' := scan_token_envU_upd_i b o i n e
    have hnE' := scan_token_envU_upd_n b o i n e
    have hbE' := scan_token_eval_byte (m := m) hpE hiE' hi64
      (scan_token_cell_block_at hbytes hbl) hcell
    have hneA : evalExpr E m (scan_token_byteNe 110) = .ok (.int (0 : Int)) := by
      have h := scan_token_eval_byteNe (m := m) hbE' (k := 110) (by decide)
      simpa using h
    have heqQ : evalExpr E m (scan_token_byteEq 102) = .ok (.int (0 : Int)) := by
      have h := scan_token_eval_byteEq (m := m) hbE' (k := 102) (by decide)
      simpa using h
    have hval : evalExpr E m scan_token_litVal = .ok (.int ((e * 16 + 6 + 0 : Nat) : Int)) := by
      have h := scan_token_litVal_eval (E := E) (m := m) (e := e) (a := 0) (q := 0)
        hrE hneA heqQ (by decide) (by decide) (by rfl) (by rfl)
        (by omega) (by omega) (by decide) (by omega)
      simpa using h
    have hrEqN := scan_token_eval_rEqN (m := m) hrE hnE' (by omega) (by omega)
    by_cases hen : e = n
    · have hrns : evalExpr E m scan_token_rNonScalar = .ok (.int 1) := by
        have hrEqN1 : evalExpr E m scan_token_rEqN = .ok (.int 1) := by simpa [hen] using hrEqN
        unfold scan_token_rNonScalar scan_token_ns
        exact scan_token_orList_one hrEqN1 scanTokenAux_nonScalar
      have hcond : evalCond E m scan_token_litCond = .ok true := by
        unfold scan_token_litCond
        exact scan_token_evalCond_true (scan_token_land_one_one hne1 hrns)
      have hres : e = i + 4 := by
        rw [hee]
        exact scanTokenAux_literalResult_null_val m b o i n (by simpa using hcell) (by rw [← hee]; exact he0)
      obtain ⟨hspan, hreads⟩ := scanTokenAux_literalResult_null_reads m b o i n (by rw [← hee]; exact hres) (by simpa using hcell)
      have hspanb : i + literalBytesNull.length ≤ bs.length := by
        rw [show literalBytesNull.length = 4 from rfl]
        rw [← hlen]
        exact hspan
      have hgetlit := scanTokenAux_literal_get_of_reads hbytes hreads hspanb
      have htake := scanTokenAux_take_drop_eq literalBytesNull hspanb hgetlit
      have hbnd : i + literalBytesNull.length = bs.length ∨
          ∃ d : UInt8, bs.get? (i + literalBytesNull.length) = some d ∧ isScalarByte d = false := by
        left
        show i + literalBytesNull.length = bs.length
        rw [show literalBytesNull.length = 4 from rfl]
        omega
      have hsc := scanTokenAux_scalarEnd_eq_of_lit_boundary (len := literalBytesNull.length) rfl hspanb
        hgetlit scanTokenAux_allScalar_null hbnd
      have hrun : runOf bs i = literalBytesNull := by
        unfold runOf
        rw [hsc, Nat.add_sub_cancel_left]
        exact htake
      have hsce : scalarEnd bs i = e := by
        rw [hsc, hres, show literalBytesNull.length = 4 from rfl]
      have hword : scanTokenWord bs i = e * 16 + 6 := by
        rw [scanTokenAux_word_null (scanTokenAux_tokenAt_null hget rfl hrun), hsce]
      have htail : SRunN ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩ 2
          (.step ⟨Env.update E "r" (.int ((e * 16 + 6 + 0 : Nat) : Int)), m, shippedProgram, .u64,
            scan_token_retStmt, k⟩) := by
        have hite : SRunN ⟨E, m, shippedProgram, .u64,
            .ite scan_token_litCond (.assign (.var "r" .u64) scan_token_litVal)
              (.assign (.var "r" .u64) (.num 0 .int)), cont⟩ 1
            (.step ⟨E, m, shippedProgram, .u64, .assign (.var "r" .u64) scan_token_litVal, cont⟩) :=
          scan_token_iteTrue_run hcond
        exact scan_token_append hite (scan_token_assign_ret hval (by
          show castVal .u64 .u64 (.int _) = .ok (.int _)
          exact scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)))
      have hw : (e * 16 + 6 + 0 : Nat) = scanTokenWord bs i := by
        rw [hword]
      exact ⟨_, _, sRunN_append hs (sRunN_append hstep1 (sRunN_append hstep2 (sRunN_append hcall htail))),
        by rw [hw]; exact scan_token_eval_var (by simp [Env.update])⟩
    · have hlt : e < n := by omega
      have hblE : e < bs.length := by omega
      have hcellE := hbytes e hblE
      have hbR := scan_token_eval_rByte (m := m) hpE hrE (by omega)
        (scan_token_cell_block_at hbytes hblE) hcellE
      have hrEqN0 : evalExpr E m scan_token_rEqN = .ok (.int 0) := by simpa [hen] using hrEqN
      have hrns := scan_token_eval_orList (m := m) (start := scan_token_rEqN) (p := false)
        (by simpa using hrEqN0) hbR scanTokenAux_nonScalar (by decide)
      have hrns' : evalExpr E m scan_token_rNonScalar =
          .ok (.int (if scanTokenAux_nonScalar.any
            (fun k => decide ((bs.get ⟨e, hblE⟩).toNat = k)) then 1 else 0)) := by
        simpa [scan_token_rNonScalar, scan_token_ns] using hrns
      by_cases hany : scanTokenAux_nonScalar.any
          (fun k => decide ((bs.get ⟨e, hblE⟩).toNat = k)) = true
      · have hrns1 : evalExpr E m scan_token_rNonScalar = .ok (.int 1) := by
          rw [hrns', if_pos hany]
        have hcond : evalCond E m scan_token_litCond = .ok true := by
          unfold scan_token_litCond
          exact scan_token_evalCond_true (scan_token_land_one_one hne1 hrns1)
        have hres : e = i + 4 := by
          rw [hee]
          exact scanTokenAux_literalResult_null_val m b o i n (by simpa using hcell) (by rw [← hee]; exact he0)
        obtain ⟨hspan, hreads⟩ := scanTokenAux_literalResult_null_reads m b o i n (by rw [← hee]; exact hres) (by simpa using hcell)
        have hspanb : i + literalBytesNull.length ≤ bs.length := by
          rw [show literalBytesNull.length = 4 from rfl]
          rw [← hlen]
          exact hspan
        have hgetlit := scanTokenAux_literal_get_of_reads hbytes hreads hspanb
        have htake := scanTokenAux_take_drop_eq literalBytesNull hspanb hgetlit
        have hi_len : i + literalBytesNull.length = e := by
          rw [show literalBytesNull.length = 4 from rfl]
          omega
        have hbnd : i + literalBytesNull.length = bs.length ∨
            ∃ d : UInt8, bs.get? (i + literalBytesNull.length) = some d ∧ isScalarByte d = false := by
          right
          refine ⟨bs.get ⟨e, hblE⟩, ?_, scanTokenAux_scalar_false_of_any hany⟩
          rw [hi_len]
          simp only [List.get?]
          exact List.getElem?_eq_getElem hblE
        have hsc := scanTokenAux_scalarEnd_eq_of_lit_boundary (len := literalBytesNull.length) rfl hspanb
          hgetlit scanTokenAux_allScalar_null hbnd
        have hrun : runOf bs i = literalBytesNull := by
          unfold runOf
          rw [hsc, Nat.add_sub_cancel_left]
          exact htake
        have hsce : scalarEnd bs i = e := by
          rw [hsc, hres, show literalBytesNull.length = 4 from rfl]
        have hword : scanTokenWord bs i = e * 16 + 6 := by
          rw [scanTokenAux_word_null (scanTokenAux_tokenAt_null hget rfl hrun), hsce]
        have htail : SRunN ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩ 2
            (.step ⟨Env.update E "r" (.int ((e * 16 + 6 + 0 : Nat) : Int)), m, shippedProgram, .u64,
              scan_token_retStmt, k⟩) := by
          have hite : SRunN ⟨E, m, shippedProgram, .u64,
              .ite scan_token_litCond (.assign (.var "r" .u64) scan_token_litVal)
                (.assign (.var "r" .u64) (.num 0 .int)), cont⟩ 1
              (.step ⟨E, m, shippedProgram, .u64, .assign (.var "r" .u64) scan_token_litVal, cont⟩) :=
            scan_token_iteTrue_run hcond
          exact scan_token_append hite (scan_token_assign_ret hval (by
            show castVal .u64 .u64 (.int _) = .ok (.int _)
            exact scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by omega)))
        have hw : (e * 16 + 6 + 0 : Nat) = scanTokenWord bs i := by
          rw [hword]
        exact ⟨_, _, sRunN_append hs (sRunN_append hstep1 (sRunN_append hstep2 (sRunN_append hcall htail))),
          by rw [hw]; exact scan_token_eval_var (by simp [Env.update])⟩
      · have hanyF : scanTokenAux_nonScalar.any
            (fun k => decide ((bs.get ⟨e, hblE⟩).toNat = k)) = false := by
          cases hb : scanTokenAux_nonScalar.any
              (fun k => decide ((bs.get ⟨e, hblE⟩).toNat = k))
          · rfl
          · exact absurd hb hany
        have hrns0 : evalExpr E m scan_token_rNonScalar = .ok (.int 0) := by
          rw [hrns', if_neg hany]
        have hcond : evalCond E m scan_token_litCond = .ok false := by
          unfold scan_token_litCond
          exact scan_token_evalCond_false
            (scan_token_land_one_zero (a := SExpr.cmp .ne scan_token_r (.num 0 .int)) hne1 hrns0)
        have hres : e = i + 4 := by
          rw [hee]
          exact scanTokenAux_literalResult_null_val m b o i n (by simpa using hcell) (by rw [← hee]; exact he0)
        obtain ⟨hspan, hreads⟩ := scanTokenAux_literalResult_null_reads m b o i n (by rw [← hee]; exact hres) (by simpa using hcell)
        have hspanb : i + literalBytesNull.length ≤ bs.length := by
          rw [show literalBytesNull.length = 4 from rfl]
          rw [← hlen]
          exact hspan
        have hgetlit := scanTokenAux_literal_get_of_reads hbytes hreads hspanb
        have hscal : isScalarByte (bs.get ⟨e, hblE⟩) = true :=
          scanTokenAux_any_nonScalar_false hanyF
        have hrunne : runOf bs i ≠ literalBytesNull := by
          intro hrun
          have hl := runOf_length bs i
          rw [hrun] at hl
          rw [show literalBytesNull.length = 4 from rfl] at hl
          have hsc : scalarEnd bs i = e := by omega
          have hgt := scanTokenAux_scalarEnd_gt_of_prefix (bs := bs) (i := i) (e := e)
            (c := bs.get ⟨e, hblE⟩)
            (by simp only [List.get?]; exact List.getElem?_eq_getElem hblE) hscal (by omega)
            (fun k hk => by
              have hklen : k < literalBytesNull.length := by
                rw [show literalBytesNull.length = 4 from rfl]
                omega
              refine ⟨literalBytesNull.get ⟨k, hklen⟩, ?_,
                scanTokenAux_allScalar_null _ (List.getElem_mem hklen)⟩
              rw [hgetlit k hklen]
              simp only [List.get?]
              exact List.getElem?_eq_getElem hklen)
          omega
        have hword : scanTokenWord bs i = 0 :=
          scanTokenAux_word_none (scanTokenAux_tokenAt_null_none hget rfl hrunne)
        have hcast0 : castVal (SExpr.num 0 STy.int).ty .u64 (.int (0 : Int)) = .ok (.int (0 : Int)) := by
          show castVal .int .u64 (.int (0 : Int)) = .ok (.int (0 : Int))
          exact scan_token_cast_int_u64 (0 : Int) (by decide) (by decide)
        have htail : SRunN ⟨E, m, shippedProgram, .u64, scan_token_litTail, cont⟩ 2
            (.step ⟨Env.update E "r" (.int (0 : Int)), m, shippedProgram, .u64, scan_token_retStmt, k⟩) := by
          have hite : SRunN ⟨E, m, shippedProgram, .u64,
              .ite scan_token_litCond (.assign (.var "r" .u64) scan_token_litVal)
                (.assign (.var "r" .u64) (.num 0 .int)), cont⟩ 1
              (.step ⟨E, m, shippedProgram, .u64, .assign (.var "r" .u64) (.num 0 .int), cont⟩) :=
            scan_token_iteFalse_run hcond
          exact scan_token_append hite (scan_token_assign_ret (scan_token_eval_num E m 0 .int) hcast0)
        exact ⟨_, _, sRunN_append hs (sRunN_append hstep1 (sRunN_append hstep2 (sRunN_append hcall htail))),
          by rw [hword]; exact scan_token_eval_var (by simp [Env.update])⟩

theorem scan_token_arm_literal {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont} {c : UInt8}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some c) (hhead : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E) :
    ∃ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1, .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) ∧
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) := by
  rcases hhead with rfl | rfl | rfl
  · exact scan_token_arm_literal_true hi hlen h8 hbytes hget
  · exact scan_token_arm_literal_false hi hlen h8 hbytes hget
  · exact scan_token_arm_literal_null hi hlen h8 hbytes hget

/-! ## Prefix, packaging and the universal run -/

open Sealean (Val Mem Block Offset Env Fault Chunk Alloc)
open Sealean.Json
open Sealean.Json.Walk
open Sealean.Examples
open Sealean.Contracts

theorem scan_token_prefix {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont} :
    SRunN ⟨scan_token_env b o i n, m, shippedProgram, .u64, scan_token_body, k⟩ 3
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1,
        .seq scan_token_retStmt k⟩) := by
  have h1 : SRunN ⟨scan_token_env b o i n, m, shippedProgram, .u64, scan_token_body, k⟩ 1
      (.step ⟨scan_token_env b o i n, m, shippedProgram, .u64,
        .decl "r" .u64 (.num 0 .int), .seq (.seq scan_token_big scan_token_retStmt) k⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  have hcast0 : castVal (SExpr.num 0 STy.int).ty .u64 (.int (0 : Int)) = .ok (.int (0 : Int)) := by
    show castVal .int .u64 (.int (0 : Int)) = .ok (.int (0 : Int))
    exact scan_token_cast_int_u64 (0 : Int) (by decide) (by decide)
  have h2 : SRunN ⟨scan_token_env b o i n, m, shippedProgram, .u64,
      .decl "r" .u64 (.num 0 .int), .seq (.seq scan_token_big scan_token_retStmt) k⟩ 1
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
        .seq scan_token_big scan_token_retStmt, k⟩) :=
    SRunN.step (SStep.declOk (v := .int 0) (v' := .int 0) (by rfl) hcast0 SResume.seq)
      (SRunN.zero _)
  have h3 : SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64,
      .seq scan_token_big scan_token_retStmt, k⟩ 1
      (.step ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1,
        .seq scan_token_retStmt k⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  simpa [show scan_token_big = scan_token_i1 from rfl] using
    (sRunN_append h1 (sRunN_append h2 h3))


theorem scan_token_word_lt {bs : Bytes} (h30 : bs.length < 2 ^ 30) (i : Nat) :
    scanTokenWord bs i < 2 ^ 64 := by
  unfold scanTokenWord
  cases h : tokenAt bs i with
  | none => decide
  | some tk =>
      have h1 : tk.stop ≤ 2 ^ 30 - 1 := by
        have hle := tokenAt_stop_le h
        omega
      have h2 : kindTag tk.kind ≤ 15 := by
        have hlt := kindTag_lt tk.kind
        omega
      have h3 : tk.stop * 16 ≤ (2 ^ 30 - 1) * 16 := Nat.mul_le_mul_right 16 h1
      have h4 : tk.stop * 16 + kindTag tk.kind ≤ (2 ^ 30 - 1) * 16 + 15 :=
        Nat.add_le_add h3 h2
      have h5 : (2 ^ 30 - 1) * 16 + 15 < 2 ^ 64 := by decide
      exact Nat.lt_of_le_of_lt h4 h5

theorem scan_token_pack {b o i n : Nat} {bs : Bytes} {m : Mem} {k : SCont}
    (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Sealean.Contracts.Assertion.bytes b o bs).holds m)
    (f : SFunc) (hfn : shippedProgram.lookup "scan_token" = some f)
    (hparams : f.params = scan_token_params) (hret : f.ret = .u64)
    (hbody : f.body = scan_token_body) :
    ∀ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1,
        .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) →
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) →
      BodyRun shippedProgram f [.ptr b o, .int (i : Int), .int (n : Int)] m k
        (.int (scanTokenWord bs i : Int)) m := by
  intro nr env' hrun he
  have hpre := scan_token_prefix (b := b) (o := o) (i := i) (n := n) (bs := bs) (m := m) (k := k)
  have hfull := sRunN_append hpre hrun
  have hcast : castVal scan_token_r.ty f.ret (.int (scanTokenWord bs i : Int)) =
      .ok (.int (scanTokenWord bs i : Int)) := by
    rw [hret]
    show castVal .u64 .u64 (.int _) = .ok (.int _)
    exact scan_token_cast_u64_u64 _ (Int.natCast_nonneg _) (by
      have h := scan_token_word_lt (bs := bs) (by rw [← hlen]; exact h8) i
      omega)
  exact BodyRun_of_ret (e := scan_token_r) (by
    simpa [hparams, hret, hbody, scan_token_env, scan_token_retStmt] using hfull) (fun h => h) he hcast

theorem scan_token_run_universal :
    ∀ (args : List Val) (m : Mem) (k : SCont), scanTokenPre args m →
      ∃ (f : SFunc) (v : Val) (m' : Mem),
        shippedProgram.lookup "scan_token" = some f ∧
          scanTokenPost args m v m' ∧ BodyRun shippedProgram f args m k v m' := by
  intro args m k hpre
  obtain ⟨b, o, i, n, bs, hargs, hile, hlen, h8, hbytes⟩ := hpre
  subst hargs
  obtain ⟨f, hfn⟩ : ∃ g, shippedProgram.lookup "scan_token" = some g := ⟨_, rfl⟩
  have hparams : f.params = scan_token_params := by
    have h : (shippedProgram.lookup "scan_token").map (fun g => g.params) = some scan_token_params := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : f.ret = .u64 := by
    have h : (shippedProgram.lookup "scan_token").map (fun g => g.ret) = some .u64 := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : f.body = scan_token_body := by
    rw [show f.body = bodyOf shippedProgram "scan_token" from by simp [bodyOf, hfn],
      scan_token_body_eq]
  have hpack := scan_token_pack (b := b) (o := o) (i := i) (n := n) (bs := bs) (m := m) (k := k)
    hlen h8 hbytes f hfn hparams hret hbody
  have finish : ∀ (nr : Nat) (env' : Env),
      SRunN ⟨scan_token_envU b o i n, m, shippedProgram, .u64, scan_token_i1,
        .seq scan_token_retStmt k⟩ nr
        (.step ⟨env', m, shippedProgram, .u64, scan_token_retStmt, k⟩) →
      evalExpr env' m scan_token_r = .ok (.int (scanTokenWord bs i : Int)) →
      ∃ (f' : SFunc) (v : Val) (m' : Mem),
        shippedProgram.lookup "scan_token" = some f' ∧
          scanTokenPost [.ptr b o, .int (i : Int), .int (n : Int)] m v m' ∧
          BodyRun shippedProgram f' [.ptr b o, .int (i : Int), .int (n : Int)] m k v m' := by
    intro nr env' hr he
    exact ⟨f, .int (scanTokenWord bs i : Int), m, hfn,
      ⟨b, o, i, n, bs, rfl, hlen, hbytes, rfl, rfl⟩, hpack nr env' hr he⟩
  by_cases hin : i < n
  · have hbl : i < bs.length := by omega
    have hget : bs.get? i = some (bs.get ⟨i, hbl⟩) := by
      simp only [List.get?]
      exact List.getElem?_eq_getElem hbl
    let c := bs.get ⟨i, hbl⟩
    have hget' : bs.get? i = some c := hget
    by_cases h91 : c = 0x5B
    · have hg : bs.get? i = some 0x5B := by simpa [h91] using hget'
      obtain ⟨nr, env', hr, he⟩ := scan_token_arm_91 hin hlen h8 hbytes hg
      exact finish nr env' hr he
    by_cases h93 : c = 0x5D
    · have hg : bs.get? i = some 0x5D := by simpa [h93] using hget'
      obtain ⟨nr, env', hr, he⟩ := scan_token_arm_93 hin hlen h8 hbytes hg
      exact finish nr env' hr he
    by_cases h123 : c = 0x7B
    · have hg : bs.get? i = some 0x7B := by simpa [h123] using hget'
      obtain ⟨nr, env', hr, he⟩ := scan_token_arm_123 hin hlen h8 hbytes hg
      exact finish nr env' hr he
    by_cases h125 : c = 0x7D
    · have hg : bs.get? i = some 0x7D := by simpa [h125] using hget'
      obtain ⟨nr, env', hr, he⟩ := scan_token_arm_125 hin hlen h8 hbytes hg
      exact finish nr env' hr he
    by_cases h44 : c = 0x2C
    · have hg : bs.get? i = some 0x2C := by simpa [h44] using hget'
      obtain ⟨nr, env', hr, he⟩ := scan_token_arm_44 hin hlen h8 hbytes hg
      exact finish nr env' hr he
    by_cases h58 : c = 0x3A
    · have hg : bs.get? i = some 0x3A := by simpa [h58] using hget'
      obtain ⟨nr, env', hr, he⟩ := scan_token_arm_58 hin hlen h8 hbytes hg
      exact finish nr env' hr he
    by_cases h22 : c = 0x22
    · have hg : bs.get? i = some 0x22 := by simpa [h22] using hget'
      obtain ⟨nr, env', hr, he⟩ := scan_token_arm_string hin hlen h8 hbytes hg
      exact finish nr env' hr he
    by_cases hlit : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E
    · obtain ⟨nr, env', hr, he⟩ := scan_token_arm_literal hin hlen h8 hbytes hget' hlit
      exact finish nr env' hr he
    by_cases hnum : (c == 0x2D || isDigitByte c) = true
    · obtain ⟨nr, env', hr, he⟩ := scan_token_arm_number hin hlen h8 hbytes hget' hnum
      exact finish nr env' hr he
    · have hn91 : c.toNat ≠ 91 := fun hh => h91 (UInt8.toNat_inj.mp (by rw [hh]; decide))
      have hn93 : c.toNat ≠ 93 := fun hh => h93 (UInt8.toNat_inj.mp (by rw [hh]; decide))
      have hn123 : c.toNat ≠ 123 := fun hh => h123 (UInt8.toNat_inj.mp (by rw [hh]; decide))
      have hn125 : c.toNat ≠ 125 := fun hh => h125 (UInt8.toNat_inj.mp (by rw [hh]; decide))
      have hn44 : c.toNat ≠ 44 := fun hh => h44 (UInt8.toNat_inj.mp (by rw [hh]; decide))
      have hn58 : c.toNat ≠ 58 := fun hh => h58 (UInt8.toNat_inj.mp (by rw [hh]; decide))
      have hn116 : c.toNat ≠ 116 :=
        fun hh => hlit (Or.inl (UInt8.toNat_inj.mp (by rw [hh]; decide)))
      have hn102 : c.toNat ≠ 102 :=
        fun hh => hlit (Or.inr (Or.inl (UInt8.toNat_inj.mp (by rw [hh]; decide))))
      have hn110 : c.toNat ≠ 110 :=
        fun hh => hlit (Or.inr (Or.inr (UInt8.toNat_inj.mp (by rw [hh]; decide))))
      have hquote : isQuoteB c = false := by
        have h : (c == 0x22) = false := by
          cases hb : (c == 0x22)
          · rfl
          · exact absurd (beq_iff_eq.mp hb) h22
        unfold isQuoteB Sealean.Json.Stage1.isQuote
        exact h
      have hnumF : (c == 0x2D || isDigitByte c) = false := by
        cases hb : (c == 0x2D || isDigitByte c)
        · rfl
        · exact absurd hb hnum
      obtain ⟨nr, env', hr, he⟩ := scan_token_arm_other hin hlen h8 hbytes hget'
        hn91 hn93 hn123 hn125 hn44 hn58 hquote hn116 hn102 hn110 hnumF
      exact finish nr env' hr he
  · obtain ⟨nr, env', hr, he⟩ := scan_token_arm_none hin hile hlen
    exact finish nr env' hr he


section JsonLexUniversal

open Sealean.Json.Walk
open Sealean.C.Source.Fragment
open Sealean.Contracts

open Sealean.Contracts

/-- The lexer's local environment: the four parameters and the three locals. -/
def json_lexEnv (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) : Env :=
  fun y =>
    if y = "data" then some (.ptr db do')
    else if y = "n" then some (.int (n : Int))
    else if y = "tape" then some (.ptr tb to')
    else if y = "cap" then some (.int (cap : Int))
    else if y = "i" then some (.int (i : Int))
    else if y = "k" then some (.int (k : Int))
    else if y = "r" then some (.int (r : Int))
    else none

@[simp] theorem json_lexEnv_data (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    json_lexEnv db tb do' to' i n cap k r "data" = some (.ptr db do') := by
  simp [json_lexEnv]

@[simp] theorem json_lexEnv_n (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    json_lexEnv db tb do' to' i n cap k r "n" = some (.int (n : Int)) := by
  simp [json_lexEnv]

@[simp] theorem json_lexEnv_tape (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    json_lexEnv db tb do' to' i n cap k r "tape" = some (.ptr tb to') := by
  simp [json_lexEnv]

@[simp] theorem json_lexEnv_cap (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    json_lexEnv db tb do' to' i n cap k r "cap" = some (.int (cap : Int)) := by
  simp [json_lexEnv]

@[simp] theorem json_lexEnv_i (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    json_lexEnv db tb do' to' i n cap k r "i" = some (.int (i : Int)) := by
  simp [json_lexEnv]

@[simp] theorem json_lexEnv_k (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    json_lexEnv db tb do' to' i n cap k r "k" = some (.int (k : Int)) := by
  simp [json_lexEnv]

@[simp] theorem json_lexEnv_r (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    json_lexEnv db tb do' to' i n cap k r "r" = some (.int (r : Int)) := by
  simp [json_lexEnv]

theorem json_lexEnv_update_i (db tb : Block) (do' to' : Offset) (i n cap k r i' : Nat) :
    (json_lexEnv db tb do' to' i n cap k r).update "i" (.int i') =
      json_lexEnv db tb do' to' i' n cap k r := by
  funext y
  by_cases hy : y = "i"
  · subst hy
    simp [json_lexEnv, Env.update]
  · simp [json_lexEnv, Env.update, hy]

theorem json_lexEnv_update_k (db tb : Block) (do' to' : Offset) (i n cap k r k' : Nat) :
    (json_lexEnv db tb do' to' i n cap k r).update "k" (.int k') =
      json_lexEnv db tb do' to' i n cap k' r := by
  funext y
  by_cases hy : y = "k"
  · subst hy
    simp [json_lexEnv, Env.update]
  · simp [json_lexEnv, Env.update, hy]

theorem json_lexEnv_update_r (db tb : Block) (do' to' : Offset) (i n cap k r r' : Nat) :
    (json_lexEnv db tb do' to' i n cap k r).update "r" (.int r') =
      json_lexEnv db tb do' to' i n cap k r' := by
  funext y
  by_cases hy : y = "r"
  · subst hy
    simp [json_lexEnv, Env.update]
  · simp [json_lexEnv, Env.update, hy]

/-! ## Store and run invariance for bounds -/

/-- Storing through a heap lvalue preserves every range's in-bounds predicate. -/
theorem json_lex_storeLValue_inBounds {env : Env} {m : Mem} {lv : SLValue} {src : STy}
    {v : Val} {m' : Mem} (h : storeLValue env m lv src v = .ok m') :
    ∀ (b : Block) (o len : Nat), m'.inBounds b o len = m.inBounds b o len := by
  unfold storeLValue at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · exact (store_inBounds_writable h).1

/-- One continuing source step preserves every range's in-bounds predicate. -/
theorem json_lex_SStep_inBounds {s s' : SState} (h : SStep s (.step s')) :
    ∀ (b : Block) (o len : Nat),
      s'.mem.inBounds b o len = s.mem.inBounds b o len := by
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
      exact json_lex_storeLValue_inBounds hs b o len
  | iteTrue hc => rfl
  | iteFalse hc => rfl
  | loopEnter hres =>
      exact (SResume_mem_step hres rfl) ▸ rfl
  | retNone hrt hres =>
      exact (SResumeRet_mem_step hres rfl) ▸ rfl
  | retSome he hc hres =>
      exact (SResumeRet_mem_step hres rfl) ▸ rfl
  | call hfn hargs => rfl

/-- A finite source run to a state preserves every range's in-bounds predicate. -/
theorem json_lex_SRunN_inBounds {n : Nat} {s s' : SState}
    (h : SRunN s n (.step s')) :
    ∀ (b : Block) (o len : Nat),
      s'.mem.inBounds b o len = s.mem.inBounds b o len := by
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
          exact (ih ht b o len).trans (json_lex_SStep_inBounds hstep b o len)

/-- `n` loop iterations by a decreasing measure. -/
theorem json_lex_loop_by_measure {p : Program} {rt : STy} {c : SExpr} {body : SStmt}
    {k : SCont} (P : Nat → Env → Mem → Prop)
    (hiter : ∀ j env m, P j env m →
      ((∃ (n : Nat) (env' : Env) (m' : Mem),
          SRunN ⟨env, m, p, rt, body, .loop c body k⟩ n
            (.step ⟨env', m', p, rt, body, .loop c body k⟩) ∧ P (j - 1) env' m') ∨
        (∃ (n : Nat) (o : SOutcome),
          SRunN ⟨env, m, p, rt, body, .loop c body k⟩ n o)))
    (hpos : ∀ j env m, P j env m → 0 < j) :
    ∀ j env m, P j env m →
      ∃ (n : Nat) (o : SOutcome), SRunN ⟨env, m, p, rt, body, .loop c body k⟩ n o := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro env m hj
      rcases hiter j env m hj with ⟨n, env', m', hrun, hP⟩ | ⟨n, o, hrun⟩
      · have hjpos := hpos j env m hj
        obtain ⟨n', o, hrun'⟩ := ih (j - 1) (by omega) env' m' hP
        exact ⟨n + n', o, sRunN_append hrun hrun'⟩
      · exact ⟨n, o, hrun⟩

/-! The emitted body -/

def json_lexLoad : SExpr := .index (.var "data" (.ptr .u8)) (.var "i" .u64) .u8

def json_lexOuterCond : SExpr := .cmp .lt (.var "i" .u64) (.var "n" .u64)

def json_lexWsCond : SExpr :=
  .land (.cmp .lt (.var "i" .u64) (.var "n" .u64))
    (.lor (.lor (.lor (.cmp .eq json_lexLoad (.num 32 .int))
                      (.cmp .eq json_lexLoad (.num 9 .int)))
                (.cmp .eq json_lexLoad (.num 10 .int)))
          (.cmp .eq json_lexLoad (.num 13 .int)))

def json_lexWsBody : SStmt :=
  .assign (.var "i" .u64) (.arith .add (.var "i" .u64) (.num 1 .int) .u64)

def json_lexZeroCond : SExpr := .cmp .eq (.var "r" .u64) (.num 0 .int)

def json_lexCapCond : SExpr :=
  .cmp .ge (.arith .add (.var "k" .u64) (.num 2 .int) .u64) (.var "cap" .u64)

def json_lexRecordWord : SExpr :=
  .arith .add
    (.arith .add (.arith .mod (.var "r" .u64) (.num 16 .int) .u64)
      (.arith .mul (.var "i" .u64) (.num 16 .int) .u64) .u64)
    (.arith .mul (.arith .div (.var "r" .u64) (.num 16 .int) .u64)
      (.num 17179869184 .long) .u64) .u64

def json_lexScanCall : SStmt :=
  .call "scan_token"
    [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some ("r", .u64))

def json_lexIncK : SStmt :=
  .assign (.var "k" .u64) (.arith .add (.var "k" .u64) (.num 1 .int) .u64)

def json_lexSetI : SStmt :=
  .assign (.var "i" .u64) (.arith .div (.var "r" .u64) (.num 16 .int) .u64)

def json_lexRecordStore : SStmt :=
  .assign (.index (.var "tape" (.ptr .u64))
      (.arith .add (.num 2 .int) (.var "k" .u64) .u64) .u64) json_lexRecordWord

def json_lexZeroRetExpr : SExpr := .arith .add
  (.arith .mul (.var "k" .u64) (.num 16 .int) .u64) (.num 1 .int) .u64

def json_lexCapRetExpr : SExpr := .arith .add
  (.arith .mul (.var "k" .u64) (.num 16 .int) .u64) (.num 4 .int) .u64

def json_lexZeroTest : SStmt := .ite json_lexZeroCond (.ret (some json_lexZeroRetExpr)) .skip

def json_lexCapTest : SStmt := .ite json_lexCapCond (.ret (some json_lexCapRetExpr)) .skip

def json_lexAfterScan : SStmt :=
  .seq json_lexZeroTest
    (.seq json_lexCapTest
      (.seq json_lexRecordStore (.seq json_lexIncK json_lexSetI)))

def json_lexBlock : SStmt := .seq json_lexScanCall json_lexAfterScan

def json_lexOuterBody : SStmt :=
  .seq (.loop json_lexWsCond json_lexWsBody) (.ite json_lexOuterCond json_lexBlock .skip)

def json_lexRetExpr : SExpr := .arith .mul (.var "k" .u64) (.num 16 .int) .u64

def json_lexBody : SStmt :=
  .seq (.decl "i" .u64 (.num 0 .int))
    (.seq (.decl "k" .u64 (.num 0 .int))
      (.seq (.decl "r" .u64 (.num 0 .int))
        (.seq (.loop json_lexOuterCond json_lexOuterBody) (.ret (some json_lexRetExpr)))))

def json_lexParamsEnv (db tb : Block) (do' to' : Offset) (n cap : Nat) : Env :=
  fun y =>
    if y = "data" then some (.ptr db do')
    else if y = "n" then some (.int (n : Int))
    else if y = "tape" then some (.ptr tb to')
    else if y = "cap" then some (.int (cap : Int))
    else none

theorem json_lex_bindParams_lex (db tb : Block) (do' to' : Offset) (n cap : Nat) :
    bindParams lexParams [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] =
      json_lexParamsEnv db tb do' to' n cap := by
  funext y
  by_cases h1 : y = "data"
  · subst h1; simp [bindParams, lexParams, json_lexParamsEnv]
  by_cases h2 : y = "n"
  · subst h2; simp [bindParams, lexParams, json_lexParamsEnv, h1]
  by_cases h3 : y = "tape"
  · subst h3; simp [bindParams, lexParams, json_lexParamsEnv, h1, h2]
  by_cases h4 : y = "cap"
  · subst h4; simp [bindParams, lexParams, json_lexParamsEnv, h1, h2, h3]
  simp [bindParams, lexParams, json_lexParamsEnv, h1, h2, h3, h4]

theorem json_lexParamsEnv_to_env (db tb : Block) (do' to' : Offset) (n cap : Nat) :
    (((json_lexParamsEnv db tb do' to' n cap).update "i" (.int 0)).update "k"
      (.int 0)).update "r" (.int 0) =
      json_lexEnv db tb do' to' 0 n cap 0 0 := by
  funext y
  by_cases h1 : y = "data"
  · subst h1; simp [json_lexParamsEnv, json_lexEnv, Env.update]
  by_cases h2 : y = "n"
  · subst h2; simp [json_lexParamsEnv, json_lexEnv, Env.update, h1]
  by_cases h3 : y = "tape"
  · subst h3; simp [json_lexParamsEnv, json_lexEnv, Env.update, h1, h2]
  by_cases h4 : y = "cap"
  · subst h4; simp [json_lexParamsEnv, json_lexEnv, Env.update, h1, h2, h3]
  by_cases h5 : y = "i"
  · subst h5; simp [json_lexParamsEnv, json_lexEnv, Env.update, h1, h2, h3, h4]
  by_cases h6 : y = "k"
  · subst h6; simp [json_lexParamsEnv, json_lexEnv, Env.update, h1, h2, h3, h4, h5]
  by_cases h7 : y = "r"
  · subst h7; simp [json_lexParamsEnv, json_lexEnv, Env.update, h1, h2, h3, h4, h5, h6]
  simp [json_lexParamsEnv, json_lexEnv, Env.update, h1, h2, h3, h4, h5, h6, h7]

theorem json_lexEnv_update_zero_k (db tb : Block) (do' to' : Offset) (n cap : Nat) :
    (json_lexEnv db tb do' to' 0 n cap 0 0).update "k" (.int 0) =
      json_lexEnv db tb do' to' 0 n cap 0 0 := by
  funext y
  by_cases h1 : y = "k"
  · subst h1; simp [json_lexEnv, Env.update]
  simp [json_lexEnv, Env.update, h1]

theorem json_lexEnv_update_zero_r (db tb : Block) (do' to' : Offset) (n cap : Nat) :
    (json_lexEnv db tb do' to' 0 n cap 0 0).update "r" (.int 0) =
      json_lexEnv db tb do' to' 0 n cap 0 0 := by
  funext y
  by_cases h1 : y = "r"
  · subst h1; simp [json_lexEnv, Env.update]
  simp [json_lexEnv, Env.update, h1]

/-- A canonical `u64` word is its own interpretation. -/
theorem json_lex_interpret_u64_int {x : Int} (h0 : 0 ≤ x) (h : x < 2 ^ 64) :
    Ty.interpret .u64 x = x := by
  simp only [Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, Bool.false_eq_true, if_false]
  exact Int.emod_eq_of_lt h0 (by simpa using h)

/-- Casting a `u64` to `u64` reduces to the word modulo `2^64`. -/
theorem json_lex_cast_u64_u64 (x : Int) :
    castVal .u64 .u64 (.int x) = .ok (.int (x % 2 ^ 64)) := by
  have h0 : (0 : Int) ≤ x % 2 ^ 64 := Int.emod_nonneg x (by decide)
  have hlt : x % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos x (by decide)
  have hcan : (x % 2 ^ 64) % 2 ^ 64 = x % 2 ^ 64 := Int.emod_eq_of_lt h0 hlt
  simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Ty.isInteger, Val.normalize, hcan]

/-- Casting a canonical `u64` word to `u64` is the identity. -/
theorem json_lex_cast_u64_u64_canon {x : Int} (h0 : 0 ≤ x) (h : x < 2 ^ 64) :
    castVal .u64 .u64 (.int x) = .ok (.int x) := by
  rw [json_lex_cast_u64_u64, Int.emod_eq_of_lt h0 (by simpa using h)]

/-- A small nonnegative integer as an `int` value. -/
theorem json_lex_interpret_int {x : Int} (h0 : 0 ≤ x) (hx : x < 2147483648) :
    Ty.interpret .i32 x = x := by
  have h32 : x % 4294967296 = x := Int.emod_eq_of_lt h0 (by omega)
  have hnum : (2 : Int) ^ 32 = 4294967296 := by decide
  have hnum2 : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
  unfold Ty.interpret Val.signedValue Val.normalize
  simp only [Ty.isSigned, Ty.bitWidth, if_true, hnum, hnum2]
  have hcond : x % 4294967296 < 2147483648 := by rw [h32]; exact hx
  rw [if_pos hcond, h32]

/-- Casting a small integer literal to `u64`. -/
theorem json_lex_cast_int_u64 (n : Nat) (hn : n < 2 ^ 31) :
    castVal .int .u64 (.int (n : Int)) = .ok (.int ((n : Int) % 2 ^ 64)) := by
  have h0 : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  have hn' : (n : Int) < 2147483648 := by
    have h : (n : Int) < ((2 ^ 31 : Nat) : Int) := Int.ofNat_lt.mpr hn
    simpa using h
  have hint : Ty.interpret .i32 (n : Int) = (n : Int) := json_lex_interpret_int h0 hn'
  have hstep : castVal .int .u64 (.int (n : Int)) =
      .ok (.int (Val.normalize 64 (Ty.interpret .i32 (n : Int)))) := rfl
  rw [hstep, hint]
  rfl

/-- Casting a byte-sized integer to `int` is the identity. -/
theorem json_lex_cast_u8_int {x : Int} (h0 : 0 ≤ x) (h256 : x < 256) :
    castVal .u8 .int (.int x) = .ok (.int x) := by
  have h8 : Val.normalize 8 x = x := by
    unfold Val.normalize
    exact Int.emod_eq_of_lt h0 (by simpa using h256)
  have h32 : Val.normalize 32 x = x := by
    unfold Val.normalize
    have h : (2 : Int) ^ 32 = 4294967296 := by decide
    rw [h]
    exact Int.emod_eq_of_lt h0 (by omega)
  have hstep : castVal .u8 .int (.int x) =
      .ok (.int (Val.normalize 32 (Ty.interpret .u8 x))) := rfl
  rw [hstep]
  unfold Ty.interpret
  simp [Ty.isSigned, Ty.bitWidth, h8, h32]

/-- Casting a small `int` to `int` is the identity. -/
theorem json_lex_cast_int_int {x : Int} (h0 : 0 ≤ x) (hx : x < 2 ^ 31) :
    castVal .int .int (.int x) = .ok (.int x) := by
  have hx' : x < 2147483648 := by
    have := hx
    rw [show (2 : Int) ^ 31 = 2147483648 from by decide] at this
    exact this
  have hint : Ty.interpret .i32 x = x := json_lex_interpret_int h0 hx'
  have h32 : Val.normalize 32 x = x := by
    unfold Val.normalize
    have h : (2 : Int) ^ 32 = 4294967296 := by decide
    rw [h]
    exact Int.emod_eq_of_lt h0 (by omega)
  have hstep : castVal .int .int (.int x) =
      .ok (.int (Val.normalize 32 (Ty.interpret .i32 x))) := rfl
  rw [hstep, hint]
  rw [h32]

/-- A source `.u64` addition, given the two operand conversions. -/
theorem json_lex_eval_arith_add {env : Env} {m : Mem} {a b : SExpr} {x y : Int}
    (ha : evalExpr env m a = .ok (.int x)) (hb : evalExpr env m b = .ok (.int y))
    (hca : castVal a.ty .u64 (.int x) = .ok (.int x))
    (hcb : castVal b.ty .u64 (.int y) = .ok (.int y))
    (hx0 : 0 ≤ x) (hx64 : x < 2 ^ 64) (hy0 : 0 ≤ y) (hy64 : y < 2 ^ 64) :
    evalExpr env m (.arith .add a b .u64) = .ok (.int ((x + y) % 2 ^ 64)) := by
  have hx64' : x < 18446744073709551616 := by simpa using hx64
  have hy64' : y < 18446744073709551616 := by simpa using hy64
  rw [frag_evalExpr_arith ha hb, hca, hcb]
  have hxmc : x % 18446744073709551616 = x := Int.emod_eq_of_lt hx0 hx64'
  have hymc : y % 18446744073709551616 = y := Int.emod_eq_of_lt hy0 hy64'
  simp [arithOpToVal, Val.arith, Val.ofSigned, STy.target, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, hxmc, hymc]

/-- A source `.u64` multiplication, given the two operand conversions. -/
theorem json_lex_eval_arith_mul {env : Env} {m : Mem} {a b : SExpr} {x y : Int}
    (ha : evalExpr env m a = .ok (.int x)) (hb : evalExpr env m b = .ok (.int y))
    (hca : castVal a.ty .u64 (.int x) = .ok (.int x))
    (hcb : castVal b.ty .u64 (.int y) = .ok (.int y))
    (hx0 : 0 ≤ x) (hx64 : x < 2 ^ 64) (hy0 : 0 ≤ y) (hy64 : y < 2 ^ 64) :
    evalExpr env m (.arith .mul a b .u64) = .ok (.int ((x * y) % 2 ^ 64)) := by
  have hx64' : x < 18446744073709551616 := by simpa using hx64
  have hy64' : y < 18446744073709551616 := by simpa using hy64
  rw [frag_evalExpr_arith ha hb, hca, hcb]
  have hxmc : x % 18446744073709551616 = x := Int.emod_eq_of_lt hx0 hx64'
  have hymc : y % 18446744073709551616 = y := Int.emod_eq_of_lt hy0 hy64'
  simp [arithOpToVal, Val.arith, Val.ofSigned, STy.target, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, hxmc, hymc]

/-- A source `.u64` division, given the two operand conversions. -/
theorem json_lex_eval_arith_div {env : Env} {m : Mem} {a b : SExpr} {x y : Int}
    (ha : evalExpr env m a = .ok (.int x)) (hb : evalExpr env m b = .ok (.int y))
    (hca : castVal a.ty .u64 (.int x) = .ok (.int x))
    (hcb : castVal b.ty .u64 (.int y) = .ok (.int y))
    (hx0 : 0 ≤ x) (hx64 : x < 2 ^ 64) (hy0 : 0 ≤ y) (hy64 : y < 2 ^ 64)
    (hyne : y ≠ 0) :
    evalExpr env m (.arith .div a b .u64) = .ok (.int (x / y)) := by
  have hx64' : x < 18446744073709551616 := by simpa using hx64
  have hy64' : y < 18446744073709551616 := by simpa using hy64
  rw [frag_evalExpr_arith ha hb, hca, hcb]
  have hxmc : x % 18446744073709551616 = x := Int.emod_eq_of_lt hx0 hx64'
  have hymc : y % 18446744073709551616 = y := Int.emod_eq_of_lt hy0 hy64' 
  have htdiv : x.tdiv y = x / y := Int.tdiv_eq_ediv_of_nonneg hx0
  have hq0 : 0 ≤ x / y := Int.ediv_nonneg hx0 hy0
  have h1 : x / y ≤ x := Int.ediv_le_self y hx0
  have hcan : x / y % 18446744073709551616 = x / y := Int.emod_eq_of_lt hq0 (by omega)
  simp [arithOpToVal, Val.arith, Val.ofSigned, STy.target, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, htdiv, hyne, hxmc, hymc, hcan]

/-- A source `.u64` addition of two canonical `Nat` words. -/
theorem json_lex_eval_arith_add_nat {env : Env} {m : Mem} {a b : SExpr} {x y : Nat}
    (ha : evalExpr env m a = .ok (.int (x : Int)))
    (hb : evalExpr env m b = .ok (.int (y : Int)))
    (hca : castVal a.ty .u64 (.int (x : Int)) = .ok (.int (x : Int)))
    (hcb : castVal b.ty .u64 (.int (y : Int)) = .ok (.int (y : Int)))
    (hxy : x + y < 2 ^ 64) :
    evalExpr env m (.arith .add a b .u64) = .ok (.int ((x + y : Nat) : Int)) := by
  have hx64 : (x : Int) < 18446744073709551616 := by
    have h : (x : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr (by omega)
    simpa using h
  have hy64 : (y : Int) < 18446744073709551616 := by
    have h : (y : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr (by omega)
    simpa using h
  have h := json_lex_eval_arith_add ha hb hca hcb (by omega) hx64 (by omega) hy64
  have hc : ((x : Int) + (y : Int)) % 18446744073709551616 = ((x + y : Nat) : Int) := by
    rw [← Int.natCast_add]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by
      have h' : ((x + y : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hxy
      simpa using h')
  simpa [hc] using h

/-- A source `.u64` multiplication of two canonical `Nat` words. -/
theorem json_lex_eval_arith_mul_nat {env : Env} {m : Mem} {a b : SExpr} {x y : Nat}
    (ha : evalExpr env m a = .ok (.int (x : Int)))
    (hb : evalExpr env m b = .ok (.int (y : Int)))
    (hca : castVal a.ty .u64 (.int (x : Int)) = .ok (.int (x : Int)))
    (hcb : castVal b.ty .u64 (.int (y : Int)) = .ok (.int (y : Int)))
    (hx64n : x < 2 ^ 64) (hy64n : y < 2 ^ 64) (hxy : x * y < 2 ^ 64) :
    evalExpr env m (.arith .mul a b .u64) = .ok (.int ((x * y : Nat) : Int)) := by
  have hx64 : (x : Int) < 18446744073709551616 := by
    have h : (x : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hx64n
    simpa using h
  have hy64 : (y : Int) < 18446744073709551616 := by
    have h : (y : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hy64n
    simpa using h
  have h := json_lex_eval_arith_mul ha hb hca hcb (by omega) hx64 (by omega) hy64
  have hc : ((x : Int) * (y : Int)) % 18446744073709551616 = ((x * y : Nat) : Int) := by
    rw [← Int.natCast_mul]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by
      have h' : ((x * y : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hxy
      simpa using h')
  simpa [hc] using h

/-- A source `.u64` division of a canonical `Nat` word by sixteen. -/
theorem json_lex_eval_arith_div16_nat {env : Env} {m : Mem} {a : SExpr} {x : Nat}
    (ha : evalExpr env m a = .ok (.int (x : Int)))
    (hca : castVal a.ty .u64 (.int (x : Int)) = .ok (.int (x : Int)))
    (hx64 : x < 2 ^ 64) :
    evalExpr env m (.arith .div a (.num 16 .int) .u64) = .ok (.int ((x / 16 : Nat) : Int)) := by
  have hx64I : (x : Int) < 18446744073709551616 := by
    have h : (x : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hx64
    simpa using h
  have hb : evalExpr env m (.num 16 .int) = .ok (.int (16 : Int)) := rfl
  have hcb : castVal (SExpr.num 16 STy.int).ty .u64 (.int (16 : Int)) = .ok (.int 16) := by
    have h := json_lex_cast_int_u64 16 (by decide)
    simpa [SExpr.ty] using h
  have h := json_lex_eval_arith_div ha hb hca hcb (by omega) hx64I (by decide) (by decide)
    (by decide : (16 : Int) ≠ 0)
  have hc : (x : Int) / 16 = ((x / 16 : Nat) : Int) := (Int.natCast_ediv x 16).symm
  rw [← hc]
  exact h

/-- A source `.u64` remainder modulo the `int` literal sixteen. -/
theorem json_lex_eval_arith_mod16 {env : Env} {m : Mem} {a : SExpr} {x : Int}
    (ha : evalExpr env m a = .ok (.int x))
    (hca : castVal a.ty .u64 (.int x) = .ok (.int x))
    (hx0 : 0 ≤ x) (hx64 : x < 2 ^ 64) :
    evalExpr env m (.arith .mod a (.num 16 .int) .u64) = .ok (.int (x % 16)) := by
  have hx64' : x < 18446744073709551616 := by simpa using hx64
  have hb : evalExpr env m (.num 16 .int) = .ok (.int 16) := rfl
  have hcb : castVal (SExpr.num 16 STy.int).ty .u64 (.int 16) = .ok (.int 16) := by
    have h := json_lex_cast_int_u64 16 (by decide)
    simpa [SExpr.ty] using h
  rw [frag_evalExpr_arith ha hb, hca, hcb]
  have hxmc : x % 18446744073709551616 = x := Int.emod_eq_of_lt hx0 hx64'
  have h16ne : (16 : Int) ≠ 0 := by decide
  have htmod : x.tmod 16 = x % 16 := Int.tmod_eq_emod_of_nonneg hx0
  have hmod0 : 0 ≤ x % 16 := Int.emod_nonneg x (by decide : (16 : Int) ≠ 0)
  have hcan : x % 16 % 18446744073709551616 = x % 16 := Int.emod_eq_of_lt hmod0 (by omega)
  have hintx : Ty.interpret Ty.u64 x = x := by
    unfold Ty.interpret
    simp only [Ty.isSigned, Ty.bitWidth, Bool.false_eq_true, if_false, Val.normalize]
    exact hxmc
  have hint16 : Ty.interpret Ty.u64 (16 : Int) = 16 := by decide
  have hn64 : ∀ z : Int, Val.normalize 64 z = z % 18446744073709551616 := fun z => rfl
  show Except.ok (Val.int (Val.normalize 64
    ((Ty.interpret Ty.u64 x).tmod (Ty.interpret Ty.u64 (16 : Int))))) = .ok (.int (x % 16))
  rw [hintx, hint16, htmod, hn64, hcan]

/-- Evaluating a `lor` of two integer values. -/
theorem json_lex_eval_lor_int {env : Env} {m : Mem} {a b : SExpr} {x y : Int}
    (ha : evalExpr env m a = .ok (.int x)) (hb : evalExpr env m b = .ok (.int y)) :
    evalExpr env m (.lor a b) = .ok (.int (if x ≠ 0 ∨ y ≠ 0 then 1 else 0)) := by
  by_cases hx : x = 0
  · have hta : Val.truthy (.int x) = .ok false := by simp [Val.truthy, hx]
    rw [frag_evalExpr_lor_false ha hta]
    rw [hb]
    by_cases hy : y = 0
    · simp [Val.truthy, hx, hy]
    · simp [Val.truthy, hx, hy]
  · have hta : Val.truthy (.int x) = .ok true := by simp [Val.truthy, hx]
    rw [frag_evalExpr_lor_true ha hta]
    simp [hx]

/-- Evaluating a `land` of two integer values. -/
theorem json_lex_eval_land_int {env : Env} {m : Mem} {a b : SExpr} {x y : Int}
    (ha : evalExpr env m a = .ok (.int x)) (hb : evalExpr env m b = .ok (.int y)) :
    evalExpr env m (.land a b) = .ok (.int (if x ≠ 0 ∧ y ≠ 0 then 1 else 0)) := by
  by_cases hx : x = 0
  · have hta : Val.truthy (.int x) = .ok false := by simp [Val.truthy, hx]
    rw [frag_evalExpr_land_false ha hta]
    simp [hx]
  · have hta : Val.truthy (.int x) = .ok true := by simp [Val.truthy, hx]
    rw [frag_evalExpr_land_true ha hta]
    rw [hb]
    by_cases hy : y = 0
    · simp [Val.truthy, hx, hy]
    · simp [Val.truthy, hx, hy]

/-- `i < n` as the source relation evaluates it. -/
theorem json_lex_eval_cmp_lt {env : Env} {m : Mem} {i n : Nat}
    (hi : env "i" = some (.int (i : Int))) (hn : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalExpr env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) =
      .ok (.int (if i < n then 1 else 0)) := by
  have hmodi : (i : Int) % 18446744073709551616 = (i : Int) := by
    simpa using Sealean.Proofs.nat_mod_2_64 i hi64
  have hmodn : (n : Int) % 18446744073709551616 = (n : Int) := by
    simpa using Sealean.Proofs.nat_mod_2_64 n hn64
  simp [evalExpr, SExpr.ty, hi, hn, STy.usualConversion, STy.usualArith,
    STy.promote, STy.rank, STy.isIntegral, castVal, Val.cast, STy.target, Ty.interpret,
    Ty.isSigned, Ty.bitWidth, Ty.isInteger, Val.normalize, Val.compare, cmpOpToVal,
    hmodi, hmodn]

/-- The lexer's byte load as the source evaluator reads it. -/
theorem json_lex_eval_load {env : Env} {m : Mem} {blk : Alloc} {db : Block} {do' : Offset}
    {i : Nat} {x : Int}
    (hdata : env "data" = some (.ptr db do'))
    (hi : env "i" = some (.int (i : Int)))
    (hi64 : i < 2 ^ 64)
    (hblk : m.blocks db = some blk)
    (hin : do' + i ≤ blk.size)
    (hload : m.load .u8 db (do' + i) = .ok (.int x)) :
    evalExpr env m json_lexLoad = .ok (.int x) := by
  have hmod : (i : Int) % 18446744073709551616 = (i : Int) := by
    simpa using Sealean.Proofs.nat_mod_2_64 i hi64
  have hnonneg : ¬ ((do' : Int) + (i : Int) < 0) := by omega
  have hcast : (do' : Int) + (i : Int) = ((do' + i : Nat) : Int) := by omega
  have htoNat : ((do' : Int) + (i : Int)).toNat = do' + i := by
    rw [hcast, Int.toNat_natCast]
  have hptr : m.ptrAdd (.ptr db do') ((i : Int) % 18446744073709551616) =
      .ok (.ptr db (do' + i)) := by
    rw [hmod]
    simp [Mem.ptrAdd, hblk, hnonneg, htoNat, hin]
  simp [json_lexLoad, evalExpr, hdata, hi, SExpr.ty, STy.target, Ty.interpret,
    Ty.isSigned, Ty.bitWidth, Ty.isInteger, Val.normalize, Ty.sizeOf, hptr, Chunk.ofTy?,
    hload]

/-- A byte-equality test on the loaded byte. -/
theorem json_lex_eval_cmp_eq_byte {env : Env} {m : Mem} {x : Int} (v : Nat)
    (hx0 : 0 ≤ x) (hx256 : x < 256) (hv0 : 0 ≤ (v : Int)) (hv256 : (v : Int) < 256)
    (hload : evalExpr env m json_lexLoad = .ok (.int x)) :
    evalExpr env m (.cmp .eq json_lexLoad (.num v .int)) =
      .ok (.int (if x = (v : Int) then 1 else 0)) := by
  have hconv : STy.usualConversion json_lexLoad.ty (SExpr.num v STy.int).ty = some .int := by
    simp [json_lexLoad, SExpr.ty, STy.usualConversion, STy.usualArith, STy.promote, STy.rank,
      STy.isIntegral, STy.isSigned]
  have hb : evalExpr env m (SExpr.num v STy.int) = .ok (.int (v : Int)) := rfl
  rw [frag_evalExpr_cmp (tc := .int) hconv hload hb]
  have hty : json_lexLoad.ty = .u8 := rfl
  rw [hty, json_lex_cast_u8_int hx0 hx256]
  rw [show (SExpr.num v STy.int).ty = .int from rfl]
  rw [json_lex_cast_int_int (x := (v : Int)) (by omega) (by omega)]
  simp only [Val.compare, cmpOpToVal]
  by_cases h : x = (v : Int)
  · simp [h]
  · simp [h]

/-- The four-way whitespace test on the loaded byte. -/
theorem json_lex_eval_ws_test {env : Env} {m : Mem} {x : Int}
    (hx0 : 0 ≤ x) (hx256 : x < 256)
    (hload : evalExpr env m json_lexLoad = .ok (.int x)) :
    evalExpr env m
      (.lor (.lor (.lor (.cmp .eq json_lexLoad (.num 32 .int))
                        (.cmp .eq json_lexLoad (.num 9 .int)))
                  (.cmp .eq json_lexLoad (.num 10 .int)))
            (.cmp .eq json_lexLoad (.num 13 .int))) =
      .ok (.int (if isWhitespace x then 1 else 0)) := by
  have h32 := json_lex_eval_cmp_eq_byte (m := m) (env := env) 32 hx0 hx256 (by decide) (by decide) hload
  have h9 := json_lex_eval_cmp_eq_byte (m := m) (env := env) 9 hx0 hx256 (by decide) (by decide) hload
  have h10 := json_lex_eval_cmp_eq_byte (m := m) (env := env) 10 hx0 hx256 (by decide) (by decide) hload
  have h13 := json_lex_eval_cmp_eq_byte (m := m) (env := env) 13 hx0 hx256 (by decide) (by decide) hload
  have hL1 := json_lex_eval_lor_int h32 h9
  have hL2 := json_lex_eval_lor_int hL1 h10
  have hL3 := json_lex_eval_lor_int hL2 h13
  rw [hL3]
  by_cases h1 : x = 32 <;> by_cases h2 : x = 9 <;> by_cases h3 : x = 10 <;>
    by_cases h4 : x = 13 <;> simp [isWhitespace, h1, h2, h3, h4]

/-- The whitespace loop's condition, as a pure relation. -/
theorem json_lex_eval_ws_cond {env : Env} {m : Mem} {i n : Nat} {x : Int}
    (hi : env "i" = some (.int (i : Int))) (hn : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64)
    (hx0 : 0 ≤ x) (hx256 : x < 256)
    (hload : evalExpr env m json_lexLoad = .ok (.int x)) :
    evalCond env m json_lexWsCond = .ok (i < n ∧ isWhitespace x) := by
  have hlt := json_lex_eval_cmp_lt (m := m) hi hn hi64 hn64
  have hws := json_lex_eval_ws_test (m := m) hx0 hx256 hload
  have hland := json_lex_eval_land_int hlt hws
  simp only [json_lexWsCond, evalCond]
  rw [hland]
  simp only [Val.truthy]
  by_cases h1 : i < n <;> by_cases h2 : isWhitespace x <;> simp [h1, h2]

/-- The outer loop's condition, as a pure relation. -/
theorem json_lex_eval_outer_cond {env : Env} {m : Mem} {i n : Nat}
    (hi : env "i" = some (.int (i : Int))) (hn : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalCond env m json_lexOuterCond = .ok (i < n) := by
  show evalCond env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (i < n)
  have h := json_lex_eval_cmp_lt (m := m) hi hn hi64 hn64
  simp only [evalCond]
  rw [h]
  simp only [Val.truthy]
  by_cases hh : i < n <;> simp [hh]

/-- An equality comparison of two canonical `u64` operands. -/
theorem json_lex_eval_cmp_eq_generic {env : Env} {m : Mem} {a b : SExpr} {x y : Int}
    (hconv : STy.usualConversion a.ty b.ty = some .u64)
    (ha : evalExpr env m a = .ok (.int x)) (hb : evalExpr env m b = .ok (.int y))
    (hca : castVal a.ty .u64 (.int x) = .ok (.int x))
    (hcb : castVal b.ty .u64 (.int y) = .ok (.int y))
    (hx0 : 0 ≤ x) (hx64 : x < 2 ^ 64) (hy0 : 0 ≤ y) (hy64 : y < 2 ^ 64) :
    evalCond env m (.cmp .eq a b) = .ok (x = y) := by
  have hxmc : x % 18446744073709551616 = x := Int.emod_eq_of_lt hx0 (by simpa using hx64)
  have hymc : y % 18446744073709551616 = y := Int.emod_eq_of_lt hy0 (by simpa using hy64)
  have hcmp : evalExpr env m (.cmp .eq a b) = .ok (.int (if x = y then 1 else 0)) := by
    rw [frag_evalExpr_cmp (tc := .u64) hconv ha hb, hca, hcb]
    simp only [Val.compare, cmpOpToVal, STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth,
      Val.normalize, hxmc, hymc]
    by_cases h : x = y
    · simp [h]
    · simp [h]
  simp only [evalCond]
  rw [hcmp]
  simp only [Val.truthy]
  by_cases h : x = y <;> simp [h]

/-- A `>=` comparison of two canonical `u64` operands. -/
theorem json_lex_eval_cmp_ge_generic {env : Env} {m : Mem} {a b : SExpr} {x y : Int}
    (hconv : STy.usualConversion a.ty b.ty = some .u64)
    (ha : evalExpr env m a = .ok (.int x)) (hb : evalExpr env m b = .ok (.int y))
    (hca : castVal a.ty .u64 (.int x) = .ok (.int x))
    (hcb : castVal b.ty .u64 (.int y) = .ok (.int y))
    (hx0 : 0 ≤ x) (hx64 : x < 2 ^ 64) (hy0 : 0 ≤ y) (hy64 : y < 2 ^ 64) :
    evalCond env m (.cmp .ge a b) = .ok (y ≤ x) := by
  have hxmc : x % 18446744073709551616 = x := Int.emod_eq_of_lt hx0 (by simpa using hx64)
  have hymc : y % 18446744073709551616 = y := Int.emod_eq_of_lt hy0 (by simpa using hy64)
  have hcmp : evalExpr env m (.cmp .ge a b) = .ok (.int (if y ≤ x then 1 else 0)) := by
    rw [frag_evalExpr_cmp (tc := .u64) hconv ha hb, hca, hcb]
    simp only [Val.compare, cmpOpToVal, STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth,
      Val.normalize, hxmc, hymc]
    by_cases h : y ≤ x
    · simp [h]; rw [hxmc, hymc]; omega
    · simp [h]; rw [hxmc, hymc]; omega
  simp only [evalCond]
  rw [hcmp]
  simp only [Val.truthy]
  by_cases h : y ≤ x <;> simp [h]

/-- The `r == 0` test. -/
theorem json_lex_eval_zero_cond {env : Env} {m : Mem} {r : Nat}
    (hr : env "r" = some (.int (r : Int))) (hr64 : r < 2 ^ 64) :
    evalCond env m json_lexZeroCond = .ok (r = 0) := by
  have hrI : 0 ≤ (r : Int) := by omega
  have hr64I : (r : Int) < 18446744073709551616 := by
    have h : (r : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hr64
    simpa using h
  have hca : castVal (SExpr.var "r" STy.u64).ty .u64 (.int (r : Int)) = .ok (.int (r : Int)) := by
    simpa [SExpr.ty] using json_lex_cast_u64_u64_canon hrI hr64I
  have hcb : castVal (SExpr.num 0 STy.int).ty .u64 (.int (0 : Int)) = .ok (.int 0) := by
    have h := json_lex_cast_int_u64 0 (by decide)
    simpa [SExpr.ty] using h
  have h := json_lex_eval_cmp_eq_generic (a := SExpr.var "r" STy.u64) (b := SExpr.num 0 STy.int)
    (x := (r : Int)) (y := 0) (by decide) (by simp [evalExpr, hr])
    (by simp [evalExpr] : evalExpr env m (SExpr.num 0 STy.int) = .ok (.int 0)) hca hcb
    hrI hr64I (by decide) (by decide)
  show evalCond env m (.cmp .eq (SExpr.var "r" STy.u64) (SExpr.num 0 STy.int)) = .ok (r = 0)
  rw [h]
  congr 1
  by_cases hh : r = 0
  · simp [hh]
  · have h' : ¬ ((r : Int) = 0) := by omega
    simp [hh, h']

/-- The `k + 2 >= cap` capacity test. -/
theorem json_lex_eval_cap_cond {env : Env} {m : Mem} {k cap : Nat}
    (hk : env "k" = some (.int (k : Int))) (hcap : env "cap" = some (.int (cap : Int)))
    (hk64 : k + 2 < 2 ^ 64) (hcap64 : cap < 2 ^ 64) :
    evalCond env m json_lexCapCond = .ok (cap ≤ k + 2) := by
  have hk0 : 0 ≤ (k : Int) := by omega
  have hk64I : (k : Int) < 18446744073709551616 := by
    have h : (k : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr (by omega)
    simpa using h
  have hcap0 : 0 ≤ (cap : Int) := by omega
  have hcap64I : (cap : Int) < 18446744073709551616 := by
    have h : (cap : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hcap64
    simpa using h
  have ha : evalExpr env m (.arith .add (.var "k" .u64) (.num 2 .int) .u64) =
      .ok (.int ((k + 2 : Nat) : Int)) :=
    json_lex_eval_arith_add_nat (a := .var "k" .u64) (b := .num 2 .int) (x := k) (y := 2)
      (by simp [evalExpr, hk])
      (by simp [evalExpr] : evalExpr env m (.num 2 .int) = .ok (.int 2))
      (json_lex_cast_u64_u64_canon hk0 hk64I)
      (by have h := json_lex_cast_int_u64 2 (by decide); simpa [SExpr.ty] using h) hk64
  have hk2I : 0 ≤ ((k + 2 : Nat) : Int) := by omega
  have hk2_64 : ((k + 2 : Nat) : Int) < 2 ^ 64 := by
    have h : ((k + 2 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hk64
    simpa using h
  have hca : castVal (SExpr.arith SArithOp.add (SExpr.var "k" STy.u64)
      (SExpr.num 2 STy.int) STy.u64).ty .u64 (.int ((k + 2 : Nat) : Int)) =
      .ok (.int ((k + 2 : Nat) : Int)) := by
    have hbig : ((k + 2 : Nat) : Int) < 18446744073709551616 := by
      have h : ((k + 2 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hk64
      simpa using h
    simpa [SExpr.ty] using json_lex_cast_u64_u64_canon hk2I hbig
  have hcb : castVal (SExpr.var "cap" STy.u64).ty .u64 (.int (cap : Int)) =
      .ok (.int (cap : Int)) := by
    simpa [SExpr.ty] using json_lex_cast_u64_u64_canon hcap0 hcap64I
  have h := json_lex_eval_cmp_ge_generic (a := SExpr.arith SArithOp.add (SExpr.var "k" STy.u64)
      (SExpr.num 2 STy.int) STy.u64) (b := SExpr.var "cap" STy.u64)
    (x := ((k + 2 : Nat) : Int)) (y := (cap : Int)) (by decide) ha
    (by simp [evalExpr, hcap]) hca hcb hk2I hk2_64 hcap0 hcap64I
  show evalCond env m (.cmp .ge (SExpr.arith SArithOp.add (SExpr.var "k" STy.u64)
    (SExpr.num 2 STy.int) STy.u64) (SExpr.var "cap" STy.u64)) = .ok (cap ≤ k + 2)
  rw [h]
  congr 1
  by_cases hh : cap ≤ k + 2
  · simp [hh]; omega
  · simp [hh]; omega

/-- `k * 16 + c` as a source expression. -/
theorem json_lex_eval_k16_add {env : Env} {m : Mem} {k c : Nat} (hc : c < 16)
    (hk : evalExpr env m (.var "k" .u64) = .ok (.int (k : Int)))
    (hk64 : k < 2 ^ 64) (hk16 : k * 16 + c < 2 ^ 64) :
    evalExpr env m
        (.arith .add (.arith .mul (.var "k" .u64) (.num 16 .int) .u64)
          (.num c .int) .u64) =
      .ok (.int ((k * 16 + c : Nat) : Int)) := by
  have hk0 : 0 ≤ (k : Int) := by omega
  have hk64I : (k : Int) < 18446744073709551616 := by
    have h : (k : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hk64
    simpa using h
  have hmul : evalExpr env m (.arith .mul (.var "k" .u64) (.num 16 .int) .u64) =
      .ok (.int ((k * 16 : Nat) : Int)) :=
    json_lex_eval_arith_mul_nat (a := .var "k" .u64) (b := .num 16 .int) (x := k) (y := 16)
      hk (by simp [evalExpr] : evalExpr env m (.num 16 .int) = .ok (.int 16))
      (json_lex_cast_u64_u64_canon hk0 hk64I)
      (by have h := json_lex_cast_int_u64 16 (by decide); simpa [SExpr.ty] using h)
      hk64 (by decide) (by omega)
  have hk16' : (k * 16 : Nat) < 2 ^ 64 := by omega
  have hm0 : 0 ≤ ((k * 16 : Nat) : Int) := by omega
  have hm64 : ((k * 16 : Nat) : Int) < 18446744073709551616 := by
    have h : ((k * 16 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hk16'
    simpa using h
  exact json_lex_eval_arith_add_nat (a := .arith .mul (.var "k" .u64) (.num 16 .int) .u64)
    (b := .num c .int) (x := k * 16) (y := c) hmul
    (by simp [evalExpr] : evalExpr env m (.num c .int) = .ok (.int (c : Int)))
    (json_lex_cast_u64_u64_canon hm0 hm64)
    (by
      have h := json_lex_cast_int_u64 c (by omega)
      have hc64' : (c : Int) < 18446744073709551616 := by
        have h2 : (c : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr (by omega : c < 2 ^ 64)
        simpa using h2
      have hc64 : (c : Int) % 18446744073709551616 = (c : Int) :=
        Int.emod_eq_of_lt (by omega) hc64' 
      simpa [SExpr.ty, hc64] using h) hk16

theorem json_lex_body_eq : bodyOf shippedProgram "json_lex" = json_lexBody := by
  decide

/-! ## The whitespace loop as a source run -/

/-- One true-condition iteration of the whitespace loop's body. -/
theorem json_lex_ws_body_true {env : Env} {m : Mem} {p : Program} {rt : STy} {i : Nat}
    {rest : SStmt} {K : SCont}
    (hi : env "i" = some (.int (i : Int))) (hi64 : i + 1 < 2 ^ 64)
    (hcond : evalCond (Env.update env "i" (.int ((i + 1 : Nat) : Int))) m json_lexWsCond
      = .ok true) :
    SStep ⟨env, m, p, rt, json_lexWsBody, .loop json_lexWsCond json_lexWsBody (.seq rest K)⟩
      (.step ⟨Env.update env "i" (.int ((i + 1 : Nat) : Int)), m, p, rt,
        json_lexWsBody, .loop json_lexWsCond json_lexWsBody (.seq rest K)⟩) := by
  have hi0 : 0 ≤ (i : Int) := by omega
  have hbound : i + 1 < 2 ^ 64 := hi64
  have hin : ∃ x : Int, x = (i : Int) + 1 := ⟨_, rfl⟩
  have he : evalExpr env m (.arith .add (.var "i" .u64) (.num 1 .int) .u64) =
      .ok (.int ((i + 1 : Nat) : Int)) :=
    json_lex_eval_arith_add_nat (a := .var "i" .u64) (b := .num 1 .int) (x := i) (y := 1)
      (by simp [evalExpr, hi]) (by simp [evalExpr] : evalExpr env m (.num 1 .int) = .ok (.int 1))
      (json_lex_cast_u64_u64_canon hi0 (by
        have h : (i : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr (by omega)
        simpa using h))
      (by have h := json_lex_cast_int_u64 1 (by decide); simpa [SExpr.ty] using h) hbound
  have hbig : ((i + 1 : Nat) : Int) < 18446744073709551616 := by
    have h : ((i + 1 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hbound
    simpa using h
  have hc : castVal .u64 .u64 (.int ((i + 1 : Nat) : Int)) = .ok (.int ((i + 1 : Nat) : Int)) :=
    json_lex_cast_u64_u64_canon (by omega) hbig
  exact SStep.assignLocal he hc (SResume.loopTrue hcond)

/-- One false-condition iteration of the whitespace loop's body: the loop exits. -/
theorem json_lex_ws_body_false {env : Env} {m : Mem} {p : Program} {rt : STy} {i : Nat}
    {rest : SStmt} {K : SCont}
    (hi : env "i" = some (.int (i : Int))) (hi64 : i + 1 < 2 ^ 64)
    (hcond : evalCond (Env.update env "i" (.int ((i + 1 : Nat) : Int))) m json_lexWsCond
      = .ok false) :
    SStep ⟨env, m, p, rt, json_lexWsBody, .loop json_lexWsCond json_lexWsBody (.seq rest K)⟩
      (.step ⟨Env.update env "i" (.int ((i + 1 : Nat) : Int)), m, p, rt, rest, K⟩) := by
  have hi0 : 0 ≤ (i : Int) := by omega
  have hbound : i + 1 < 2 ^ 64 := hi64
  have he : evalExpr env m (.arith .add (.var "i" .u64) (.num 1 .int) .u64) =
      .ok (.int ((i + 1 : Nat) : Int)) :=
    json_lex_eval_arith_add_nat (a := .var "i" .u64) (b := .num 1 .int) (x := i) (y := 1)
      (by simp [evalExpr, hi]) (by simp [evalExpr] : evalExpr env m (.num 1 .int) = .ok (.int 1))
      (json_lex_cast_u64_u64_canon hi0 (by
        have h : (i : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr (by omega)
        simpa using h))
      (by have h := json_lex_cast_int_u64 1 (by decide); simpa [SExpr.ty] using h) hbound
  have hbig : ((i + 1 : Nat) : Int) < 18446744073709551616 := by
    have h : ((i + 1 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hbound
    simpa using h
  have hc : castVal .u64 .u64 (.int ((i + 1 : Nat) : Int)) = .ok (.int ((i + 1 : Nat) : Int)) :=
    json_lex_cast_u64_u64_canon (by omega) hbig
  exact SStep.assignLocal he hc (SResume.loopFalse hcond SResume.seq)

/-! ## Condition evaluations at byte positions -/

theorem json_lex_ws_cond_true_at {m : Mem} {db tb : Block} {do' to' : Offset} {bs : Json.Bytes}
    {i n cap k r : Nat} {c : UInt8}
    (hbytes : (Assertion.bytes db do' bs).holds m) (hin : i < n)
    (hlen : n = bs.length) (hn64 : n < 2 ^ 64) (hi64 : i < 2 ^ 64)
    (hget : bs.get? i = some c) (hws : Whitespace c) :
    evalCond (json_lexEnv db tb do' to' i n cap k r) m json_lexWsCond = .ok true := by
  have hib : i < bs.length := hlen ▸ hin
  have hload0 := jsonLexAux_load_of_get? hbytes hib hget
  obtain ⟨blk, hblk, hsize⟩ := jsonLexAux_cell_bounds (hbytes i hib)
  have hload : evalExpr (json_lexEnv db tb do' to' i n cap k r) m json_lexLoad =
      .ok (.int (c.toNat : Int)) :=
    json_lex_eval_load (env := json_lexEnv db tb do' to' i n cap k r) (m := m)
      (by simp [json_lexEnv]) (by simp [json_lexEnv]) hi64 hblk (Nat.le_of_lt hsize) hload0
  have h := json_lex_eval_ws_cond (env := json_lexEnv db tb do' to' i n cap k r) (m := m)
    (by simp [json_lexEnv]) (by simp [json_lexEnv]) hi64 hn64 (by omega)
    (by exact_mod_cast c.toNat_lt) hload
  rw [h]
  simp [hin, (jsonLexAux_whitespace_iff c).mp hws]

theorem json_lex_ws_cond_false_at {m : Mem} {db tb : Block} {do' to' : Offset} {bs : Json.Bytes}
    {i n cap k r : Nat} {c : UInt8}
    (hbytes : (Assertion.bytes db do' bs).holds m) (hin : i < n)
    (hlen : n = bs.length) (hn64 : n < 2 ^ 64) (hi64 : i < 2 ^ 64)
    (hget : bs.get? i = some c) (hws : ¬ Whitespace c) :
    evalCond (json_lexEnv db tb do' to' i n cap k r) m json_lexWsCond = .ok false := by
  have hib : i < bs.length := hlen ▸ hin
  have hload0 := jsonLexAux_load_of_get? hbytes hib hget
  obtain ⟨blk, hblk, hsize⟩ := jsonLexAux_cell_bounds (hbytes i hib)
  have hload : evalExpr (json_lexEnv db tb do' to' i n cap k r) m json_lexLoad =
      .ok (.int (c.toNat : Int)) :=
    json_lex_eval_load (env := json_lexEnv db tb do' to' i n cap k r) (m := m)
      (by simp [json_lexEnv]) (by simp [json_lexEnv]) hi64 hblk (Nat.le_of_lt hsize) hload0
  have hwsI : ¬ isWhitespace (c.toNat : Int) := fun h => hws ((jsonLexAux_whitespace_iff c).mpr h)
  have h := json_lex_eval_ws_cond (env := json_lexEnv db tb do' to' i n cap k r) (m := m)
    (by simp [json_lexEnv]) (by simp [json_lexEnv]) hi64 hn64 (by omega)
    (by exact_mod_cast c.toNat_lt) hload
  rw [h]
  simp [hin, hwsI]

/-- The loop condition at the input's end. -/
theorem json_lex_ws_cond_false_end {m : Mem} {db tb : Block} {do' to' : Offset} {bs : Json.Bytes}
    {n cap k r : Nat} (hn64 : n < 2 ^ 64) :
    evalCond (json_lexEnv db tb do' to' n n cap k r) m json_lexWsCond = .ok false := by
  have hlt := json_lex_eval_cmp_lt (env := json_lexEnv db tb do' to' n n cap k r) (m := m)
    (i := n) (n := n) (by simp [json_lexEnv]) (by simp [json_lexEnv]) hn64 hn64
  have hz : (if n < n then 1 else 0) = (0 : Int) := by simp
  have hval : Val.truthy (.int (if n < n then 1 else 0)) = .ok false := by
    simp [Val.truthy, hz]
  have hland : evalExpr (json_lexEnv db tb do' to' n n cap k r) m json_lexWsCond =
      .ok (.int 0) := by
    unfold json_lexWsCond
    exact frag_evalExpr_land_false (a := SExpr.cmp SCmpOp.lt (SExpr.var "i" STy.u64)
      (SExpr.var "n" STy.u64)) (b := SExpr.lor (SExpr.lor (SExpr.lor
        (SExpr.cmp SCmpOp.eq json_lexLoad (SExpr.num 32 STy.int))
        (SExpr.cmp SCmpOp.eq json_lexLoad (SExpr.num 9 STy.int)))
        (SExpr.cmp SCmpOp.eq json_lexLoad (SExpr.num 10 STy.int)))
        (SExpr.cmp SCmpOp.eq json_lexLoad (SExpr.num 13 STy.int))) hlt hval
  simp only [evalCond]
  rw [hland]
  simp [Val.truthy, hz]

/-- The whitespace loop body, run from `i` to `skipWs bs i`. -/
theorem json_lex_ws_run_aux (db tb : Block) (do' to' : Offset) (n cap k r : Nat) (m : Mem)
    (bs : Json.Bytes) (rest : SStmt) (K : SCont)
    (hn64 : n < 2 ^ 64) (hlen : n = bs.length)
    (hbytes : (Assertion.bytes db do' bs).holds m) :
    ∀ (w i : Nat), skipWs bs i - i ≤ w → i ≤ n → i < skipWs bs i →
      ∃ nn : Nat, SRunN
        ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
          json_lexWsBody, .loop json_lexWsCond json_lexWsBody (.seq rest K)⟩ nn
        (.step ⟨json_lexEnv db tb do' to' (skipWs bs i) n cap k r, m, shippedProgram, .u64,
          rest, K⟩) := by
  intro w
  induction w with
  | zero =>
      intro i hle hi hlt
      have hge : i ≤ skipWs bs i := skipWs_ge bs i
      omega
  | succ w ih =>
      intro i hle hi hlt
      have hsle : skipWs bs i ≤ n := by
        have h := jsonLexAux_skipWs_le_length (bs := bs) (i := i) (by omega)
        omega
      have hi64 : i < 2 ^ 64 := by omega
      have hlti : i < 2 ^ 64 := hi64
      by_cases hnext : i + 1 = skipWs bs i
      · -- the loop exits after this byte
        have hstop := jsonLexAux_skipWs_stop_at (bs := bs) (i := i) (by omega)
        have hcondF : evalCond (json_lexEnv db tb do' to' (i + 1) n cap k r) m
            json_lexWsCond = .ok false := by
          rcases hstop with hlen' | ⟨c', hget', hpc'⟩
          · have hjn : i + 1 = n := by omega
            subst hjn
            exact json_lex_ws_cond_false_end (bs := bs) hn64
          · have hjn' : skipWs bs i < n := by
              have hltn : skipWs bs i < bs.length := get?_some_lt hget'
              omega
            have hj64' : skipWs bs i < 2 ^ 64 := by omega
            have hws' : ¬ Whitespace c' := by
              intro hw
              have hsp : isSpaceB c' = true := isSpace_of_whitespace hw
              rw [hsp] at hpc'
              exact Bool.noConfusion hpc'
            rw [hnext]
            exact json_lex_ws_cond_false_at (m := m) (db := db) (tb := tb) (do' := do')
              (to' := to') (bs := bs) (i := skipWs bs i) (n := n) (cap := cap) (k := k)
              (r := r) hbytes hjn' hlen hn64 hj64' hget' hws'
        have hstep := json_lex_ws_body_false (env := json_lexEnv db tb do' to' i n cap k r)
          (m := m) (p := shippedProgram) (rt := .u64) (i := i) (rest := rest) (K := K)
          (by simp [json_lexEnv]) (by omega) hcondF
        refine ⟨1, ?_⟩
        rw [json_lexEnv_update_i, hnext] at hstep
        exact SRunN.step hstep (SRunN.zero _)
      · -- the loop continues
        have hlt' : i + 1 < skipWs bs i := by
          have h1 : i + 1 ≤ skipWs bs i := by omega
          exact Nat.lt_of_le_of_ne h1 hnext
        have hsle' : skipWs bs i ≤ n := hsle
        have hjn : i + 1 < n := Nat.lt_of_lt_of_le hlt' hsle'
        have hj64 : i + 1 < 2 ^ 64 := by omega
        have hib1 : i + 1 < bs.length := by omega
        have hget1 : bs.get? (i + 1) = some bs[i + 1] := List.getElem?_eq_getElem hib1
        have hws1 : Whitespace bs[i + 1] :=
          space_of_lt_skipWs (Nat.le_add_right i 1) hlt' hget1
        have hcondTrue := json_lex_ws_cond_true_at (m := m) (db := db) (tb := tb)
          (do' := do') (to' := to') (bs := bs) (i := i + 1) (n := n) (cap := cap)
          (k := k) (r := r) hbytes hjn hlen hn64 hj64 hget1 hws1
        have hstep := json_lex_ws_body_true (env := json_lexEnv db tb do' to' i n cap k r)
          (m := m) (p := shippedProgram) (rt := .u64) (i := i) (rest := rest) (K := K)
          (by simp [json_lexEnv]) (by omega) hcondTrue
        rw [json_lexEnv_update_i] at hstep
        have hgeti : bs.get? i = some bs[i] :=
          List.getElem?_eq_getElem (by omega : i < bs.length)
        have hwsi : Whitespace bs[i] := space_of_lt_skipWs (Nat.le_refl i) hlt hgeti
        have hsk : skipWs bs (i + 1) = skipWs bs i :=
          jsonLexAux_skipWs_succ hgeti (isSpace_of_whitespace hwsi)
        have hvar : skipWs bs (i + 1) - (i + 1) ≤ w := by
          rw [hsk]
          omega
        obtain ⟨nn, hrun⟩ := ih (i + 1) hvar (by omega) (by rw [hsk]; exact hlt')
        rw [hsk] at hrun
        exact ⟨nn + 1, by
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
            sRunN_append (SRunN.step hstep (SRunN.zero _)) hrun⟩

/-- The whitespace loop statement, from any `i ≤ n` to `skipWs bs i`. -/
theorem json_lex_ws_run (db tb : Block) (do' to' : Offset) (n cap k r : Nat) (m : Mem)
    (bs : Json.Bytes) (rest : SStmt) (K : SCont)
    (hn64 : n < 2 ^ 64) (hlen : n = bs.length)
    (hbytes : (Assertion.bytes db do' bs).holds m) (hi : i ≤ n) :
    ∃ nn : Nat, SRunN
      ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
        .loop json_lexWsCond json_lexWsBody, .seq rest K⟩ nn
      (.step ⟨json_lexEnv db tb do' to' (skipWs bs i) n cap k r, m, shippedProgram, .u64,
        rest, K⟩) := by
  by_cases hlt : i < skipWs bs i
  · have hi64 : i < 2 ^ 64 := by
      have h := jsonLexAux_skipWs_le_length (bs := bs) (i := i) (by omega)
      omega
    have hib : i < bs.length := by
      have h := jsonLexAux_skipWs_le_length (bs := bs) (i := i) (by omega)
      omega
    have hgeti : bs.get? i = some bs[i] := List.getElem?_eq_getElem hib
    have hwsi : Whitespace bs[i] := space_of_lt_skipWs (Nat.le_refl i) hlt hgeti
    have hin : i < n := by
      have hsle := jsonLexAux_skipWs_le_length (bs := bs) (i := i) (by omega)
      omega
    have hcondTrue := json_lex_ws_cond_true_at (m := m) (db := db) (tb := tb) (do' := do')
      (to' := to') (bs := bs) (i := i) (n := n) (cap := cap) (k := k) (r := r)
      hbytes hin hlen hn64 hi64 hgeti hwsi
    have hstep1 : SStep ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
        .loop json_lexWsCond json_lexWsBody, .seq rest K⟩
        (.step ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
          json_lexWsBody, .loop json_lexWsCond json_lexWsBody (.seq rest K)⟩) :=
      SStep.loopEnter (SResume.loopTrue hcondTrue)
    obtain ⟨nn, hrun⟩ := json_lex_ws_run_aux db tb do' to' n cap k r m bs rest K hn64 hlen
      hbytes (skipWs bs i - i) i (Nat.le_refl _) hi hlt
    exact ⟨nn + 1, by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        sRunN_append (SRunN.step hstep1 (SRunN.zero _)) hrun⟩
  · -- no whitespace at the cursor: the loop exits immediately
    have heq : skipWs bs i = i := Nat.le_antisymm (Nat.le_of_not_lt hlt) (skipWs_ge bs i)
    have hcondF : evalCond (json_lexEnv db tb do' to' i n cap k r) m json_lexWsCond =
        .ok false := by
      by_cases hin : i < n
      · have hstop := jsonLexAux_skipWs_stop_at (bs := bs) (i := i) (by omega)
        rw [heq] at hstop
        rcases hstop with hlen' | ⟨c', hget', hpc'⟩
        · omega
        · have hws' : ¬ Whitespace c' := by
            intro hw
            have hsp : isSpaceB c' = true := isSpace_of_whitespace hw
            rw [hsp] at hpc'
            exact Bool.noConfusion hpc'
          exact json_lex_ws_cond_false_at (m := m) (db := db) (tb := tb) (do' := do')
            (to' := to') (bs := bs) (i := i) (n := n) (cap := cap) (k := k) (r := r)
            hbytes hin hlen hn64 (by omega) hget' hws'
      · have hjn : i = n := by omega
        subst hjn
        exact json_lex_ws_cond_false_end (bs := bs) hn64
    have hstep1 : SStep ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
        .loop json_lexWsCond json_lexWsBody, .seq rest K⟩
        (.step ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
          rest, K⟩) :=
      SStep.loopEnter (SResume.loopFalse hcondF SResume.seq)
    refine ⟨1, ?_⟩
    rw [heq]
    exact SRunN.step hstep1 (SRunN.zero _)

/-! ## Byte-list agreement, continuation chains, and the scan call -/

/-- Two byte lists describing the same cells at the same block are equal. -/
theorem json_lex_bytes_eq {m : Mem} {db : Block} {do' : Offset} {bs bs' : Json.Bytes}
    (h1 : (Assertion.bytes db do' bs).holds m)
    (h2 : (Assertion.bytes db do' bs').holds m)
    (hlen : bs.length = bs'.length) : bs = bs' := by
  apply List.ext_getElem
  · exact hlen
  · intro i hi hi'
    have c1 := h1 i hi
    have c2 := h2 i hi'
    exact MemVal.byte.inj (Option.some.inj (c1.symm.trans c2))

/-- The packed recogniser word is below `2^64`. -/
theorem json_lex_scanTokenWord_lt {bs : Json.Bytes} (h30 : bs.length < 2 ^ 30) (i : Nat) :
    scanTokenWord bs i < 2 ^ 64 := by
  unfold scanTokenWord
  cases h : tokenAt bs i with
  | none => decide
  | some tk =>
      have hb := tokenAt_stop_bounds h
      have hk := kindTag_lt tk.kind
      have h1 : tk.stop ≤ 2 ^ 30 - 1 := by omega
      have h2 : kindTag tk.kind ≤ 15 := by omega
      have h3 : tk.stop * 16 ≤ (2 ^ 30 - 1) * 16 := Nat.mul_le_mul_right 16 h1
      have h4 : tk.stop * 16 + kindTag tk.kind ≤ (2 ^ 30 - 1) * 16 + 15 :=
        Nat.add_le_add h3 h2
      have h5 : (2 ^ 30 - 1) * 16 + 15 < 2 ^ 64 := by decide
      exact Nat.lt_of_le_of_lt h4 h5

/-- The lexer body's tail continuation: the final `return k * 16;`, then the
caller's. -/
def json_lexK (K : SCont) : SCont := .seq (.ret (some json_lexRetExpr)) K

/-- The outer loop's continuation. -/
def json_lexLoopK (K : SCont) : SCont :=
  .loop json_lexOuterCond json_lexOuterBody (json_lexK K)

/-- A continuation with a `return` in front passes returns to its tail. -/
theorem json_lex_retpass_cons (e : SExpr) (K : SCont) : RetPass (.seq (.ret (some e)) K) K :=
  fun h => SResumeRet.seq h

/-- Prepending a statement to a passing continuation keeps it passing. -/
theorem json_lex_retpass_seq {b : SStmt} {kw k : SCont} (h : RetPass kw k) :
    RetPass (.seq b kw) k := fun hr => SResumeRet.seq (h hr)

theorem json_lex_retpass_lexK (K : SCont) : RetPass (json_lexK K) K :=
  json_lex_retpass_cons _ K

/-- The argument list of the `scan_token` call as the lexer evaluates it. -/
theorem json_lex_evalArgs_scan (db tb : Block) (do' to' : Offset) (j n cap k r : Nat)
    (hj64 : j < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalArgs (json_lexEnv db tb do' to' j n cap k r) (m := m)
      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] [.ptr .u8, .u64, .u64] =
      .ok [.ptr db do', .int (j : Int), .int (n : Int)] := by
  have hptr : castVal (.ptr .u8) (.ptr .u8) (.ptr db do') = .ok (.ptr db do') := rfl
  have hj0 : 0 ≤ (j : Int) := by omega
  have hn0 : 0 ≤ (n : Int) := by omega
  have hjI : (j : Int) < 18446744073709551616 := by
    have h : (j : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hj64
    simpa using h
  have hnI : (n : Int) < 18446744073709551616 := by
    have h : (n : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hn64
    simpa using h
  have hj : castVal .u64 .u64 (.int (j : Int)) = .ok (.int (j : Int)) :=
    json_lex_cast_u64_u64_canon hj0 hjI
  have hn : castVal .u64 .u64 (.int (n : Int)) = .ok (.int (n : Int)) :=
    json_lex_cast_u64_u64_canon hn0 hnI
  simp [evalArgs, evalExpr, SExpr.ty, json_lexEnv_data, json_lexEnv_i, json_lexEnv_n,
    hptr, hj, hn]

/-- The `scan_token` call site: the callee body run, the return conversion, the
frame binding and the caller's resumption, at the lexer's own environment. -/
theorem json_lex_scan_call {db tb : Block} {do' to' : Offset} {j n cap k r : Nat} {m : Mem}
    {rest : SStmt} {K : SCont}
    (hpre : scanTokenPre [.ptr db do', .int (j : Int), .int (n : Int)] m)
    (hj64 : j < 2 ^ 64) (hn64 : n < 2 ^ 64) (h30 : n < 2 ^ 30) :
    ∃ (nn w : Nat), SRunN
        ⟨json_lexEnv db tb do' to' j n cap k r, m, shippedProgram, .u64,
          json_lexScanCall, .seq rest K⟩ nn
        (.step ⟨json_lexEnv db tb do' to' j n cap k w, m, shippedProgram, .u64, rest, K⟩) ∧
      scanTokenPost [.ptr db do', .int (j : Int), .int (n : Int)] m (.int (w : Int)) m := by
  obtain ⟨f, v, m', hfn, hpost, n', e, env', kw, hbody, hpass, he, hcast⟩ :=
    scan_token_run_universal [.ptr db do', .int (j : Int), .int (n : Int)] m
      (.frame (json_lexEnv db tb do' to' j n cap k r) (some ("r", .u64)) .u64 (.seq rest K)) hpre
  obtain ⟨b', o', i', n'', bs', hargs, hlen', hbytes', hm', hv⟩ := hpost
  -- inject the argument list
  have hinj := hargs
  simp only [List.cons.injEq, and_true] at hinj
  obtain ⟨hptrEq, hintj, hintn⟩ := hinj
  have hb' : db = b' := (Val.ptr.inj hptrEq).1
  have ho' : do' = o' := (Val.ptr.inj hptrEq).2
  have hi' : i' = j := Int.ofNat.inj (Val.int.inj hintj).symm
  have hn'' : n'' = n := Int.ofNat.inj (Val.int.inj hintn).symm
  rw [← hb', ← ho'] at hbytes'
  rw [hi'] at hv
  have hlenb : n = bs'.length := hn'' ▸ hlen'
  -- the post's word is the packed recogniser word, and the heap is unchanged
  have hw : v = .int (scanTokenWord bs' j : Int) := hv
  have hw64 : (scanTokenWord bs' j : Int) < 18446744073709551616 := by
    have hlt : scanTokenWord bs' j < 2 ^ 64 :=
      json_lex_scanTokenWord_lt (by rw [← hlenb]; exact h30) j
    have h := Int.ofNat_lt.mpr hlt
    simpa using h
  have hw0 : 0 ≤ (scanTokenWord bs' j : Int) := Int.natCast_nonneg _
  have hret : f.ret = .u64 := by
    have h : (shippedProgram.lookup "scan_token").map (fun g => g.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hparams : f.params.map (·.2) = [.ptr .u8, .u64, .u64] := by
    have h : (shippedProgram.lookup "scan_token").map (fun g => g.params.map (·.2)) =
        some [.ptr .u8, .u64, .u64] := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hargse : evalArgs (json_lexEnv db tb do' to' j n cap k r) m
      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (f.params.map (·.2)) =
      .ok [.ptr db do', .int (j : Int), .int (n : Int)] := by
    rw [hparams]
    exact json_lex_evalArgs_scan db tb do' to' j n cap k r hj64 hn64
  have hcast2 : castVal f.ret .u64 v = .ok (.int (scanTokenWord bs' j : Int)) := by
    rw [hret, hw]
    exact json_lex_cast_u64_u64_canon hw0 hw64
  obtain ⟨nn, hrun⟩ := sStep_call_body_run_some
    (p := shippedProgram) (fname := "scan_token") (argsText :=
      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64])
    (env := json_lexEnv db tb do' to' j n cap k r) (m := m) (retTy := .u64)
    (x := "r") (t := .u64) (rest := rest) (k := K)
    (vs := [.ptr db do', .int (j : Int), .int (n : Int)]) (v := v) (vRet := v)
    (e := e) (env' := env') (kw := kw) (m' := m') hfn hargse hbody hpass he hcast hcast2
  refine ⟨nn, scanTokenWord bs' j, ?_, ?_⟩
  · rw [hm'] at hrun
    rw [json_lexEnv_update_r] at hrun
    simpa [json_lexScanCall] using hrun
  · exact ⟨db, do', j, n, bs', rfl, hlenb, hbytes', rfl, rfl⟩

/-! ## The record store -/

/-- The tape address expression `2 + k` evaluates to `k + 2`. -/
theorem json_lex_eval_addr_k {env : Env} {m : Mem} {k : Nat}
    (hk : env "k" = some (.int (k : Int))) (hk2 : k + 2 < 2 ^ 64) :
    evalExpr env m (.arith .add (.num 2 .int) (.var "k" .u64) .u64) =
      .ok (.int ((k + 2 : Nat) : Int)) := by
  have hk64 : k < 2 ^ 64 := by omega
  have hk0 : 0 ≤ (k : Int) := by omega
  have hkI : (k : Int) < 18446744073709551616 := by
    have h : (k : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hk64
    simpa using h
  have ha : evalExpr env m (.num 2 .int) = .ok (.int 2) := rfl
  have hb : evalExpr env m (.var "k" .u64) = .ok (.int (k : Int)) := by
    simp [evalExpr, hk]
  have hca : castVal (SExpr.num 2 STy.int).ty .u64 (.int 2) = .ok (.int 2) := by
    have h := json_lex_cast_int_u64 2 (by decide)
    simpa [SExpr.ty] using h
  have hcb : castVal (SExpr.var "k" STy.u64).ty .u64 (.int (k : Int)) = .ok (.int (k : Int)) := by
    simpa [SExpr.ty] using json_lex_cast_u64_u64_canon hk0 hkI
  simpa [Nat.add_comm] using
    (json_lex_eval_arith_add_nat (a := .num 2 .int) (b := .var "k" .u64) (x := 2) (y := k)
      ha hb hca hcb (by omega))

/-- Storing a `u64` word at the lexer's `tape[2 + k]`. -/
theorem json_lex_storeLValue_record {env : Env} {m : Mem} {blk : Alloc} {tb : Block}
    {to' : Offset} {k : Nat} {w : Int}
    (henv : env "tape" = some (.ptr tb to')) (hk : env "k" = some (.int (k : Int)))
    (hblk : m.blocks tb = some blk)
    (hin : to' + 8 * (2 + k) + 8 ≤ blk.size)
    (hk2 : k + 2 < 2 ^ 64) (hal : to' % 8 = 0)
    (hw : blk.canWrite (to' + 8 * (2 + k)) 8 = true)
    (h0 : 0 ≤ w) (h1 : w < 2 ^ 64) :
    storeLValue env m
      (.index (.var "tape" (.ptr .u64))
        (.arith .add (.num 2 .int) (.var "k" .u64) .u64) .u64) .u64 (.int w) =
      .ok (storedU64 m blk tb (to' + 8 * (2 + k)) w) := by
  have hcast : castVal .u64 .u64 (.int w) = .ok (.int w) := json_lex_cast_u64_u64_canon h0 h1
  have hidx := json_lex_eval_addr_k (m := m) (env := env) hk hk2
  have hdim : Ty.interpret .u64 ((k + 2 : Nat) : Int) = ((k + 2 : Nat) : Int) := by
    unfold Ty.interpret
    simp only [Ty.isSigned, Ty.bitWidth, Bool.false_eq_true, if_false, Val.normalize]
    have h' : ((k + 2 : Nat) : Int) < 18446744073709551616 := by
      have h : ((k + 2 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hk2
      simpa using h
    exact Int.emod_eq_of_lt (by omega) h'
  have hscale : ((k + 2 : Nat) : Int) * 8 = ((8 * (2 + k) : Nat) : Int) := by
    have hk' : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by rw [Int.natCast_add]; rfl
    have h2k : ((2 + k : Nat) : Int) = 2 + (k : Int) := by rw [Int.natCast_add]; rfl
    rw [hk', Int.natCast_mul, h2k]
    omega
  have hcast2 : ((to' : Int) + ((k + 2 : Nat) : Int) * 8) =
      ((to' + 8 * (2 + k) : Nat) : Int) := by
    rw [hscale, Int.natCast_add]
  have hoff : ((to' : Int) + ((k + 2 : Nat) : Int) * 8).toNat = to' + 8 * (2 + k) := by
    rw [hcast2, Int.toNat_natCast]
  have hnn : ¬ ((to' : Int) + ((k + 2 : Nat) : Int) * 8 < 0) := by
    rw [hcast2]
    have h0' : (0 : Int) ≤ ((to' + 8 * (2 + k) : Nat) : Int) := by
      exact Int.natCast_nonneg _
    omega
  have hbig : to' + 8 * (2 + k) ≤ blk.size :=
    Nat.le_trans (Nat.le_add_right _ 8) hin
  have hle : ((to' : Int) + ((k + 2 : Nat) : Int) * 8).toNat ≤ blk.size := by
    rw [hoff]
    exact hbig
  have hnn' : ¬ (((to' + 8 * (2 + k) : Nat) : Int) < 0) := by
    have h0' : (0 : Int) ≤ ((to' + 8 * (2 + k) : Nat) : Int) := Int.natCast_nonneg _
    omega
  have hle'' : (((to' + 8 * (2 + k) : Nat) : Int)).toNat ≤ blk.size := by
    rw [Int.toNat_natCast]; exact hbig
  have hptr : m.ptrAdd (.ptr tb to') (Ty.interpret .u64 ((k + 2 : Nat) : Int) * 8) =
      .ok (.ptr tb (to' + 8 * (2 + k))) := by
    rw [hdim]
    unfold Mem.ptrAdd
    dsimp only
    rw [hcast2, if_neg hnn', hblk]
    dsimp only
    rw [if_pos hle'', Int.toNat_natCast]
  have hal' : (to' + 8 * (2 + k)) % 8 = 0 := by
    rw [Nat.add_mod, hal]
    have h8 : (8 * (2 + k)) % 8 = 0 := Nat.mul_mod_right 8 (2 + k)
    rw [h8, Nat.mod_eq_of_lt (by decide)]
  have hstore : m.store .u64 tb (to' + 8 * (2 + k)) (.int w) =
      .ok (storedU64 m blk tb (to' + 8 * (2 + k)) w) :=
    storeU64_eq_stored hblk (by omega) hal' hw
  have htape : evalExpr env m (.var "tape" (.ptr .u64)) = .ok (.ptr tb to') := by
    simp [evalExpr, henv]
  have haddr : evalAddr env m
      (.index (.var "tape" (.ptr .u64))
        (.arith .add (.num 2 .int) (.var "k" .u64) .u64) .u64) =
      .ok (tb, to' + 8 * (2 + k)) := by
    rw [frag_evalAddr_index (a := .var "tape" (.ptr .u64))
      (i := .arith .add (.num 2 .int) (.var "k" .u64) .u64) (t := .u64) htape hidx]
    simp only [SExpr.ty, STy.target]
    rw [show m.ptrAdd (.ptr tb to')
        (Ty.interpret .u64 ((k + 2 : Nat) : Int) * (Ty.sizeOf .u64 : Int)) =
        .ok (.ptr tb (to' + 8 * (2 + k))) from hptr]
  simp [storeLValue, hcast, haddr, SLValue.ty, STy.target, Chunk.ofTy?, hstore]

/-- One record store step, from the lexer's own environment. -/
theorem json_lex_store_step {db tb : Block} {do' to' : Offset} {j n cap k r : Nat} {m : Mem}
    {blk : Alloc} {w : Int} {rest : SStmt} {K : SCont}
    (hblk : m.blocks tb = some blk)
    (hin : to' + 8 * (2 + k) + 8 ≤ blk.size)
    (hk2 : k + 2 < 2 ^ 64) (hal : to' % 8 = 0)
    (hw : blk.canWrite (to' + 8 * (2 + k)) 8 = true)
    (hwval : evalExpr (json_lexEnv db tb do' to' j n cap k r) m json_lexRecordWord =
      .ok (.int w))
    (h0 : 0 ≤ w) (h1 : w < 2 ^ 64) :
    SStep ⟨json_lexEnv db tb do' to' j n cap k r, m, shippedProgram, .u64,
        json_lexRecordStore, .seq rest K⟩
      (.step ⟨json_lexEnv db tb do' to' j n cap k r,
        storedU64 m blk tb (to' + 8 * (2 + k)) w, shippedProgram, .u64, rest, K⟩) := by
  have henv : (json_lexEnv db tb do' to' j n cap k r) "tape" = some (.ptr tb to') :=
    json_lexEnv_tape ..
  have hk : (json_lexEnv db tb do' to' j n cap k r) "k" = some (.int (k : Int)) :=
    json_lexEnv_k ..
  have hstore := json_lex_storeLValue_record (env := json_lexEnv db tb do' to' j n cap k r)
    (m := m) (blk := blk) (tb := tb) (to' := to') (k := k) (w := w) henv hk hblk hin hk2 hal
    hw h0 h1
  exact SStep.assignHeap hwval hstore SResume.seq

/-! ## Loop-continuation passing, the long literal cast, and the record word -/

theorem json_lex_retpass_loop {c : SExpr} {body : SStmt} {kw k : SCont} (h : RetPass kw k) :
    RetPass (.loop c body kw) k := fun hr => SResumeRet.loop (h hr)

theorem json_lex_retpass_LP (K : SCont) : RetPass (json_lexLoopK K) K :=
  json_lex_retpass_loop (json_lex_retpass_lexK K)

/-- A small `long` literal as an `int` value. -/
theorem json_lex_interpret_long {x : Int} (h0 : 0 ≤ x) (hx : x < 2 ^ 63) :
    Ty.interpret .i64 x = x := by
  have h64 : x % (2 : Int) ^ 64 = x :=
    Int.emod_eq_of_lt h0 (by rw [show (2 : Int) ^ 64 = 18446744073709551616 from by decide]; omega)
  have hsub : (2 : Int) ^ (64 - 1) = 9223372036854775808 := by decide
  unfold Ty.interpret Val.signedValue Val.normalize
  simp only [Ty.isSigned, Ty.bitWidth, if_true, h64, hsub]
  by_cases h : x < 9223372036854775808
  · simp [h]
  · omega

/-- Casting a small `long` literal to `u64`. -/
theorem json_lex_cast_long_u64 (n : Nat) (hn : (n : Int) < 2 ^ 63) :
    castVal .long .u64 (.int (n : Int)) = .ok (.int ((n : Int) % 2 ^ 64)) := by
  have h0 : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  have hx : (n : Int) < 9223372036854775808 := by
    have h : (n : Int) < ((2 ^ 63 : Nat) : Int) := by
      exact hn
    simpa using h
  have hint : Ty.interpret .i64 (n : Int) = (n : Int) := json_lex_interpret_long h0 (by omega)
  have hstep : castVal .long .u64 (.int (n : Int)) =
      .ok (.int (Val.normalize 64 (Ty.interpret .i64 (n : Int)))) := rfl
  rw [hstep, hint]
  rfl

/-- The packed record word as the lexer evaluates it. -/
theorem json_lex_eval_record_word {env : Env} {m : Mem} {rd i : Nat} {tk : Json.Token}
    (hi : env "i" = some (.int (i : Int))) (hr : env "r" = some (.int (rd : Int)))
    (hmod : rd % 16 = kindTag tk.kind) (hdiv : rd / 16 = tk.stop)
    (hrd64 : rd < 2 ^ 64) (hi30 : i < 2 ^ 30) (hstop30 : tk.stop < 2 ^ 30)
    (hstart : tk.start = i) :
    evalExpr env m json_lexRecordWord =
      .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)) := by
  have hrd0 : 0 ≤ (rd : Int) := by omega
  have hrdI : (rd : Int) < 18446744073709551616 := by
    have h : (rd : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hrd64
    simpa using h
  have hi0 : 0 ≤ (i : Int) := by omega
  have hiI : (i : Int) < 18446744073709551616 := by
    have h : i < 2 ^ 64 := by omega
    have h' : (i : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr h
    simpa using h'
  have hvarR : evalExpr env m (.var "r" .u64) = .ok (.int (rd : Int)) := by
    simp [evalExpr, hr]
  have hvarI : evalExpr env m (.var "i" .u64) = .ok (.int (i : Int)) := by
    simp [evalExpr, hi]
  have hc16 : evalExpr env m (.num 16 .int) = .ok (.int 16) := rfl
  have hcB : evalExpr env m (.num 17179869184 .long) = .ok (.int 17179869184) := rfl
  have hcast16 : castVal (SExpr.num 16 STy.int).ty .u64 (.int 16) = .ok (.int 16) := by
    have h := json_lex_cast_int_u64 16 (by decide)
    simpa [SExpr.ty] using h
  have hcastB : castVal (SExpr.num 17179869184 STy.long).ty .u64 (.int 17179869184) =
      .ok (.int 17179869184) := by
    have h := json_lex_cast_long_u64 17179869184 (by decide)
    simpa [SExpr.ty] using h
  have hmodE : evalExpr env m (.arith .mod (.var "r" .u64) (.num 16 .int) .u64) =
      .ok (.int ((rd % 16 : Nat) : Int)) :=
    json_lex_eval_arith_mod16 (a := .var "r" .u64) hvarR
      (json_lex_cast_u64_u64_canon hrd0 hrdI) hrd0 hrdI
  have hmulI : evalExpr env m (.arith .mul (.var "i" .u64) (.num 16 .int) .u64) =
      .ok (.int ((i * 16 : Nat) : Int)) :=
    json_lex_eval_arith_mul_nat (a := .var "i" .u64) (b := .num 16 .int) (x := i) (y := 16)
      hvarI hc16 (json_lex_cast_u64_u64_canon hi0 hiI) hcast16
      (by omega) (by decide) (by omega)
  have hmodlt : (rd % 16 : Nat) < 2 ^ 64 := by omega
  have himul : (i * 16 : Nat) < 2 ^ 64 := by omega
  have hadd1b : (rd % 16 : Nat) + i * 16 < 2 ^ 64 := by omega
  have hadd1 : evalExpr env m
      (.arith .add (.arith .mod (.var "r" .u64) (.num 16 .int) .u64)
        (.arith .mul (.var "i" .u64) (.num 16 .int) .u64) .u64) =
      .ok (.int (((rd % 16) + i * 16 : Nat) : Int)) :=
    json_lex_eval_arith_add_nat (a := .arith .mod (.var "r" .u64) (.num 16 .int) .u64)
      (b := .arith .mul (.var "i" .u64) (.num 16 .int) .u64)
      (x := rd % 16) (y := i * 16) hmodE hmulI
      (by simpa [SExpr.ty] using json_lex_cast_u64_u64_canon (x := ((rd % 16 : Nat) : Int))
            (by omega) (by exact_mod_cast hmodlt))
      (by simpa [SExpr.ty] using json_lex_cast_u64_u64_canon (x := ((i * 16 : Nat) : Int))
            (by omega) (by exact_mod_cast himul))
      hadd1b
  have hdivE : evalExpr env m (.arith .div (.var "r" .u64) (.num 16 .int) .u64) =
      .ok (.int ((rd / 16 : Nat) : Int)) :=
    json_lex_eval_arith_div16_nat (a := .var "r" .u64) hvarR
      (json_lex_cast_u64_u64_canon hrd0 hrdI) hrd64
  have hdivB : ((rd / 16) * 17179869184 : Nat) < 2 ^ 64 := by
    rw [hdiv]
    have hle : tk.stop ≤ 2 ^ 30 - 1 := by omega
    calc tk.stop * 17179869184 ≤ (2 ^ 30 - 1) * 17179869184 := Nat.mul_le_mul_right _ hle
      _ < 2 ^ 64 := by decide
  have hmulB : evalExpr env m
      (.arith .mul (.arith .div (.var "r" .u64) (.num 16 .int) .u64)
        (.num 17179869184 .long) .u64) =
      .ok (.int (((rd / 16) * 17179869184 : Nat) : Int)) :=
    json_lex_eval_arith_mul_nat (a := .arith .div (.var "r" .u64) (.num 16 .int) .u64)
      (b := .num 17179869184 .long) (x := rd / 16) (y := 17179869184) hdivE hcB
      (by simpa [SExpr.ty] using json_lex_cast_u64_u64_canon (x := ((rd / 16 : Nat) : Int))
            (by omega) (by exact_mod_cast (by omega : rd / 16 < 2 ^ 64)))
      (by have h : (17179869184 : Int) % 18446744073709551616 = 17179869184 :=
            Int.emod_eq_of_lt (by decide) (by decide)
          simpa [SExpr.ty, h] using hcastB)
      (by omega) (by decide) hdivB
  have hsum_eq : ((rd % 16) + i * 16 + (rd / 16) * 17179869184 : Nat) =
      encodeRecord tk.kind tk.start tk.stop := by
    rw [hstart, hmod, hdiv]
    exact (jsonLexAux_encodeRecord_eq (tk := tk) (i := i)).symm
  have hsumB : ((rd % 16) + i * 16 + (rd / 16) * 17179869184 : Nat) < 2 ^ 64 := by
    rw [hsum_eq]
    exact encodeRecord_lt tk.kind (by omega) (by omega)
  have hsum : evalExpr env m json_lexRecordWord =
      .ok (.int (((rd % 16) + i * 16 + (rd / 16) * 17179869184 : Nat) : Int)) := by
    have h := json_lex_eval_arith_add_nat (a := .arith .add
        (.arith .mod (.var "r" .u64) (.num 16 .int) .u64)
        (.arith .mul (.var "i" .u64) (.num 16 .int) .u64) .u64)
      (b := .arith .mul (.arith .div (.var "r" .u64) (.num 16 .int) .u64)
        (.num 17179869184 .long) .u64)
      (x := (rd % 16) + i * 16) (y := (rd / 16) * 17179869184)
      hadd1 hmulB
      (by simpa [SExpr.ty] using json_lex_cast_u64_u64_canon
            (x := (((rd % 16) + i * 16 : Nat) : Int)) (by omega) (by exact_mod_cast hadd1b))
      (by simpa [SExpr.ty] using json_lex_cast_u64_u64_canon
            (x := (((rd / 16) * 17179869184 : Nat) : Int)) (by omega)
            (by exact_mod_cast hdivB))
      hsumB
    simpa [json_lexRecordWord, Nat.add_assoc] using h
  rw [hsum, hsum_eq]

/-! ## Step chains for one outer iteration -/

/-- From the outer body's entry through the whitespace run to the `if`. -/
theorem json_lex_enter_ite {db tb : Block} {do' to' : Offset} {n cap k r : Nat} {m : Mem}
    {bs : Json.Bytes} {K : SCont} {i : Nat}
    (hn64 : n < 2 ^ 64) (hlen : n = bs.length)
    (hbytes : (Assertion.bytes db do' bs).holds m) (hi : i ≤ n) :
    ∃ nn : Nat, SRunN
      ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
        json_lexOuterBody, json_lexLoopK K⟩ nn
      (.step ⟨json_lexEnv db tb do' to' (skipWs bs i) n cap k r, m, shippedProgram, .u64,
        .ite json_lexOuterCond json_lexBlock .skip, json_lexLoopK K⟩) := by
  have hseq1 : SStep ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
      json_lexOuterBody, json_lexLoopK K⟩
      (.step ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
        .loop json_lexWsCond json_lexWsBody,
        .seq (.ite json_lexOuterCond json_lexBlock .skip) (json_lexLoopK K)⟩) :=
    SStep.seqStep
  obtain ⟨nws, hws⟩ := json_lex_ws_run db tb do' to' n cap k r m bs
    (.ite json_lexOuterCond json_lexBlock .skip) (json_lexLoopK K) hn64 hlen hbytes hi
  exact ⟨nws + 1, by
    simpa [Nat.add_comm] using sRunN_append (SRunN.step hseq1 (SRunN.zero _)) hws⟩

/-- Through the `if` and the scan call to the lexer's after-scan statement. -/
theorem json_lex_ite_scan {db tb : Block} {do' to' : Offset} {n cap k r : Nat} {m : Mem}
    {bs : Json.Bytes} {K : SCont} {j : Nat}
    (hn64 : n < 2 ^ 64) (h30 : n < 2 ^ 30) (hlen : n = bs.length)
    (hbytes : (Assertion.bytes db do' bs).holds m) (hj : j < n) :
    ∃ (nn w : Nat), SRunN
        ⟨json_lexEnv db tb do' to' j n cap k r, m, shippedProgram, .u64,
          .ite json_lexOuterCond json_lexBlock .skip, json_lexLoopK K⟩ nn
        (.step ⟨json_lexEnv db tb do' to' j n cap k w, m, shippedProgram, .u64,
          json_lexAfterScan, json_lexLoopK K⟩) ∧
      scanTokenPost [.ptr db do', .int (j : Int), .int (n : Int)] m (.int (w : Int)) m := by
  have hj64 : j < 2 ^ 64 := by omega
  have hcondJ0 := json_lex_eval_outer_cond (env := json_lexEnv db tb do' to' j n cap k r)
    (m := m) (by simp [json_lexEnv]) (by simp [json_lexEnv]) hj64 hn64
  have hcondJ : evalCond (json_lexEnv db tb do' to' j n cap k r) m json_lexOuterCond =
      .ok true := by simpa [hj] using hcondJ0
  have hite : SStep ⟨json_lexEnv db tb do' to' j n cap k r, m, shippedProgram, .u64,
      .ite json_lexOuterCond json_lexBlock .skip, json_lexLoopK K⟩
      (.step ⟨json_lexEnv db tb do' to' j n cap k r, m, shippedProgram, .u64,
        json_lexBlock, json_lexLoopK K⟩) := SStep.iteTrue hcondJ
  have hblock : SStep ⟨json_lexEnv db tb do' to' j n cap k r, m, shippedProgram, .u64,
      json_lexBlock, json_lexLoopK K⟩
      (.step ⟨json_lexEnv db tb do' to' j n cap k r, m, shippedProgram, .u64,
        json_lexScanCall, .seq json_lexAfterScan (json_lexLoopK K)⟩) := SStep.seqStep
  have hpre : scanTokenPre [.ptr db do', .int (j : Int), .int (n : Int)] m :=
    ⟨db, do', j, n, bs, rfl, by omega, hlen, h30, hbytes⟩
  obtain ⟨nscan, w, hscan, hpost⟩ :=
    json_lex_scan_call (rest := json_lexAfterScan) (K := json_lexLoopK K) hpre hj64 hn64 h30
  refine ⟨nscan + 1 + 1, w, ?_, hpost⟩
  have h1 : SRunN ⟨json_lexEnv db tb do' to' j n cap k r, m, shippedProgram, .u64,
      json_lexBlock, json_lexLoopK K⟩ (nscan + 1)
      (.step ⟨json_lexEnv db tb do' to' j n cap k w, m, shippedProgram, .u64,
        json_lexAfterScan, json_lexLoopK K⟩) := by
    simpa [Nat.add_comm] using sRunN_append (SRunN.step hblock (SRunN.zero _)) hscan
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    sRunN_append (SRunN.step hite (SRunN.zero _)) h1

/-- The continuations after the zero test, the capacity test, and the store. -/
def json_lexK0 (K : SCont) : SCont :=
  .seq (.seq json_lexCapTest (.seq json_lexRecordStore (.seq json_lexIncK json_lexSetI)))
    (json_lexLoopK K)

def json_lexK1 (K : SCont) : SCont :=
  .seq (.seq json_lexRecordStore (.seq json_lexIncK json_lexSetI)) (json_lexLoopK K)

def json_lexK2 (K : SCont) : SCont :=
  .seq (.seq json_lexIncK json_lexSetI) (json_lexLoopK K)

theorem json_lex_retpass_K0 (K : SCont) : RetPass (json_lexK0 K) K :=
  json_lex_retpass_seq (json_lex_retpass_LP K)

theorem json_lex_retpass_K1 (K : SCont) : RetPass (json_lexK1 K) K :=
  json_lex_retpass_seq (json_lex_retpass_LP K)

/-- Through the zero test's false branch to the capacity test. -/
theorem json_lex_zero_false {db tb : Block} {do' to' : Offset} {j n cap k r : Nat} {m : Mem}
    {K : SCont} {w : Nat}
    (hcondZF : evalCond (json_lexEnv db tb do' to' j n cap k w) m json_lexZeroCond = .ok false) :
    ∃ nn : Nat, SRunN
      ⟨json_lexEnv db tb do' to' j n cap k w, m, shippedProgram, .u64, json_lexAfterScan,
        json_lexLoopK K⟩ nn
      (.step ⟨json_lexEnv db tb do' to' j n cap k w, m, shippedProgram, .u64, json_lexCapTest,
        json_lexK1 K⟩) := by
  have h1 : SStep ⟨json_lexEnv db tb do' to' j n cap k w, m, shippedProgram, .u64,
      json_lexAfterScan, json_lexLoopK K⟩
      (.step ⟨json_lexEnv db tb do' to' j n cap k w, m, shippedProgram, .u64, json_lexZeroTest,
        json_lexK0 K⟩) := SStep.seqStep
  have h2 : SStep ⟨json_lexEnv db tb do' to' j n cap k w, m, shippedProgram, .u64,
      json_lexZeroTest, json_lexK0 K⟩
      (.step ⟨json_lexEnv db tb do' to' j n cap k w, m, shippedProgram, .u64, .skip,
        json_lexK0 K⟩) := SStep.iteFalse hcondZF
  have h3 : SStep ⟨json_lexEnv db tb do' to' j n cap k w, m, shippedProgram, .u64, .skip,
      json_lexK0 K⟩
      (.step ⟨json_lexEnv db tb do' to' j n cap k w, m, shippedProgram, .u64,
        .seq json_lexCapTest (.seq json_lexRecordStore (.seq json_lexIncK json_lexSetI)),
        json_lexLoopK K⟩) := SStep.skipStep SResume.seq
  have h4 : SStep ⟨json_lexEnv db tb do' to' j n cap k w, m, shippedProgram, .u64,
      .seq json_lexCapTest (.seq json_lexRecordStore (.seq json_lexIncK json_lexSetI)),
      json_lexLoopK K⟩
      (.step ⟨json_lexEnv db tb do' to' j n cap k w, m, shippedProgram, .u64, json_lexCapTest,
        json_lexK1 K⟩) := SStep.seqStep
  exact ⟨4, by
    simpa [Nat.add_assoc] using
      sRunN_append (SRunN.step h1 (SRunN.zero _))
        (sRunN_append (SRunN.step h2 (SRunN.zero _))
          (sRunN_append (SRunN.step h3 (SRunN.zero _))
            (SRunN.step h4 (SRunN.zero _))))⟩

/-- The increment `k = k + 1`. -/
theorem json_lex_inc_step {db tb : Block} {do' : Block} {to' : Offset} {j n cap k r : Nat}
    {m : Mem} {rest : SStmt} {K : SCont}
    (hk1 : k + 1 < 2 ^ 64) :
    SStep ⟨json_lexEnv db tb do' to' j n cap k r, m, shippedProgram, .u64, json_lexIncK,
        .seq rest K⟩
      (.step ⟨json_lexEnv db tb do' to' j n cap (k + 1) r, m, shippedProgram, .u64, rest, K⟩) := by
  have hk64 : k < 2 ^ 64 := by omega
  have hk0 : 0 ≤ (k : Int) := by omega
  have hkI : (k : Int) < 18446744073709551616 := by
    have h : (k : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hk64
    simpa using h
  have he : evalExpr (json_lexEnv db tb do' to' j n cap k r) m
      (.arith .add (.var "k" .u64) (.num 1 .int) .u64) =
      .ok (.int ((k + 1 : Nat) : Int)) :=
    json_lex_eval_arith_add_nat (a := .var "k" .u64) (b := .num 1 .int) (x := k) (y := 1)
      (by simp [evalExpr, json_lexEnv]) (by simp [evalExpr])
      (json_lex_cast_u64_u64_canon hk0 hkI)
      (by have h := json_lex_cast_int_u64 1 (by decide); simpa [SExpr.ty] using h) hk1
  have hbig : ((k + 1 : Nat) : Int) < 18446744073709551616 := by
    have h : ((k + 1 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hk1
    simpa using h
  have hc : castVal .u64 .u64 (.int ((k + 1 : Nat) : Int)) = .ok (.int ((k + 1 : Nat) : Int)) :=
    json_lex_cast_u64_u64_canon (by omega) hbig
  have h := SStep.assignLocal (p := shippedProgram) (retTy := .u64) (x := "k")
    (k := .seq rest K) he hc SResume.seq
  rw [json_lexEnv_update_k] at h
  exact h

/-- The cursor move `i = r / 16`, with the loop continuing. -/
theorem json_lex_setI_cont {db tb : Block} {do' to' : Offset} {j n cap k r : Nat} {m : Mem}
    {K : SCont}
    (hr64 : r < 2 ^ 64)
    (hcondT : evalCond ((json_lexEnv db tb do' to' j n cap k r).update "i"
        (.int ((r / 16 : Nat) : Int))) m json_lexOuterCond = .ok true) :
    SStep ⟨json_lexEnv db tb do' to' j n cap k r, m, shippedProgram, .u64, json_lexSetI,
        json_lexLoopK K⟩
      (.step ⟨(json_lexEnv db tb do' to' j n cap k r).update "i"
        (.int ((r / 16 : Nat) : Int)), m, shippedProgram, .u64,
        json_lexOuterBody, json_lexLoopK K⟩) := by
  have hr0 : 0 ≤ (r : Int) := by omega
  have hrI : (r : Int) < 18446744073709551616 := by
    have h : (r : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hr64
    simpa using h
  have he : evalExpr (json_lexEnv db tb do' to' j n cap k r) m
      (.arith .div (.var "r" .u64) (.num 16 .int) .u64) =
      .ok (.int ((r / 16 : Nat) : Int)) :=
    json_lex_eval_arith_div16_nat (a := .var "r" .u64) (by simp [evalExpr, json_lexEnv])
      (json_lex_cast_u64_u64_canon hr0 hrI) hr64
  have hbig : ((r / 16 : Nat) : Int) < 18446744073709551616 := by
    have h : ((r / 16 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) :=
      Int.ofNat_lt.mpr (by omega)
    simpa using h
  have hc : castVal .u64 .u64 (.int ((r / 16 : Nat) : Int)) = .ok (.int ((r / 16 : Nat) : Int)) :=
    json_lex_cast_u64_u64_canon (by omega) hbig
  exact SStep.assignLocal (p := shippedProgram) (retTy := .u64) (x := "i")
    (k := json_lexLoopK K) he hc (SResume.loopTrue hcondT)

/-- The cursor move `i = r / 16`, with the outer loop exiting. -/
theorem json_lex_setI_exit {db tb : Block} {do' to' : Offset} {j n cap k r : Nat} {m : Mem}
    {K : SCont}
    (hr64 : r < 2 ^ 64)
    (hcondF : evalCond ((json_lexEnv db tb do' to' j n cap k r).update "i"
        (.int ((r / 16 : Nat) : Int))) m json_lexOuterCond = .ok false) :
    SStep ⟨json_lexEnv db tb do' to' j n cap k r, m, shippedProgram, .u64, json_lexSetI,
        json_lexLoopK K⟩
      (.step ⟨(json_lexEnv db tb do' to' j n cap k r).update "i"
        (.int ((r / 16 : Nat) : Int)), m, shippedProgram, .u64,
        .ret (some json_lexRetExpr), K⟩) := by
  have hr0 : 0 ≤ (r : Int) := by omega
  have hrI : (r : Int) < 18446744073709551616 := by
    have h : (r : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hr64
    simpa using h
  have he : evalExpr (json_lexEnv db tb do' to' j n cap k r) m
      (.arith .div (.var "r" .u64) (.num 16 .int) .u64) =
      .ok (.int ((r / 16 : Nat) : Int)) :=
    json_lex_eval_arith_div16_nat (a := .var "r" .u64) (by simp [evalExpr, json_lexEnv])
      (json_lex_cast_u64_u64_canon hr0 hrI) hr64
  have hbig : ((r / 16 : Nat) : Int) < 18446744073709551616 := by
    have h : ((r / 16 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) :=
      Int.ofNat_lt.mpr (by omega)
    simpa using h
  have hc : castVal .u64 .u64 (.int ((r / 16 : Nat) : Int)) = .ok (.int ((r / 16 : Nat) : Int)) :=
    json_lex_cast_u64_u64_canon (by omega) hbig
  exact SStep.assignLocal (p := shippedProgram) (retTy := .u64) (x := "i")
    (k := json_lexLoopK K) he hc (SResume.loopFalse hcondF SResume.seq)

theorem json_lex_lt_2_64_of_lt_2_30 {x : Nat} (h : x < 2 ^ 30) : x < 18446744073709551616 := by
  have h1 : x < 1073741824 := by simpa using h
  omega

theorem json_lex_k16_add_bound (k c : Nat) (hk : k ≤ 2 ^ 30) (hc : c ≤ 15) :
    k * 16 + c < 18446744073709551616 := by
  have h1 : k * 16 ≤ 2 ^ 30 * 16 := Nat.mul_le_mul_right 16 hk
  have h2 : 2 ^ 30 * 16 + 15 < 18446744073709551616 := by decide
  omega

/-- The recogniser postcondition names the same packed word as the caller's own
byte list. -/
theorem json_lex_word_eq {m : Mem} {db : Block} {do' : Offset} {bs : Json.Bytes} {j n w : Nat}
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hlen : n = bs.length)
    (hpost : scanTokenPost [.ptr db do', .int (j : Int), .int (n : Int)] m
      (.int (w : Int)) m) :
    w = scanTokenWord bs j := by
  obtain ⟨b', o', i', n'', bs', hargs, hlen', hbytes', hm', hv⟩ := hpost
  have hinj := hargs
  simp only [List.cons.injEq, and_true] at hinj
  obtain ⟨hptrEq, hintj, hintn⟩ := hinj
  injection hptrEq with hb' ho'
  have hi' : i' = j := Int.ofNat.inj (Val.int.inj hintj).symm
  have hn'' : n'' = n := Int.ofNat.inj (Val.int.inj hintn).symm
  rw [hi'] at hv
  rw [← hb', ← ho'] at hbytes'
  have hlenb : n = bs'.length := hn'' ▸ hlen'
  have hlen' : bs.length = bs'.length := by rw [← hlen, hlenb]
  have hbs : bs' = bs := json_lex_bytes_eq hbytes' hbytes hlen'.symm
  rw [hbs] at hv
  exact Int.ofNat.inj (Val.int.inj hv)

/-- One outer iteration, with a caller-supplied environment for the body entry. -/
theorem json_lex_pass (db tb : Block) (do' to' : Offset) (n cap : Nat) (m0 : Mem)
    (bs : Json.Bytes) (K : SCont)
    (hlen : n = bs.length) (h30 : n < 2 ^ 30) (hcap64 : cap < 2 ^ 64)
    (hal : to' % 8 = 0)
    (hdis : db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16) :
    ∀ (fuel' i k r : Nat) (m : Mem),
      jsonLexAux_inv db tb do' to' n cap m0 bs (fuel' + 1) i k m →
      ( (∃ (i' k' r' : Nat) (env' : Env) (m' : Mem),
            env' = json_lexEnv db tb do' to' i' n cap k' r' ∧
            jsonLexAux_inv db tb do' to' n cap m0 bs fuel' i' k' m' ∧
            ∃ nn : Nat, SRunN
              ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
                json_lexOuterBody, json_lexLoopK K⟩ nn
              (.step ⟨env', m', shippedProgram, .u64, json_lexOuterBody, json_lexLoopK K⟩))
        ∨ (∃ (nn : Nat) (v : Val) (e : SExpr) (env' : Env) (m' : Mem) (kw : SCont),
            SRunN ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
                json_lexOuterBody, json_lexLoopK K⟩ nn
              (.step ⟨env', m', shippedProgram, .u64, .ret (some e), kw⟩) ∧
            RetPass kw K ∧ evalExpr env' m' e = .ok v ∧ castVal e.ty .u64 v = .ok v ∧
            jsonLexPost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m0 v m')) := by
  intro fuel' i k r m hinv
  obtain ⟨hi_le, hki, hk_len, hk_cap, hfuel, hlex, hbytes0, hbytes, hrecm, htape, hframe,
    htok_none, htok_some⟩ := hinv
  have hn64 : n < 2 ^ 64 := by omega
  have hk64 : k < 2 ^ 64 := by
    have := refLex_length_le bs
    omega
  have hkLen30 : k < 2 ^ 30 := by
    have := refLex_length_le bs
    omega
  have hfuel_i : bs.length + 1 ≤ (fuel' + 1) + i := by omega
  obtain ⟨n1, h1⟩ := json_lex_enter_ite (db := db) (tb := tb) (do' := do') (to' := to')
    (n := n) (cap := cap) (k := k) (r := r) (m := m) (bs := bs) (K := K) (i := i)
    hn64 hlen hbytes (by omega)
  by_cases hj : skipWs bs i < n
  · -- a token starts at the cursor
    have hjlen : skipWs bs i < bs.length := by omega
    obtain ⟨n2, w, h2, hpost⟩ := json_lex_ite_scan (db := db) (tb := tb) (do' := do') (to' := to')
      (n := n) (cap := cap) (k := k) (r := r) (m := m) (bs := bs) (K := K)
      (j := skipWs bs i) hn64 h30 hlen hbytes hj
    have hw : w = scanTokenWord bs (skipWs bs i) := json_lex_word_eq hbytes hlen hpost
    subst hw
    have hw64 : scanTokenWord bs (skipWs bs i) < 2 ^ 64 :=
      json_lex_scanTokenWord_lt (by rw [← hlen]; exact h30) _
    have hrun2 : SRunN ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
        json_lexOuterBody, json_lexLoopK K⟩ (n1 + n2)
        (.step ⟨json_lexEnv db tb do' to' (skipWs bs i) n cap k (scanTokenWord bs (skipWs bs i)),
          m, shippedProgram, .u64, json_lexAfterScan, json_lexLoopK K⟩) :=
      sRunN_append h1 h2
    by_cases hw0 : scanTokenWord bs (skipWs bs i) = 0
    · -- the invalid exit
      have hnoneTk : tokenAt bs (skipWs bs i) = none :=
        (jsonLexAux_scanTokenWord_eq_zero bs (skipWs bs i)).mp hw0
      have hcondZ : evalCond (json_lexEnv db tb do' to' (skipWs bs i) n cap k
          (scanTokenWord bs (skipWs bs i))) m json_lexZeroCond = .ok true := by
        have h := json_lex_eval_zero_cond (env := json_lexEnv db tb do' to' (skipWs bs i) n cap k
          (scanTokenWord bs (skipWs bs i))) (m := m) (r := scanTokenWord bs (skipWs bs i))
          (by simp [json_lexEnv]) hw64
        simpa [hw0] using h
      have heval : evalExpr (json_lexEnv db tb do' to' (skipWs bs i) n cap k
          (scanTokenWord bs (skipWs bs i))) m json_lexZeroRetExpr =
          .ok (.int ((k * 16 + 1 : Nat) : Int)) :=
        json_lex_eval_k16_add (env := json_lexEnv db tb do' to' (skipWs bs i) n cap k
          (scanTokenWord bs (skipWs bs i))) (m := m) (k := k) (c := 1) (by decide)
          (by simp [evalExpr, json_lexEnv]) hk64 (by
            have h := json_lex_k16_add_bound k 1 (by omega) (by decide)
            simpa using h)
      have hcastv : castVal json_lexZeroRetExpr.ty .u64
          (.int ((k * 16 + 1 : Nat) : Int)) = .ok (.int ((k * 16 + 1 : Nat) : Int)) := by
        have hbig : ((k * 16 + 1 : Nat) : Int) < 18446744073709551616 := by
          have h : ((k * 16 + 1 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) :=
            Int.ofNat_lt.mpr (by
              have h' := json_lex_k16_add_bound k 1 (by omega) (by decide)
              simpa using h')
          simpa using h
        simpa [SExpr.ty, json_lexZeroRetExpr] using json_lex_cast_u64_u64_canon (by omega) hbig
      have hlex0 : refLexAux bs (fuel' + 1) i = [] :=
        jsonLexAux_refLexAux_none bs fuel' i hjlen hnoneTk
      have hlexEq : refLex bs = (refLex bs).take k := by
        calc refLex bs = (refLex bs).take k ++ refLexAux bs (fuel' + 1) i := hlex
          _ = (refLex bs).take k ++ [] := by rw [hlex0]
          _ = (refLex bs).take k := List.append_nil _
      have htok : Walk.tokenize bs = none :=
        htok_none (jsonLexAux_tokenizeFrom_none hjlen hnoneTk)
      have hpostL := jsonLexAux_post_invalid hlen hbytes0 hk_len hk_cap hlexEq htape hframe htok
      have hrunZ : ∃ nn : Nat, SRunN ⟨json_lexEnv db tb do' to' i n cap k r, m,
          shippedProgram, .u64, json_lexOuterBody, json_lexLoopK K⟩ nn
          (.step ⟨json_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i)), m, shippedProgram, .u64,
            .ret (some json_lexZeroRetExpr), json_lexK0 K⟩) :=
        ⟨_, by
          refine sRunN_append (n' := 2) hrun2 ?_
          refine SRunN.step SStep.seqStep ?_
          exact SRunN.step (SStep.iteTrue hcondZ) (SRunN.zero _)⟩
      obtain ⟨nnZ, hrunZ⟩ := hrunZ
      refine Or.inr ⟨nnZ, .int ((k * 16 + 1 : Nat) : Int), json_lexZeroRetExpr,
        json_lexEnv db tb do' to' (skipWs bs i) n cap k (scanTokenWord bs (skipWs bs i)), m,
        json_lexK0 K, hrunZ, json_lex_retpass_K0 K, heval, hcastv, ?_⟩
      simpa using hpostL
    · -- a token at the cursor
      obtain ⟨tk, htkSome⟩ : ∃ tk, tokenAt bs (skipWs bs i) = some tk :=
        jsonLexAux_scanTokenWord_pos hw0
      have hspec := tokenAt_spec (by rw [← hlen]; exact h30) htkSome
      have htkStart : tk.start = skipWs bs i := hspec.1
      have hstop8 : tk.stop < 2 ^ 30 := by
        have := hspec.2.2.1
        omega
      have hstopLe : tk.stop ≤ bs.length := hspec.2.2.1
      have hi8j : skipWs bs i < 2 ^ 30 := by omega
      have hwordEq : scanTokenWord bs (skipWs bs i) = tk.stop * 16 + kindTag tk.kind :=
        jsonLexAux_scanTokenWord_some htkSome
      have hcondZF : evalCond (json_lexEnv db tb do' to' (skipWs bs i) n cap k
          (scanTokenWord bs (skipWs bs i))) m json_lexZeroCond = .ok false := by
        have h := json_lex_eval_zero_cond (env := json_lexEnv db tb do' to' (skipWs bs i) n cap k
          (scanTokenWord bs (skipWs bs i))) (m := m) (r := scanTokenWord bs (skipWs bs i))
          (by simp [json_lexEnv]) hw64
        simpa [hw0] using h
      by_cases hcapLt : k + 2 < cap
      · -- the record is stored; the loop continues or ends
        have hkCap64 : k + 2 < 2 ^ 64 := by
          have h : k < 18446744073709551616 := json_lex_lt_2_64_of_lt_2_30 hkLen30
          omega
        have hcondCapF : evalCond (json_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i))) m json_lexCapCond = .ok false := by
          have h := json_lex_eval_cap_cond (env := json_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i))) (m := m) (k := k) (cap := cap)
            (json_lexEnv_k ..) (json_lexEnv_cap ..) hkCap64 hcap64
          have hle : ¬ (cap ≤ k + 2) := by omega
          simpa [hle] using h
        -- the store's data
        obtain ⟨blk, hblk, hbnd⟩ :=
          jsonLexAux_inBounds_bounds (m := m) (tb := tb) (o := to' + 8 * (2 + k))
            (len := 8) (h := (hrecm (2 + k) (by omega) (by omega)).1)
        have hwcan : blk.canWrite (to' + 8 * (2 + k)) 8 = true := by
          have := (hrecm (2 + k) (by omega) (by omega)).2
          simpa [Mem.writable, hblk] using this
        have hrecE : evalExpr (json_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i))) m json_lexRecordWord =
            .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)) :=
          json_lex_eval_record_word (env := json_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i))) (m := m) (rd := scanTokenWord bs (skipWs bs i))
            (i := skipWs bs i) (tk := tk) (by simp [json_lexEnv])
            (by simp [json_lexEnv]) (jsonLexAux_scanTokenWord_mod16 htkSome)
            (jsonLexAux_scanTokenWord_div16 htkSome) hw64 hi8j hstop8 htkStart
        have henc64 : (encodeRecord tk.kind tk.start tk.stop : Int) < 2 ^ 64 := by
          have h : encodeRecord tk.kind tk.start tk.stop < 2 ^ 64 :=
            encodeRecord_lt tk.kind (by omega) (by omega)
          have h' : (encodeRecord tk.kind tk.start tk.stop : Int) < ((2 ^ 64 : Nat) : Int) :=
            Int.ofNat_lt.mpr h
          simpa using h'
        have henc0 : 0 ≤ (encodeRecord tk.kind tk.start tk.stop : Int) := by omega
        -- the steps: capacity false, store, increment
        have hstoreStep := json_lex_store_step (db := db) (tb := tb) (do' := do') (to' := to')
          (j := skipWs bs i) (n := n) (cap := cap) (k := k)
          (r := scanTokenWord bs (skipWs bs i)) (m := m) (blk := blk)
          (w := (encodeRecord tk.kind tk.start tk.stop : Int))
          (rest := .seq json_lexIncK json_lexSetI) (K := json_lexLoopK K)
          hblk hbnd (by
            have h : k < 18446744073709551616 := by
              exact json_lex_lt_2_64_of_lt_2_30 hkLen30
            omega) hal hwcan hrecE henc0 henc64
        have hincStep := json_lex_inc_step (db := db) (tb := tb) (do' := do') (to' := to')
          (j := skipWs bs i) (n := n) (cap := cap) (k := k)
          (r := scanTokenWord bs (skipWs bs i))
          (m := storedU64 m blk tb (to' + 8 * (2 + k))
            (encodeRecord tk.kind tk.start tk.stop : Int))
          (rest := json_lexSetI) (K := json_lexLoopK K)
          (by
            have h' : k < 18446744073709551616 := by
              exact json_lex_lt_2_64_of_lt_2_30 hkLen30
            have h : k + 1 < 18446744073709551616 := by omega
            simpa using h)
        have hnew64 : scanTokenWord bs (skipWs bs i) / 16 < 2 ^ 64 := by
          rw [jsonLexAux_scanTokenWord_div16 htkSome]; omega
        by_cases hcont : tk.stop < n
        · -- the loop continues
          have hdiv : scanTokenWord bs (skipWs bs i) / 16 = tk.stop :=
            jsonLexAux_scanTokenWord_div16 htkSome
          have hcondT : evalCond ((json_lexEnv db tb do' to' (skipWs bs i) n cap (k + 1)
              (scanTokenWord bs (skipWs bs i))).update "i"
              (.int ((scanTokenWord bs (skipWs bs i) / 16 : Nat) : Int)))
              (storedU64 m blk tb (to' + 8 * (2 + k))
                (encodeRecord tk.kind tk.start tk.stop : Int))
              json_lexOuterCond = .ok true := by
            rw [json_lexEnv_update_i]
            have h := json_lex_eval_outer_cond (env := json_lexEnv db tb do' to'
              (scanTokenWord bs (skipWs bs i) / 16) n cap (k + 1)
              (scanTokenWord bs (skipWs bs i))) (m := storedU64 m blk tb (to' + 8 * (2 + k))
            (encodeRecord tk.kind tk.start tk.stop : Int)) (i := scanTokenWord bs (skipWs bs i) / 16)
              (n := n) (json_lexEnv_i ..) (json_lexEnv_n ..)
              (by rw [hdiv]; exact json_lex_lt_2_64_of_lt_2_30 hstop8) hn64
            rw [h, hdiv]
            simp [hcont]
          have hsetStep := json_lex_setI_cont (db := db) (tb := tb) (do' := do') (to' := to')
            (j := skipWs bs i) (n := n) (cap := cap) (k := k + 1)
            (r := scanTokenWord bs (skipWs bs i)) (m := storedU64 m blk tb (to' + 8 * (2 + k))
            (encodeRecord tk.kind tk.start tk.stop : Int)) (K := K) hw64 hcondT
          -- the invariant after the stored record
          have hknewI : k + 1 ≤ tk.stop := by
            have hge := skipWs_ge bs i
            omega
          have hlexSome : refLexAux bs (fuel' + 1) i =
              tk :: refLexAux bs fuel' tk.stop :=
            jsonLexAux_refLexAux_some bs fuel' i tk hjlen htkSome
          have hlexPre : refLex bs =
              (refLex bs).take k ++ tk :: refLexAux bs fuel' tk.stop := by
            calc refLex bs = (refLex bs).take k ++ refLexAux bs (fuel' + 1) i := hlex
              _ = (refLex bs).take k ++ tk :: refLexAux bs fuel' tk.stop := by rw [hlexSome]
          have hlexNew : refLex bs =
              (refLex bs).take (k + 1) ++ refLexAux bs fuel' tk.stop :=
            jsonLexAux_take_succ hlexPre
          have hknewLen : k + 1 ≤ (refLex bs).length := by
            rw [hlexPre, List.length_append, List.length_cons]
            have htk : ((refLex bs).take k).length = k := by
              rw [List.length_take]; exact Nat.min_eq_left hk_len
            rw [htk]
            omega
          have hknewCap : k + 1 ≤ fullRefMaxTokens cap := by
            have hc3 : 3 ≤ cap := by omega
            unfold fullRefMaxTokens
            rw [if_pos (by omega)]
            omega
          have hbytes' : (Assertion.bytes db do' bs).holds
              (storedU64 m blk tb (to' + 8 * (2 + k))
                (encodeRecord tk.kind tk.start tk.stop : Int)) :=
            jsonLexAux_bytes_store hbytes hblk hlen hdis (by omega)
          have hrecm' : jsonTapeRecordsPre
              (storedU64 m blk tb (to' + 8 * (2 + k))
                (encodeRecord tk.kind tk.start tk.stop : Int)) tb to' cap :=
            jsonLexAux_rec_pre_store hrecm hblk
          have hgetk : (refLex bs).get? k = some tk := by
            simp only [List.get?]
            rw [hlexPre, List.getElem?_append_right (l₁ := (refLex bs).take k)
              (l₂ := tk :: refLexAux bs fuel' tk.stop) (i := k)
              (by rw [List.length_take]; exact Nat.min_le_left _ _)]
            rw [List.length_take, Nat.min_eq_left hk_len]
            simp
          have haddr : to' + 16 + 8 * k = to' + 8 * (2 + k) := by
            have h : 8 * (2 + k) = 16 + 8 * k := by rw [Nat.mul_add]
            rw [h, Nat.add_assoc]
          have hbnd' : to' + 16 + 8 * k + 8 ≤ blk.size := by
            have h : to' + 16 + 8 * k + 8 = to' + 8 * (2 + k) + 8 := by rw [haddr]
            rw [h]; exact hbnd
          have hal' : (to' + 16 + 8 * k) % 8 = 0 := by
            rw [haddr, Nat.add_mod, hal]
            have h8 : (8 * (2 + k)) % 8 = 0 := Nat.mul_mod_right 8 (2 + k)
            rw [h8, Nat.mod_eq_of_lt (by decide)]
          have htape' : tapeRecords
              (storedU64 m blk tb (to' + 8 * (2 + k))
                (encodeRecord tk.kind tk.start tk.stop : Int)) tb (to' + 16)
              ((refLex bs).take (k + 1)) := by
            rw [← haddr]
            exact jsonLexAux_tapeRecords_store (base := to' + 16) (k := k)
              (toks := refLex bs) (tk := tk) (blk := blk)
              (w := (encodeRecord tk.kind tk.start tk.stop : Int))
              htape hgetk hblk hbnd' hal' (Int.natCast_nonneg _) henc64 rfl
          have hframe' : jsonFrame m0
              (storedU64 m blk tb (to' + 8 * (2 + k))
                (encodeRecord tk.kind tk.start tk.stop : Int)) tb (to' + 16) (8 * (k + 1)) := by
            rw [← haddr]
            exact jsonLexAux_frame_store_ext (base := to' + 16) (k := k)
              (w := (encodeRecord tk.kind tk.start tk.stop : Int)) hframe hblk
          -- the tokenizer's prefix property at the new cursor
          have hprefix' : (tokenizeFrom bs tk.stop = none → Walk.tokenize bs = none) ∧
              (∀ t, tokenizeFrom bs tk.stop = some t →
                Walk.tokenize bs = some ((refLex bs).take (k + 1) ++ t)) := by
            rcases jsonLexAux_reconstruct (bs := bs) (fuel := fuel' + 1) (i := i)
              hfuel_i hi_le with hnone | hsome
            · have hnextNone : tokenizeFrom bs tk.stop = none := by
                have hmap : tokenizeFrom bs i = none := hnone
                rw [tokenizeFrom_step bs (by rw [← hlen]; exact hj) htkSome] at hmap
                cases h : tokenizeFrom bs tk.stop with
                | none => rfl
                | some t => rw [h] at hmap; simp at hmap
              refine ⟨fun _ => htok_none hnone, ?_⟩
              intro t ht
              exact absurd ht (by rw [hnextNone]; simp)
            · have hsome' : tokenizeFrom bs i = some (tk :: refLexAux bs fuel' tk.stop) := by
                rw [hlexSome] at hsome
                exact hsome
              have hnextSome := jsonLexAux_tokenizeFrom_cons_inv hjlen htkSome hsome'
              refine ⟨?_, ?_⟩
              · intro h
                exact absurd h (by rw [hnextSome]; simp)
              · intro t ht
                have ht_eq : t = refLexAux bs fuel' tk.stop := by
                  rw [hnextSome] at ht
                  exact (Option.some.inj ht).symm
                subst ht_eq
                have htokEq := htok_some (tk :: refLexAux bs fuel' tk.stop) hsome'
                rw [htokEq]
                apply congrArg (fun l => some l)
                rw [jsonLexAux_take_succ_eq hgetk]
                simp
          have hrunX : ∃ nn : Nat, SRunN ⟨json_lexEnv db tb do' to' i n cap k r, m,
              shippedProgram, .u64, json_lexOuterBody, json_lexLoopK K⟩ nn
              (.step ⟨(json_lexEnv db tb do' to' (skipWs bs i) n cap (k + 1)
                (scanTokenWord bs (skipWs bs i))).update "i"
                (.int ((scanTokenWord bs (skipWs bs i) / 16 : Nat) : Int)),
                storedU64 m blk tb (to' + 8 * (2 + k))
                  (encodeRecord tk.kind tk.start tk.stop : Int),
                shippedProgram, .u64, json_lexOuterBody, json_lexLoopK K⟩) :=
            ⟨_, by
              refine sRunN_append (n' := 11) hrun2 ?_
              refine SRunN.step SStep.seqStep ?_
              refine SRunN.step (SStep.iteFalse hcondZF) ?_
              refine SRunN.step (SStep.skipStep SResume.seq) ?_
              refine SRunN.step SStep.seqStep ?_
              refine SRunN.step (SStep.iteFalse hcondCapF) ?_
              refine SRunN.step (SStep.skipStep SResume.seq) ?_
              refine SRunN.step SStep.seqStep ?_
              refine SRunN.step hstoreStep ?_
              refine SRunN.step SStep.seqStep ?_
              refine SRunN.step hincStep ?_
              exact SRunN.step hsetStep (SRunN.zero _)⟩
          obtain ⟨nnX, hrunX⟩ := hrunX
          rw [← hdiv] at hlexNew hprefix'
          refine Or.inl ⟨scanTokenWord bs (skipWs bs i) / 16, k + 1,
            scanTokenWord bs (skipWs bs i),
            (json_lexEnv db tb do' to' (skipWs bs i) n cap (k + 1)
              (scanTokenWord bs (skipWs bs i))).update "i"
              (.int ((scanTokenWord bs (skipWs bs i) / 16 : Nat) : Int)),
            storedU64 m blk tb (to' + 8 * (2 + k))
              (encodeRecord tk.kind tk.start tk.stop : Int), ?_, ?_, nnX, hrunX⟩
          · exact json_lexEnv_update_i db tb do' to' (skipWs bs i) n cap (k + 1)
              (scanTokenWord bs (skipWs bs i)) (scanTokenWord bs (skipWs bs i) / 16)
          · refine ⟨?_, ?_, hknewLen, hknewCap, by omega, hlexNew, hbytes0, hbytes',
              hrecm', htape', hframe', hprefix'.1, hprefix'.2⟩
            · rw [hdiv]; exact hstopLe
            · rw [hdiv]; exact hknewI
        · -- the loop ends after the written token
          have hdiv : scanTokenWord bs (skipWs bs i) / 16 = tk.stop :=
            jsonLexAux_scanTokenWord_div16 htkSome
          have hcondF' : evalCond ((json_lexEnv db tb do' to' (skipWs bs i) n cap (k + 1)
              (scanTokenWord bs (skipWs bs i))).update "i"
              (.int ((scanTokenWord bs (skipWs bs i) / 16 : Nat) : Int)))
              (storedU64 m blk tb (to' + 8 * (2 + k))
                (encodeRecord tk.kind tk.start tk.stop : Int))
              json_lexOuterCond = .ok false := by
            rw [json_lexEnv_update_i]
            have h := json_lex_eval_outer_cond (env := json_lexEnv db tb do' to'
              (scanTokenWord bs (skipWs bs i) / 16) n cap (k + 1)
              (scanTokenWord bs (skipWs bs i))) (m := storedU64 m blk tb (to' + 8 * (2 + k))
            (encodeRecord tk.kind tk.start tk.stop : Int)) (i := scanTokenWord bs (skipWs bs i) / 16)
              (n := n) (json_lexEnv_i ..) (json_lexEnv_n ..)
              (by rw [hdiv]; exact json_lex_lt_2_64_of_lt_2_30 hstop8) hn64
            rw [h, hdiv]
            simp [hcont]
          have hsetStep := json_lex_setI_exit (db := db) (tb := tb) (do' := do') (to' := to')
            (j := skipWs bs i) (n := n) (cap := cap) (k := k + 1)
            (r := scanTokenWord bs (skipWs bs i)) (m := storedU64 m blk tb (to' + 8 * (2 + k))
            (encodeRecord tk.kind tk.start tk.stop : Int)) (K := K) hw64 hcondF' 
          have hstopEq : tk.stop = bs.length := by omega
          -- the invariant at exit and the postcondition
          have hlexSome : refLexAux bs (fuel' + 1) i =
              tk :: refLexAux bs fuel' tk.stop :=
            jsonLexAux_refLexAux_some bs fuel' i tk hjlen htkSome
          have hlexPre : refLex bs =
              (refLex bs).take k ++ tk :: refLexAux bs fuel' tk.stop := by
            calc refLex bs = (refLex bs).take k ++ refLexAux bs (fuel' + 1) i := hlex
              _ = (refLex bs).take k ++ tk :: refLexAux bs fuel' tk.stop := by rw [hlexSome]
          have hknewLen : k + 1 ≤ (refLex bs).length := by
            rw [hlexPre, List.length_append, List.length_cons]
            have htk : ((refLex bs).take k).length = k := by
              rw [List.length_take]; exact Nat.min_eq_left hk_len
            rw [htk]
            omega
          have hknewCap : k + 1 ≤ fullRefMaxTokens cap := by
            have hc3 : 3 ≤ cap := by omega
            unfold fullRefMaxTokens
            rw [if_pos (by omega)]
            omega
          have hgetk : (refLex bs).get? k = some tk := by
            simp only [List.get?]
            rw [hlexPre, List.getElem?_append_right (l₁ := (refLex bs).take k)
              (l₂ := tk :: refLexAux bs fuel' tk.stop) (i := k)
              (by rw [List.length_take]; exact Nat.min_le_left _ _)]
            rw [List.length_take, Nat.min_eq_left hk_len]
            simp
          have haddr : to' + 16 + 8 * k = to' + 8 * (2 + k) := by
            have h : 8 * (2 + k) = 16 + 8 * k := by rw [Nat.mul_add]
            rw [h, Nat.add_assoc]
          have hbnd' : to' + 16 + 8 * k + 8 ≤ blk.size := by
            have h : to' + 16 + 8 * k + 8 = to' + 8 * (2 + k) + 8 := by rw [haddr]
            rw [h]; exact hbnd
          have hal' : (to' + 16 + 8 * k) % 8 = 0 := by
            rw [haddr, Nat.add_mod, hal]
            have h8 : (8 * (2 + k)) % 8 = 0 := Nat.mul_mod_right 8 (2 + k)
            rw [h8, Nat.mod_eq_of_lt (by decide)]
          have htape' : tapeRecords
              (storedU64 m blk tb (to' + 8 * (2 + k))
                (encodeRecord tk.kind tk.start tk.stop : Int)) tb (to' + 16)
              ((refLex bs).take (k + 1)) := by
            rw [← haddr]
            exact jsonLexAux_tapeRecords_store (base := to' + 16) (k := k)
              (toks := refLex bs) (tk := tk) (blk := blk)
              (w := (encodeRecord tk.kind tk.start tk.stop : Int))
              htape hgetk hblk hbnd' hal' (Int.natCast_nonneg _) henc64 rfl
          have hframe' : jsonFrame m0
              (storedU64 m blk tb (to' + 8 * (2 + k))
                (encodeRecord tk.kind tk.start tk.stop : Int)) tb (to' + 16) (8 * (k + 1)) := by
            rw [← haddr]
            exact jsonLexAux_frame_store_ext (base := to' + 16) (k := k)
              (w := (encodeRecord tk.kind tk.start tk.stop : Int)) hframe hblk
          have hlex0 : refLexAux bs fuel' tk.stop = [] := by
            cases fuel' with
            | zero => simp [refLexAux]
            | succ f =>
                exact jsonLexAux_refLexAux_nil bs f tk.stop (by
                  have h := skipWs_ge bs tk.stop
                  omega)
          have hlexEq : refLex bs = (refLex bs).take (k + 1) := by
            have htake := jsonLexAux_take_succ hlexPre
            rw [hlex0] at htake
            simpa using htake
          have htok : Walk.tokenize bs ≠ none := by
            intro hnone
            have hts : tokenizeFrom bs tk.stop = some [] :=
              jsonLexAux_tokenizeFrom_all_space (by simpa [hstopEq] using skipWs_ge bs tk.stop)
            have htsi : tokenizeFrom bs i = some [tk] := by
              rw [tokenizeFrom_step bs (by rw [← hlen]; exact hj) htkSome, hts]
              rfl
            have := htok_some [tk] htsi
            rw [hnone] at this
            exact absurd this (by simp)
          have hpostL := jsonLexAux_post_ok hlen hbytes0 hknewLen hknewCap hlexEq htape' hframe' htok
          -- the value and its conversion
          have hx64 : (k + 1 : Nat) < 2 ^ 64 := by
            have h : k < 18446744073709551616 := json_lex_lt_2_64_of_lt_2_30 hkLen30
            omega
          have hxy : (k + 1) * 16 < 2 ^ 64 :=
            json_lex_k16_add_bound (k + 1) 0 (by omega) (by decide)
          have hbig16 : (((k + 1) * 16 : Nat) : Int) < 18446744073709551616 := by
            have h : (((k + 1) * 16 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) :=
              Int.ofNat_lt.mpr hxy
            simpa using h
          have hevalS : evalExpr (json_lexEnv db tb do' to'
              (scanTokenWord bs (skipWs bs i) / 16) n cap (k + 1)
              (scanTokenWord bs (skipWs bs i)))
              (storedU64 m blk tb (to' + 8 * (2 + k))
                (encodeRecord tk.kind tk.start tk.stop : Int))
              json_lexRetExpr = .ok (.int (((k + 1) * 16 : Nat) : Int)) := by
            have hk0 : 0 ≤ ((k + 1 : Nat) : Int) := by omega
            have hkI : ((k + 1 : Nat) : Int) < 18446744073709551616 := by
              have h : ((k + 1 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hx64
              simpa using h
            simpa [json_lexRetExpr] using
              (json_lex_eval_arith_mul_nat
                (env := json_lexEnv db tb do' to' (scanTokenWord bs (skipWs bs i) / 16) n cap
                  (k + 1) (scanTokenWord bs (skipWs bs i)))
                (m := storedU64 m blk tb (to' + 8 * (2 + k))
                  (encodeRecord tk.kind tk.start tk.stop : Int))
                (a := .var "k" .u64) (b := .num 16 .int) (x := k + 1) (y := 16)
                (by simp [evalExpr, json_lexEnv]) rfl (json_lex_cast_u64_u64_canon hk0 hkI)
                (by have h := json_lex_cast_int_u64 16 (by decide); simpa [SExpr.ty] using h)
                hx64 (by decide) hxy)
          have heval : evalExpr ((json_lexEnv db tb do' to' (skipWs bs i) n cap (k + 1)
              (scanTokenWord bs (skipWs bs i))).update "i"
              (.int ((scanTokenWord bs (skipWs bs i) / 16 : Nat) : Int)))
              (storedU64 m blk tb (to' + 8 * (2 + k))
                (encodeRecord tk.kind tk.start tk.stop : Int))
              json_lexRetExpr = .ok (.int (((k + 1) * 16 : Nat) : Int)) := by
            rw [json_lexEnv_update_i]
            exact hevalS
          have hcastv : castVal json_lexRetExpr.ty .u64
              (.int (((k + 1) * 16 : Nat) : Int)) = .ok (.int (((k + 1) * 16 : Nat) : Int)) := by
            simpa [SExpr.ty, json_lexRetExpr] using
              json_lex_cast_u64_u64_canon (by omega) hbig16
          have hrunE : ∃ nn : Nat, SRunN ⟨json_lexEnv db tb do' to' i n cap k r, m,
              shippedProgram, .u64, json_lexOuterBody, json_lexLoopK K⟩ nn
              (.step ⟨(json_lexEnv db tb do' to' (skipWs bs i) n cap (k + 1)
                (scanTokenWord bs (skipWs bs i))).update "i"
                (.int ((scanTokenWord bs (skipWs bs i) / 16 : Nat) : Int)),
                storedU64 m blk tb (to' + 8 * (2 + k))
                  (encodeRecord tk.kind tk.start tk.stop : Int),
                shippedProgram, .u64, .ret (some json_lexRetExpr), K⟩) :=
            ⟨_, by
              refine sRunN_append (n' := 11) hrun2 ?_
              refine SRunN.step SStep.seqStep ?_
              refine SRunN.step (SStep.iteFalse hcondZF) ?_
              refine SRunN.step (SStep.skipStep SResume.seq) ?_
              refine SRunN.step SStep.seqStep ?_
              refine SRunN.step (SStep.iteFalse hcondCapF) ?_
              refine SRunN.step (SStep.skipStep SResume.seq) ?_
              refine SRunN.step SStep.seqStep ?_
              refine SRunN.step hstoreStep ?_
              refine SRunN.step SStep.seqStep ?_
              refine SRunN.step hincStep ?_
              exact SRunN.step hsetStep (SRunN.zero _)⟩
          obtain ⟨nnE, hrunE⟩ := hrunE
          refine Or.inr ⟨nnE, .int (((k + 1) * 16 : Nat) : Int), json_lexRetExpr,
            (json_lexEnv db tb do' to' (skipWs bs i) n cap (k + 1)
              (scanTokenWord bs (skipWs bs i))).update "i"
              (.int ((scanTokenWord bs (skipWs bs i) / 16 : Nat) : Int)),
            storedU64 m blk tb (to' + 8 * (2 + k))
              (encodeRecord tk.kind tk.start tk.stop : Int),
            K, hrunE, (fun h => h), heval, hcastv, ?_⟩
          simpa using hpostL
      · -- the capacity refusal
        have hcapGe : cap ≤ k + 2 := Nat.le_of_not_lt hcapLt
        have hkCap64 : k + 2 < 2 ^ 64 := by
          have h : k < 18446744073709551616 := json_lex_lt_2_64_of_lt_2_30 hkLen30
          omega
        have hcondCapT : evalCond (json_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i))) m json_lexCapCond = .ok true := by
          have h := json_lex_eval_cap_cond (env := json_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i))) (m := m) (k := k) (cap := cap)
            (json_lexEnv_k ..) (json_lexEnv_cap ..) hkCap64 hcap64
          have hle : cap ≤ k + 2 := hcapGe
          simpa [hle] using h
        have heval : evalExpr (json_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i))) m json_lexCapRetExpr =
            .ok (.int ((k * 16 + 4 : Nat) : Int)) :=
          json_lex_eval_k16_add (env := json_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i))) (m := m) (k := k) (c := 4) (by decide)
            (by simp [evalExpr, json_lexEnv]) hk64 (by
              have h := json_lex_k16_add_bound k 4 (by omega) (by decide)
              simpa using h)
        have hcastv : castVal json_lexCapRetExpr.ty .u64
            (.int ((k * 16 + 4 : Nat) : Int)) = .ok (.int ((k * 16 + 4 : Nat) : Int)) := by
          have hbig : ((k * 16 + 4 : Nat) : Int) < 18446744073709551616 := by
            have h : ((k * 16 + 4 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) :=
              Int.ofNat_lt.mpr (by
                have h' := json_lex_k16_add_bound k 4 (by omega) (by decide)
                simpa using h')
            simpa using h
          simpa [SExpr.ty, json_lexCapRetExpr] using json_lex_cast_u64_u64_canon (by omega) hbig
        have hkmle : fullRefMaxTokens cap ≤ k := by
          unfold fullRefMaxTokens
          by_cases hc2 : 2 ≤ cap
          · rw [if_pos hc2]; omega
          · rw [if_neg hc2]; omega
        have hkmax : k = fullRefMaxTokens cap := Nat.le_antisymm hk_cap hkmle
        have hlexPre : refLex bs =
            (refLex bs).take k ++ tk :: refLexAux bs fuel' tk.stop := by
          calc refLex bs = (refLex bs).take k ++ refLexAux bs (fuel' + 1) i := hlex
            _ = (refLex bs).take k ++ tk :: refLexAux bs fuel' tk.stop := by
                rw [jsonLexAux_refLexAux_some bs fuel' i tk hjlen htkSome]
        have hlt : fullRefMaxTokens cap < (refLex bs).length := by
          rw [← hkmax]
          have hge : k + 1 ≤ (refLex bs).length := by
            rw [hlexPre]
            have htk : ((refLex bs).take k).length = k := by
              rw [List.length_take]; exact Nat.min_eq_left hk_len
            rw [List.length_append, List.length_cons, htk]
            omega
          omega
        have hpostL := jsonLexAux_post_cap hlen hbytes0 hkmax hlt htape hframe
        have hrunC : ∃ nn : Nat, SRunN ⟨json_lexEnv db tb do' to' i n cap k r, m,
            shippedProgram, .u64, json_lexOuterBody, json_lexLoopK K⟩ nn
            (.step ⟨json_lexEnv db tb do' to' (skipWs bs i) n cap k
              (scanTokenWord bs (skipWs bs i)), m, shippedProgram, .u64,
              .ret (some json_lexCapRetExpr), json_lexK1 K⟩) :=
          ⟨_, by
            refine sRunN_append (n' := 5) hrun2 ?_
            refine SRunN.step SStep.seqStep ?_
            refine SRunN.step (SStep.iteFalse hcondZF) ?_
            refine SRunN.step (SStep.skipStep SResume.seq) ?_
            refine SRunN.step SStep.seqStep ?_
            exact SRunN.step (SStep.iteTrue hcondCapT) (SRunN.zero _)⟩
        obtain ⟨nnC, hrunC⟩ := hrunC
        refine Or.inr ⟨nnC, .int ((k * 16 + 4 : Nat) : Int), json_lexCapRetExpr,
          json_lexEnv db tb do' to' (skipWs bs i) n cap k (scanTokenWord bs (skipWs bs i)), m,
          json_lexK1 K, hrunC, json_lex_retpass_K1 K, heval, hcastv, ?_⟩
        simpa using hpostL
  · -- the whitespace run reaches the end of the input
    have hcondF : evalCond (json_lexEnv db tb do' to' (skipWs bs i) n cap k r) m
        json_lexOuterCond = .ok false := by
      have hj64 : skipWs bs i < 2 ^ 64 := by
        have := jsonLexAux_skipWs_le_length (bs := bs) (i := i) (by omega)
        omega
      have h := json_lex_eval_outer_cond (env := json_lexEnv db tb do' to' (skipWs bs i) n cap k r)
        (m := m) (by simp [json_lexEnv]) (by simp [json_lexEnv]) hj64 hn64
      simpa [hj] using h
    have hlex0 : refLexAux bs (fuel' + 1) i = [] :=
      jsonLexAux_refLexAux_nil bs fuel' i (by rw [← hlen]; exact hj)
    have hlexEq : refLex bs = (refLex bs).take k := by
      calc refLex bs = (refLex bs).take k ++ refLexAux bs (fuel' + 1) i := hlex
        _ = (refLex bs).take k ++ [] := by rw [hlex0]
        _ = (refLex bs).take k := List.append_nil _
    have htok : Walk.tokenize bs ≠ none := by
      intro hnone
      have hts : tokenizeFrom bs i = some [] :=
        jsonLexAux_tokenizeFrom_all_space (by rw [← hlen]; exact Nat.le_of_not_lt hj)
      have := htok_some [] hts
      rw [hnone] at this
      exact absurd this (by simp)
    have hpostL := jsonLexAux_post_ok hlen hbytes0 hk_len hk_cap hlexEq htape hframe htok
    have heval : evalExpr (json_lexEnv db tb do' to' (skipWs bs i) n cap k r) m
        json_lexRetExpr = .ok (.int ((k * 16 : Nat) : Int)) :=
      json_lex_eval_arith_mul_nat (a := .var "k" .u64) (b := .num 16 .int) (x := k) (y := 16)
        (by simp [evalExpr, json_lexEnv]) (by simp [evalExpr])
        (json_lex_cast_u64_u64_canon (by omega) (by
          have h : (k : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hk64
          simpa using h))
        (by have h := json_lex_cast_int_u64 16 (by decide); simpa [SExpr.ty] using h)
        (by omega) (by decide) (by omega)
    have hcastv : castVal json_lexRetExpr.ty .u64 (.int ((k * 16 : Nat) : Int)) =
        .ok (.int ((k * 16 : Nat) : Int)) := by
      have hbig : ((k * 16 : Nat) : Int) < 18446744073709551616 := by
        have h : ((k * 16 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := by
          exact_mod_cast (by omega : k * 16 < 2 ^ 64)
        simpa using h
      simpa [SExpr.ty, json_lexRetExpr] using json_lex_cast_u64_u64_canon (by omega) hbig
    have hrunW : ∃ nn : Nat, SRunN ⟨json_lexEnv db tb do' to' i n cap k r, m,
        shippedProgram, .u64, json_lexOuterBody, json_lexLoopK K⟩ nn
        (.step ⟨json_lexEnv db tb do' to' (skipWs bs i) n cap k r, m,
          shippedProgram, .u64, .ret (some json_lexRetExpr), K⟩) :=
      ⟨_, by
        refine sRunN_append (n' := 2) h1 ?_
        refine SRunN.step (SStep.iteFalse hcondF) ?_
        exact SRunN.step (SStep.skipStep (SResume.loopFalse hcondF SResume.seq))
          (SRunN.zero _)⟩
    obtain ⟨nnW, hrunW⟩ := hrunW
    refine Or.inr ⟨nnW, .int ((k * 16 : Nat) : Int), json_lexRetExpr,
      json_lexEnv db tb do' to' (skipWs bs i) n cap k r, m, K, hrunW,
      (fun h => h), heval, hcastv, ?_⟩
    simpa using hpostL

/-- The outer loop, from any state satisfying the invariant, halts at a return
satisfying the lexer's postcondition. -/
theorem json_lex_body_iter (db tb : Block) (do' to' : Offset) (n cap : Nat) (m0 : Mem)
    (bs : Json.Bytes) (K : SCont)
    (hlen : n = bs.length) (h30 : n < 2 ^ 30) (hcap64 : cap < 2 ^ 64)
    (hal : to' % 8 = 0)
    (hdis : db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16) :
    ∀ (fuel i k r : Nat) (env : Env) (m : Mem),
      env = json_lexEnv db tb do' to' i n cap k r →
      jsonLexAux_inv db tb do' to' n cap m0 bs fuel i k m →
      ∃ (nn : Nat) (e : SExpr) (env' : Env) (m' : Mem) (kw : SCont) (v : Val),
        SRunN ⟨env, m, shippedProgram, .u64,
          json_lexOuterBody, json_lexLoopK K⟩ nn
          (.step ⟨env', m', shippedProgram, .u64, .ret (some e), kw⟩) ∧
        RetPass kw K ∧ evalExpr env' m' e = .ok v ∧ castVal e.ty .u64 v = .ok v ∧
        jsonLexPost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m0 v m' := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro i k r env m henv hinv
    subst henv
    obtain ⟨hi_le, hki, hk_len, hk_cap, hfuel, hlex, hbytes0, hbytes, hrecm, htape, hframe,
      htok_none, htok_some⟩ := hinv
    have hn64 : n < 2 ^ 64 := by omega
    have hi64 : i < 2 ^ 64 := by
      have := refLex_length_le bs
      omega
    have hk64 : k < 2 ^ 64 := by
      have := refLex_length_le bs
      omega
    have hkLen30 : k < 2 ^ 30 := by
      have := refLex_length_le bs
      omega
    have hfuelpos : 1 ≤ fuel := by
      have := refLex_length_le bs
      omega
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rcases json_lex_pass db tb do' to' n cap m0 bs K hlen h30 hcap64 hal hdis fuel' i k r m
        ⟨hi_le, hki, hk_len, hk_cap, hfuel, hlex, hbytes0, hbytes, hrecm, htape, hframe,
          htok_none, htok_some⟩ with
      ⟨i', k', r', env', m', heq, hinv', nn, hrun⟩ |
      ⟨nn, v, e, env', m', kw, hrun, hpass, he, hcast, hpost⟩
    · obtain ⟨nn2, e2, env2, m2, kw2, v2, hrun2, hpass2, he2, hcast2, hpost2⟩ :=
        ih fuel' (by omega) i' k' r' env' m' heq hinv'
      refine ⟨nn2 + nn, e2, env2, m2, kw2, v2, ?_, hpass2, he2, hcast2, hpost2⟩
      simpa [Nat.add_comm] using sRunN_append hrun hrun2
    · exact ⟨nn, e, env', m', kw, v, hrun, hpass, he, hcast, hpost⟩

/-- The outer loop statement: enter the body or exit at the input's end. -/
theorem json_lex_loop_run (db tb : Block) (do' to' : Offset) (n cap : Nat) (m0 : Mem)
    (bs : Json.Bytes) (K : SCont)
    (hlen : n = bs.length) (h30 : n < 2 ^ 30) (hcap64 : cap < 2 ^ 64)
    (hal : to' % 8 = 0)
    (hdis : db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16) :
    ∀ (fuel i k r : Nat) (env : Env) (m : Mem),
      env = json_lexEnv db tb do' to' i n cap k r →
      jsonLexAux_inv db tb do' to' n cap m0 bs fuel i k m →
      ∃ (nn : Nat) (e : SExpr) (env' : Env) (m' : Mem) (kw : SCont) (v : Val),
        SRunN ⟨env, m, shippedProgram, .u64,
          .loop json_lexOuterCond json_lexOuterBody, json_lexK K⟩ nn
          (.step ⟨env', m', shippedProgram, .u64, .ret (some e), kw⟩) ∧
        RetPass kw K ∧ evalExpr env' m' e = .ok v ∧ castVal e.ty .u64 v = .ok v ∧
        jsonLexPost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m0 v m' := by
  intro fuel i k r env m henv hinv
  subst henv
  obtain ⟨hi_le, hki, hk_len, hk_cap, hfuel, hlex, hbytes0, hbytes, hrecm, htape, hframe,
    htok_none, htok_some⟩ := hinv
  have hn64 : n < 2 ^ 64 := by omega
  have hi64 : i < 2 ^ 64 := by
    have := refLex_length_le bs
    omega
  have hkLen30 : k < 2 ^ 30 := by
    have := refLex_length_le bs
    omega
  have hk64 : k < 2 ^ 64 := by omega
  by_cases hin : i < n
  · have hcondT : evalCond (json_lexEnv db tb do' to' i n cap k r) m json_lexOuterCond =
        .ok true := by
      have h := json_lex_eval_outer_cond (env := json_lexEnv db tb do' to' i n cap k r) (m := m)
        (by simp [json_lexEnv]) (by simp [json_lexEnv]) hi64 hn64
      simpa [hin] using h
    have hentry : SStep ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
        .loop json_lexOuterCond json_lexOuterBody, json_lexK K⟩
        (.step ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
          json_lexOuterBody, json_lexLoopK K⟩) :=
      SStep.loopEnter (SResume.loopTrue hcondT)
    obtain ⟨nn, e, env', m', kw, v, hrun, hpass, he, hcast, hpost⟩ :=
      json_lex_body_iter db tb do' to' n cap m0 bs K hlen h30 hcap64 hal hdis fuel i k r
        (json_lexEnv db tb do' to' i n cap k r) m rfl
        ⟨hi_le, hki, hk_len, hk_cap, hfuel, hlex, hbytes0, hbytes, hrecm, htape, hframe,
          htok_none, htok_some⟩
    refine ⟨nn + 1, e, env', m', kw, v, ?_, hpass, he, hcast, hpost⟩
    simpa [Nat.add_comm] using sRunN_append (SRunN.step hentry (SRunN.zero _)) hrun
  · have hiEq : i = bs.length := by omega
    have hcondF : evalCond (json_lexEnv db tb do' to' i n cap k r) m json_lexOuterCond =
        .ok false := by
      have h := json_lex_eval_outer_cond (env := json_lexEnv db tb do' to' i n cap k r) (m := m)
        (by simp [json_lexEnv]) (by simp [json_lexEnv]) hi64 hn64
      simpa [hin] using h
    have hfuelpos : 1 ≤ fuel := by
      have := refLex_length_le bs
      omega
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlex0 : refLexAux bs (fuel' + 1) i = [] :=
      jsonLexAux_refLexAux_nil bs fuel' i (by
        rw [hiEq]
        exact Nat.not_lt.mpr (skipWs_ge bs bs.length))
    have hlexEq : refLex bs = (refLex bs).take k := by
      calc refLex bs = (refLex bs).take k ++ refLexAux bs (fuel' + 1) i := hlex
        _ = (refLex bs).take k ++ [] := by rw [hlex0]
        _ = (refLex bs).take k := List.append_nil _
    have htok : Walk.tokenize bs ≠ none := by
      intro hnone
      have hts : tokenizeFrom bs i = some [] :=
        jsonLexAux_tokenizeFrom_all_space (by rw [hiEq]; exact skipWs_ge bs bs.length)
      have := htok_some [] hts
      rw [hnone] at this
      exact absurd this (by simp)
    have hpostL := jsonLexAux_post_ok hlen hbytes0 hk_len hk_cap hlexEq htape hframe htok
    have hx64 : k * 16 < 2 ^ 64 :=
      json_lex_k16_add_bound k 0 (by omega) (by decide)
    have heval : evalExpr (json_lexEnv db tb do' to' i n cap k r) m json_lexRetExpr =
        .ok (.int ((k * 16 : Nat) : Int)) := by
      have hk0 : 0 ≤ (k : Int) := by omega
      have hkI : (k : Int) < 18446744073709551616 := by
        have h : (k : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hk64
        simpa using h
      simpa [json_lexRetExpr] using
        (json_lex_eval_arith_mul_nat (env := json_lexEnv db tb do' to' i n cap k r) (m := m)
          (a := .var "k" .u64) (b := .num 16 .int) (x := k) (y := 16)
          (by simp [evalExpr, json_lexEnv]) rfl (json_lex_cast_u64_u64_canon hk0 hkI)
          (by have h := json_lex_cast_int_u64 16 (by decide); simpa [SExpr.ty] using h)
          hk64 (by decide) hx64)
    have hbig : ((k * 16 : Nat) : Int) < 18446744073709551616 := by
      have h : ((k * 16 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hx64
      simpa using h
    have hcastv : castVal json_lexRetExpr.ty .u64 (.int ((k * 16 : Nat) : Int)) =
        .ok (.int ((k * 16 : Nat) : Int)) := by
      simpa [SExpr.ty, json_lexRetExpr] using json_lex_cast_u64_u64_canon (by omega) hbig
    have hstep : SStep ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
        .loop json_lexOuterCond json_lexOuterBody, json_lexK K⟩
        (.step ⟨json_lexEnv db tb do' to' i n cap k r, m, shippedProgram, .u64,
          .ret (some json_lexRetExpr), K⟩) :=
      SStep.loopEnter (SResume.loopFalse hcondF SResume.seq)
    exact ⟨1, json_lexRetExpr, json_lexEnv db tb do' to' i n cap k r, m, K,
      .int ((k * 16 : Nat) : Int), by
        simpa using SRunN.step hstep (SRunN.zero _), fun h => h, heval, hcastv, hpostL⟩

/-- The lexer's whole body: the three declarations and the outer loop. -/
theorem json_lex_universal_body_run (db tb : Block) (do' to' : Offset) (n cap : Nat) (m0 : Mem)
    (bs : Json.Bytes) (K : SCont)
    (hlen : n = bs.length) (h30 : n < 2 ^ 30) (hcap64 : cap < 2 ^ 64)
    (hal : to' % 8 = 0)
    (hdis : db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16)
    (m : Mem) (hinv : jsonLexAux_inv db tb do' to' n cap m0 bs (bs.length + 1) 0 0 m) :
    ∃ (nn : Nat) (e : SExpr) (env' : Env) (m' : Mem) (kw : SCont) (v : Val),
      SRunN ⟨bindParams lexParams [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)],
        m, shippedProgram, .u64, json_lexBody, K⟩ nn
        (.step ⟨env', m', shippedProgram, .u64, .ret (some e), kw⟩) ∧
      RetPass kw K ∧ evalExpr env' m' e = .ok v ∧ castVal e.ty .u64 v = .ok v ∧
      jsonLexPost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m0 v m' := by
  -- the body's declaration prefix
  have hcast0 : castVal .int .u64 (.int (0 : Int)) = .ok (.int (0 : Int)) := by
    have h := json_lex_cast_int_u64 0 (by decide)
    simpa using h
  have he0 : evalExpr (bindParams lexParams
      [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]) m (.num 0 .int) =
      .ok (.int (0 : Int)) := rfl
  have hd1 : SStep ⟨bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)], m, shippedProgram,
        .u64, .seq (.decl "i" .u64 (.num 0 .int))
          (.seq (.decl "k" .u64 (.num 0 .int))
            (.seq (.decl "r" .u64 (.num 0 .int))
              (.seq (.loop json_lexOuterCond json_lexOuterBody)
                (.ret (some json_lexRetExpr))))), K⟩
        (.step ⟨bindParams lexParams
          [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)], m, shippedProgram,
          .u64, .decl "i" .u64 (.num 0 .int),
          .seq (.seq (.decl "k" .u64 (.num 0 .int))
            (.seq (.decl "r" .u64 (.num 0 .int))
              (.seq (.loop json_lexOuterCond json_lexOuterBody)
                (.ret (some json_lexRetExpr))))) K⟩) := SStep.seqStep
  have hd2 : SStep ⟨bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)], m, shippedProgram,
        .u64, .decl "i" .u64 (.num 0 .int),
        .seq (.seq (.decl "k" .u64 (.num 0 .int))
          (.seq (.decl "r" .u64 (.num 0 .int))
            (.seq (.loop json_lexOuterCond json_lexOuterBody)
              (.ret (some json_lexRetExpr))))) K⟩
        (.step ⟨(bindParams lexParams
            [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i"
            (.int 0), m, shippedProgram, .u64,
          .seq (.decl "k" .u64 (.num 0 .int))
            (.seq (.decl "r" .u64 (.num 0 .int))
              (.seq (.loop json_lexOuterCond json_lexOuterBody)
                (.ret (some json_lexRetExpr)))), K⟩) :=
    SStep.declOk he0 hcast0 SResume.seq
  have hd3 : SStep ⟨(bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0),
        m, shippedProgram, .u64, .seq (.decl "k" .u64 (.num 0 .int))
          (.seq (.decl "r" .u64 (.num 0 .int))
            (.seq (.loop json_lexOuterCond json_lexOuterBody)
              (.ret (some json_lexRetExpr)))), K⟩
        (.step ⟨(bindParams lexParams
            [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0),
          m, shippedProgram, .u64, .decl "k" .u64 (.num 0 .int),
          .seq (.seq (.decl "r" .u64 (.num 0 .int))
            (.seq (.loop json_lexOuterCond json_lexOuterBody)
              (.ret (some json_lexRetExpr)))) K⟩) := SStep.seqStep
  have hd4 : SStep ⟨(bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0),
        m, shippedProgram, .u64, .decl "k" .u64 (.num 0 .int),
        .seq (.seq (.decl "r" .u64 (.num 0 .int))
          (.seq (.loop json_lexOuterCond json_lexOuterBody)
            (.ret (some json_lexRetExpr)))) K⟩
        (.step ⟨((bindParams lexParams
            [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i"
            (.int 0)).update "k" (.int 0), m, shippedProgram, .u64,
          .seq (.decl "r" .u64 (.num 0 .int))
            (.seq (.loop json_lexOuterCond json_lexOuterBody)
              (.ret (some json_lexRetExpr))), K⟩) :=
    SStep.declOk he0 hcast0 SResume.seq
  have hd5 : SStep ⟨((bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
        "k" (.int 0), m, shippedProgram, .u64,
        .seq (.decl "r" .u64 (.num 0 .int))
          (.seq (.loop json_lexOuterCond json_lexOuterBody)
            (.ret (some json_lexRetExpr))), K⟩
        (.step ⟨((bindParams lexParams
            [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
            "k" (.int 0), m, shippedProgram, .u64, .decl "r" .u64 (.num 0 .int),
          .seq (.seq (.loop json_lexOuterCond json_lexOuterBody)
            (.ret (some json_lexRetExpr))) K⟩) := SStep.seqStep
  have hd6 : SStep ⟨((bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
        "k" (.int 0), m, shippedProgram, .u64, .decl "r" .u64 (.num 0 .int),
        .seq (.seq (.loop json_lexOuterCond json_lexOuterBody)
          (.ret (some json_lexRetExpr))) K⟩
        (.step ⟨(((bindParams lexParams
            [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
            "k" (.int 0)).update "r" (.int 0), m, shippedProgram, .u64,
          .seq (.loop json_lexOuterCond json_lexOuterBody)
            (.ret (some json_lexRetExpr)), K⟩) :=
    SStep.declOk he0 hcast0 SResume.seq
  have hd7 : SStep ⟨(((bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
        "k" (.int 0)).update "r" (.int 0), m, shippedProgram, .u64,
        .seq (.loop json_lexOuterCond json_lexOuterBody)
          (.ret (some json_lexRetExpr)), K⟩
        (.step ⟨(((bindParams lexParams
            [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
            "k" (.int 0)).update "r" (.int 0), m, shippedProgram, .u64,
          .loop json_lexOuterCond json_lexOuterBody, json_lexK K⟩) := SStep.seqStep
  have henv0 : (((bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
        "k" (.int 0)).update "r" (.int 0) =
      json_lexEnv db tb do' to' 0 n cap 0 0 := by
    rw [json_lex_bindParams_lex]
    exact json_lexParamsEnv_to_env db tb do' to' n cap
  -- the declaration prefix as one run
  have hprefix : ∃ nn : Nat, SRunN ⟨bindParams lexParams
      [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)], m, shippedProgram, .u64,
      json_lexBody, K⟩ nn
      (.step ⟨json_lexEnv db tb do' to' 0 n cap 0 0, m, shippedProgram, .u64,
        .loop json_lexOuterCond json_lexOuterBody, json_lexK K⟩) := by
    have h7 : SRunN ⟨(((bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
        "k" (.int 0)).update "r" (.int 0), m, shippedProgram, .u64,
        .seq (.loop json_lexOuterCond json_lexOuterBody)
          (.ret (some json_lexRetExpr)), K⟩ 1
        (.step ⟨(((bindParams lexParams
            [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
            "k" (.int 0)).update "r" (.int 0), m, shippedProgram, .u64,
          .loop json_lexOuterCond json_lexOuterBody, json_lexK K⟩) :=
      SRunN.step hd7 (SRunN.zero _)
    have h6 : SRunN ⟨((bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
        "k" (.int 0), m, shippedProgram, .u64, .decl "r" .u64 (.num 0 .int),
        .seq (.seq (.loop json_lexOuterCond json_lexOuterBody)
          (.ret (some json_lexRetExpr))) K⟩ 1
        (.step ⟨(((bindParams lexParams
            [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
            "k" (.int 0)).update "r" (.int 0), m, shippedProgram, .u64,
          .seq (.loop json_lexOuterCond json_lexOuterBody)
            (.ret (some json_lexRetExpr)), K⟩) :=
      SRunN.step hd6 (SRunN.zero _)
    have h5 : SRunN ⟨((bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
        "k" (.int 0), m, shippedProgram, .u64,
        .seq (.decl "r" .u64 (.num 0 .int))
          (.seq (.loop json_lexOuterCond json_lexOuterBody)
            (.ret (some json_lexRetExpr))), K⟩ 1
        (.step ⟨((bindParams lexParams
            [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
            "k" (.int 0), m, shippedProgram, .u64, .decl "r" .u64 (.num 0 .int),
          .seq (.seq (.loop json_lexOuterCond json_lexOuterBody)
            (.ret (some json_lexRetExpr))) K⟩) :=
      SRunN.step hd5 (SRunN.zero _)
    have h4 : SRunN ⟨(bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0),
        m, shippedProgram, .u64, .decl "k" .u64 (.num 0 .int),
        .seq (.seq (.decl "r" .u64 (.num 0 .int))
          (.seq (.loop json_lexOuterCond json_lexOuterBody)
            (.ret (some json_lexRetExpr)))) K⟩ 1
        (.step ⟨((bindParams lexParams
            [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
            "k" (.int 0), m, shippedProgram, .u64,
          .seq (.decl "r" .u64 (.num 0 .int))
            (.seq (.loop json_lexOuterCond json_lexOuterBody)
              (.ret (some json_lexRetExpr))), K⟩) :=
      SRunN.step hd4 (SRunN.zero _)
    have h3 : SRunN ⟨(bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0),
        m, shippedProgram, .u64, .seq (.decl "k" .u64 (.num 0 .int))
          (.seq (.decl "r" .u64 (.num 0 .int))
            (.seq (.loop json_lexOuterCond json_lexOuterBody)
              (.ret (some json_lexRetExpr)))), K⟩ 1
        (.step ⟨(bindParams lexParams
            [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0),
          m, shippedProgram, .u64, .decl "k" .u64 (.num 0 .int),
          .seq (.seq (.decl "r" .u64 (.num 0 .int))
            (.seq (.loop json_lexOuterCond json_lexOuterBody)
              (.ret (some json_lexRetExpr)))) K⟩) :=
      SRunN.step hd3 (SRunN.zero _)
    have h2 : SRunN ⟨bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)], m, shippedProgram,
        .u64, .decl "i" .u64 (.num 0 .int),
        .seq (.seq (.decl "k" .u64 (.num 0 .int))
          (.seq (.decl "r" .u64 (.num 0 .int))
            (.seq (.loop json_lexOuterCond json_lexOuterBody)
              (.ret (some json_lexRetExpr))))) K⟩ 1
        (.step ⟨(bindParams lexParams
            [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0),
          m, shippedProgram, .u64,
          .seq (.decl "k" .u64 (.num 0 .int))
            (.seq (.decl "r" .u64 (.num 0 .int))
              (.seq (.loop json_lexOuterCond json_lexOuterBody)
                (.ret (some json_lexRetExpr)))), K⟩) :=
      SRunN.step hd2 (SRunN.zero _)
    have h1 : SRunN ⟨bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)], m, shippedProgram,
        .u64, json_lexBody, K⟩ 1
        (.step ⟨bindParams lexParams
          [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)], m, shippedProgram,
          .u64, .decl "i" .u64 (.num 0 .int),
          .seq (.seq (.decl "k" .u64 (.num 0 .int))
            (.seq (.decl "r" .u64 (.num 0 .int))
              (.seq (.loop json_lexOuterCond json_lexOuterBody)
                (.ret (some json_lexRetExpr))))) K⟩) :=
      SRunN.step hd1 (SRunN.zero _)
    have hall : SRunN ⟨bindParams lexParams
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)], m, shippedProgram,
        .u64, json_lexBody, K⟩ 7
        (.step ⟨(((bindParams lexParams
            [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i" (.int 0)).update
            "k" (.int 0)).update "r" (.int 0), m, shippedProgram, .u64,
          .loop json_lexOuterCond json_lexOuterBody, json_lexK K⟩) := by
      simpa [Nat.add_assoc] using
        sRunN_append h1 (sRunN_append h2 (sRunN_append h3 (sRunN_append h4
          (sRunN_append h5 (sRunN_append h6 h7)))))
    refine ⟨7, ?_⟩
    rw [henv0] at hall
    exact hall
  obtain ⟨npre, hpre⟩ := hprefix
  obtain ⟨nn, e, env', m', kw, v, hrun, hpass, he, hcast, hpost⟩ :=
    json_lex_loop_run db tb do' to' n cap m0 bs K hlen h30 hcap64 hal hdis
      (bs.length + 1) 0 0 0 (json_lexEnv db tb do' to' 0 n cap 0 0) m rfl hinv
  refine ⟨npre + nn, e, env', m', kw, v, ?_, hpass, he, hcast, hpost⟩
  exact sRunN_append hpre hrun

/-- The universal `json_lex` source run. -/
theorem json_lex_run_universal :
    ∀ (args : List Val) (m : Mem) (k : SCont), jsonLexPreTape args m →
      ∃ (f : SFunc) (v : Val) (m' : Mem) (db tb : Block) (do' to' : Offset)
        (n cap : Nat),
        args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
          shippedProgram.lookup "json_lex" = some f ∧
          jsonLexPost args m v m' ∧ jsonTapePre m' tb to' cap ∧
          BodyRun shippedProgram f args m k v m' := by
  intro args m k hpre
  obtain ⟨hpreLex, db2, tb2, do2', to2', n2, cap2, hargs2, hTape2⟩ := hpre
  obtain ⟨db, tb, do', to', n, cap, bs, hargs, hlen, h30, hcap64, hal, hbytes, hrec, hdis⟩ :=
    hpreLex
  -- the two precondition tuples name the same arguments
  have hlist : ([.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] : List Val) =
      [.ptr db2 do2', .int (n2 : Int), .ptr tb2 to2', .int (cap2 : Int)] :=
    hargs.symm.trans hargs2
  simp only [List.cons.injEq, and_true] at hlist
  obtain ⟨hp1, hi1, hp2, hi2⟩ := hlist
  injection hp1 with hdb hdo
  injection hp2 with htb hto
  have hn2 : n = n2 := Int.ofNat.inj (Val.int.inj hi1)
  have hcap2 : cap = cap2 := Int.ofNat.inj (Val.int.inj hi2)
  rw [← htb, ← hto, ← hcap2] at hTape2
  -- the initial invariant
  have hinv : jsonLexAux_inv db tb do' to' n cap m bs (bs.length + 1) 0 0 m := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, hbytes, hbytes, hrec, ?_,
      ?_, ?_, ?_⟩
    · simp [refLex]
    · intro kk tk hk
      rw [List.take_zero] at hk
      simp [List.get?] at hk
    · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · intro h
      simpa [Walk.tokenize] using h
    · intro t ht
      simpa [Walk.tokenize, List.take_zero, List.nil_append] using ht
  -- the function's signature
  obtain ⟨f, hfn⟩ : ∃ g, shippedProgram.lookup "json_lex" = some g := ⟨_, rfl⟩
  have hparams : f.params = lexParams := by
    have h : (shippedProgram.lookup "json_lex").map (fun g => g.params) = some lexParams := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : f.ret = .u64 := by
    have h : (shippedProgram.lookup "json_lex").map (fun g => g.ret) = some .u64 := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : f.body = json_lexBody := by
    rw [show f.body = bodyOf shippedProgram "json_lex" from by simp [bodyOf, hfn],
      json_lex_body_eq]
  -- the whole body run
  obtain ⟨nn, e, env', m', kw, v, hrun, hpass, he, hcast, hpost⟩ :=
    json_lex_universal_body_run db tb do' to' n cap m bs k hlen h30 hcap64 hal hdis m hinv
  have hrun' : SRunN ⟨bindParams f.params args, m, shippedProgram, f.ret, f.body, k⟩ nn
      (.step ⟨env', m', shippedProgram, f.ret, .ret (some e), kw⟩) := by
    rw [hparams, hbody, hret, hargs]
    exact hrun
  have hcast' : castVal e.ty f.ret v = .ok v := by
    rw [hret]
    exact hcast
  have hpost' : jsonLexPost args m v m' := by
    rw [hargs]
    exact hpost
  -- the prepared tape survives the run
  have htape' : jsonTapePre m' tb to' cap := by
    obtain ⟨halign, hin0, hwr0, hin1, hwr1, hin2⟩ := hTape2
    refine ⟨halign, ?_, ?_, ?_, ?_, ?_⟩
    · rw [json_lex_SRunN_inBounds hrun tb to' 8]; exact hin0
    · rw [SRunN_writable hrun tb to' 8]; exact hwr0
    · rw [json_lex_SRunN_inBounds hrun tb (to' + 8) 8]; exact hin1
    · rw [SRunN_writable hrun tb (to' + 8) 8]; exact hwr1
    · intro h3
      obtain ⟨hb2, hw2⟩ := hin2 h3
      refine ⟨?_, ?_⟩
      · rw [json_lex_SRunN_inBounds hrun tb (to' + 16) 8]; exact hb2
      · rw [SRunN_writable hrun tb (to' + 16) 8]; exact hw2
  exact ⟨f, v, m', db, tb, do', to', n, cap, hargs, hfn, hpost', htape',
    ⟨nn, e, env', kw, hrun', hpass, he, hcast'⟩⟩


end JsonLexUniversal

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
theorem sourceHelperRuns_shipped : SourceHelperRuns shippedProgram :=
  ⟨json_lex_run_universal, json_machine_run_universal, scan_token_run_universal,
    scan_string_run_universal, literal_run_universal, rfc_number_run_universal,
    scan_number_run_universal, grammar_step_run_universal⟩

end Sealean.C.Source
