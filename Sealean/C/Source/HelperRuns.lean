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
    (hrun : SRunN ⟨bindParams f.params args, m, p, f.ret, f.body, k⟩ n
      (.step ⟨env', m', p, f.ret, .ret (some e), k⟩))
    (he : evalExpr env' m' e = .ok (.int (x : Int)))
    (hcast : castVal e.ty f.ret (.int (x : Int)) = .ok (.int (x : Int))) :
    BodyRun p f args m k (.int (x : Int)) m' :=
  ⟨n, e, env', k, hrun, fun h => h, he, hcast⟩

/-- The `u64`-returning specialization of `BodyRun_of_ret`. -/
theorem BodyRun_of_ret_u64 {p : Program} {f : SFunc} {args : List Val} {m : Mem}
    {k : SCont} {n : Nat} {e : SExpr} {env' : Env} {m' : Mem} {x : Nat}
    (hret : f.ret = .u64) (hty : e.ty = .u64)
    (hrun : SRunN ⟨bindParams f.params args, m, p, f.ret, f.body, k⟩ n
      (.step ⟨env', m', p, f.ret, .ret (some e), k⟩))
    (he : evalExpr env' m' e = .ok (.int (x : Int))) (hx : x < 2 ^ 64) :
    BodyRun p f args m k (.int (x : Int)) m' :=
  BodyRun_of_ret hrun he (by rw [hret, hty]; exact cast_u64_u64_int x hx)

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

/-- The universal `json_machine` run. -/
theorem json_machine_run_universal :
    ∀ (args : List Val) (m : Mem) (k : SCont), jsonMachinePre args m →
      ∃ (f : SFunc) (v : Val) (m' : Mem),
        shippedProgram.lookup "json_machine" = some f ∧
          jsonMachinePost args m v m' ∧ BodyRun shippedProgram f args m k v m' := by
  sorry

/-- `SourceHelperRuns` holds of the shipped program. -/
theorem sourceHelperRuns_shipped : SourceHelperRuns shippedProgram := by
  sorry

end Sealean.C.Source
