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

/-- The universal `literal` run. -/
theorem literal_run_universal :
    ∀ (args : List Val) (m : Mem) (k : SCont), literalPre args m →
      ∃ (f : SFunc) (v : Val) (m' : Mem),
        shippedProgram.lookup "literal" = some f ∧
          literalPost args m v m' ∧ BodyRun shippedProgram f args m k v m' := by
  sorry

/-- The universal `scan_number` run. -/
theorem scan_number_run_universal :
    ∀ (args : List Val) (m : Mem) (k : SCont), numberPre args m →
      ∃ (f : SFunc) (v : Val) (m' : Mem),
        shippedProgram.lookup "scan_number" = some f ∧
          numberPost args m v m' ∧ BodyRun shippedProgram f args m k v m' := by
  sorry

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
