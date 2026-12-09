/-
The universal source helper runs of the shipped translation unit.

`SourceHelperRuns` (S4, `Sealean/C/Source/Compose.lean`) states one universal
body run per reachable helper.  This module is the S4b surface for discharging
it.  The first conjunct of the interface asks, for every `jsonLexPre` call, for
a source run of `json_lex` that additionally returns a heap satisfying
`jsonTapePre` at the caller's tape.  `jsonLexPre` does not require the two
header words to be writable (`jsonTapeRecordsPre` constrains only word indices
`w ≥ 2`), and no source step ever changes byte write permission: a store
rewrites cell contents and leaves `Alloc.writable` alone.  The first conjunct is
therefore false for the shipped program, independently of the other seven, and
the refutation below is a kernel-checked witness on a heap whose words 0 and 1
are read-only while word 2 is writable, at capacity three.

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

/-- `SourceHelperRuns` is false for the shipped program. -/
theorem not_sourceHelperRuns_shipped : ¬ SourceHelperRuns shippedProgram := by
  intro hsr
  obtain ⟨f, v, m', db, tb, do', to', n, cap, hargs, hlookup, hpost, htape, hbody⟩ :=
    hsr.1 probeArgs probeMem SCont.stop probeMem_jsonLexPre
  simp only [probeArgs, List.cons.injEq, Val.ptr.injEq, Val.int.injEq] at hargs
  obtain ⟨⟨-, -⟩, -, ⟨htb, hto⟩, hcap, -⟩ := hargs
  have htb' : tb = 2 := htb.symm
  have hto' : to' = 0 := hto.symm
  have hcap' : cap = 3 := Int.ofNat.inj hcap.symm
  subst htb' hto' hcap'
  have hw : m'.writable 2 0 8 = true := htape.2.2.1
  obtain ⟨rn, e, env', kw, hrun, hpass, he, hcast⟩ := hbody
  have hw' : m'.writable 2 0 8 = probeMem.writable 2 0 8 :=
    SRunN_writable hrun 2 0 8
  rw [probeMem_not_writable] at hw'
  rw [hw'] at hw
  cases hw

end Sealean.C.Source
