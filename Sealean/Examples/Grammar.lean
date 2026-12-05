/-
The structural grammar: a ten-state machine over a caller-supplied `u64`
stack, the packed transition table it consults, and the independent structural
relation it accepts.

The machine's alphabet is the six structural token kinds (tags 0--5); the five
value kinds (tags 6--10) are opaque atoms. A caller stack cell carries a state
code, so the table's `Nat`-facing form is bridged to the state type by
`stepTag_stateCode`. The pure run `drive` is the machine's accepted language;
`StructValid` and `depth` are the independent structure and its nesting bound.
-/

import Sealean.Contracts.Contract
import Sealean.Semantics.Extern
import Sealean.Proofs.While
import Sealean.Examples.Emit

set_option maxRecDepth 1000000

/-- The list index accessor the invariant statements read stack cells with.
This core exposes the `l[i]?` notation but no named `List.get?`, so the name is
defined here at the root `List` namespace, where dot notation finds it. -/
def List.get? {α : Type} (l : List α) (i : Nat) : Option α := l[i]?

namespace Sealean.Examples

open Sealean
open Sealean.Contracts
open Sealean.Proofs

/-! ## States, actions, and the transition table -/

/-- The ten states of the structural machine. -/
inductive GState where
  | docValue | docDone
  | arrFirst | arrNext | arrAfter
  | objFirst | objNext | objColon | objValue | objAfter
deriving Repr, DecidableEq, Inhabited

/-- The state code the caller's stack cells carry. -/
def stateCode : GState → Nat
  | .docValue => 0 | .docDone => 1
  | .arrFirst => 2 | .arrNext => 3 | .arrAfter => 4
  | .objFirst => 5 | .objNext => 6 | .objColon => 7
  | .objValue => 8 | .objAfter => 9

def stateOfCode? : Nat → Option GState
  | 0 => some .docValue | 1 => some .docDone
  | 2 => some .arrFirst | 3 => some .arrNext | 4 => some .arrAfter
  | 5 => some .objFirst | 6 => some .objNext | 7 => some .objColon
  | 8 => some .objValue | 9 => some .objAfter
  | _ => none

/-- A machine action: no action is `none` at the `stepState` level. -/
inductive Action where
  | replace (newTop : GState)
  | push (newTop : GState) (child : GState)
  | pop

/-- The table, one function per state. Grouped alternatives are the same rule. -/
def stepDocValue : Json.Kind → Option Action
  | .null | .boolTrue | .boolFalse | .number | .string => some (.replace .docDone)
  | .openBracket => some (.push .docDone .arrFirst)
  | .openBrace => some (.push .docDone .objFirst)
  | _ => none
def stepDocDone : Json.Kind → Option Action := fun _ => none
def stepArrFirst : Json.Kind → Option Action
  | .null | .boolTrue | .boolFalse | .number | .string => some (.replace .arrAfter)
  | .openBracket => some (.push .arrAfter .arrFirst)
  | .openBrace => some (.push .arrAfter .objFirst)
  | .closeBracket => some .pop
  | _ => none
def stepArrNext : Json.Kind → Option Action
  | .null | .boolTrue | .boolFalse | .number | .string => some (.replace .arrAfter)
  | .openBracket => some (.push .arrAfter .arrFirst)
  | .openBrace => some (.push .arrAfter .objFirst)
  | _ => none
def stepArrAfter : Json.Kind → Option Action
  | .comma => some (.replace .arrNext)
  | .closeBracket => some .pop
  | _ => none
def stepObjFirst : Json.Kind → Option Action
  | .string => some (.replace .objColon)
  | .closeBrace => some .pop
  | _ => none
def stepObjNext : Json.Kind → Option Action
  | .string => some (.replace .objColon)
  | _ => none
def stepObjColon : Json.Kind → Option Action
  | .colon => some (.replace .objValue)
  | _ => none
def stepObjValue : Json.Kind → Option Action
  | .null | .boolTrue | .boolFalse | .number | .string => some (.replace .objAfter)
  | .openBracket => some (.push .objAfter .arrFirst)
  | .openBrace => some (.push .objAfter .objFirst)
  | _ => none
def stepObjAfter : Json.Kind → Option Action
  | .comma => some (.replace .objNext)
  | .closeBrace => some .pop
  | _ => none

def stepState : GState → Json.Kind → Option Action
  | .docValue, k => stepDocValue k
  | .docDone, k => stepDocDone k
  | .arrFirst, k => stepArrFirst k
  | .arrNext, k => stepArrNext k
  | .arrAfter, k => stepArrAfter k
  | .objFirst, k => stepObjFirst k
  | .objNext, k => stepObjNext k
  | .objColon, k => stepObjColon k
  | .objValue, k => stepObjValue k
  | .objAfter, k => stepObjAfter k

/-- Apply an action below the current top, with the cap check on push. The
abstract stack is top-first: `s :: tl` is the top state and everything below it. -/
def applyAction (cap : Nat) (tl : List GState) : Action → Option (List GState)
  | .replace t => some (t :: tl)
  | .push t c => if tl.length + 1 < cap then some (c :: t :: tl) else none
  | .pop => some tl

def stepStk (cap : Nat) (stk : List GState) (k : Json.Kind) : Option (List GState) :=
  match stk with
  | [] => none
  | s :: tl => (stepState s k).bind (applyAction cap tl)

/-- The machine's pure run; `none` is a refusal, and the result is the stack. -/
def drive (cap : Nat) : List GState → List Json.Kind → Option (List GState)
  | stk, [] => some stk
  | stk, k :: ks => (stepStk cap stk k).bind (fun stk' => drive cap stk' ks)

/- The structural relation. `V ks rem` means `ks = valueTokens ++ rem`: the first
argument is the whole remaining document and `rem` is the suffix after the value.
A body relation's first argument is likewise the whole remaining list from that
container's first element, carrying the closing bracket and the outer remainder as
its suffix, so `more`'s recursive premise is a proper suffix of it and no list
concatenation appears anywhere. -/
mutual
inductive V : List Json.Kind → List Json.Kind → Prop where
  | atom {k rest} (hk : 6 ≤ kindTag k) : V (k :: rest) rest
  | emptyArr {rest} : V (.openBracket :: .closeBracket :: rest) rest
  | emptyObj {rest} : V (.openBrace :: .closeBrace :: rest) rest
  | arr {body rest} (h : ArrBody body rest) : V (.openBracket :: body) rest
  | obj {body rest} (h : ObjBody body rest) : V (.openBrace :: body) rest

inductive ArrBody : List Json.Kind → List Json.Kind → Prop where
  | last {v rest} (h : V v (.closeBracket :: rest)) : ArrBody v rest
  | more {v body rest} (h : V v (.comma :: body)) (hr : ArrBody body rest) :
      ArrBody v rest

inductive Member : List Json.Kind → List Json.Kind → Prop where
  | mk {v rest} (h : V v rest) : Member (.string :: .colon :: v) rest

inductive ObjBody : List Json.Kind → List Json.Kind → Prop where
  | last {m rest} (h : Member m (.closeBrace :: rest)) : ObjBody m rest
  | more {m body rest} (h : Member m (.comma :: body)) (hr : ObjBody body rest) :
      ObjBody m rest
end

def StructValid (ks : List Json.Kind) : Prop := V ks []

/-- Nesting scan: current depth and the maximum reached (saturating on closes). -/
def opens : Json.Kind → Bool
  | .openBracket | .openBrace => true
  | _ => false
def closes : Json.Kind → Bool
  | .closeBracket | .closeBrace => true
  | _ => false
def depthAux (cur mx : Nat) : List Json.Kind → Nat
  | [] => mx
  | k :: ks =>
      if opens k then depthAux (cur + 1) (max mx (cur + 1)) ks
      else if closes k then depthAux (cur - 1) mx ks
      else depthAux cur mx ks
def depth (ks : List Json.Kind) : Nat := depthAux 0 0 ks

/-- The packed action word the kernel returns. -/
def packTrans (a n c : Nat) : Nat := a + 4 * n + 64 * c
def packTriple : Action → Nat × Nat × Nat
  | .replace t => (1, stateCode t, 0)
  | .push t c => (2, stateCode t, stateCode c)
  | .pop => (3, 0, 0)

/-- The lead's `Nat`-facing table, generated from `stepState`. -/
def stepTag (st tag : Nat) : Option (Nat × Nat × Nat) :=
  (stateOfCode? st).bind fun s =>
    (kindOfTag? tag).bind fun k => (stepState s k).map packTriple

def grammarStepKernel : Kernel where
  name := "grammar_step"
  pre := fun args _ => match args with | [.int _, .int _] => true | _ => false
  exec := fun args m =>
    match args with
    | [.int st, .int tag] =>
        match stepTag st.toNat tag.toNat with
        | some (a, n, c) => .ok (.int (packTrans a n c : Int)) m
        | none => .ok (.int 0) m
    | _ => .fault .undefinedValue
  post := fun args m v m' =>
    ∃ st tag, args = [.int st, .int tag] ∧ m' = m ∧
      (match stepTag st.toNat tag.toNat with
       | some (a, n, c) => v = .int (packTrans a n c : Int)
       | none => v = .int 0)

/-- Tape vocabulary. -/
def tapeKinds (toks : List Json.Token) : List Json.Kind := toks.map (fun tk => tk.kind)
def structTokens (toks : List Json.Token) : List Json.Token :=
  toks.filter (fun tk => kindTag tk.kind < 6)

/-! ## State-code round trip -/

theorem stateOfCode?_stateCode (s : GState) : stateOfCode? (stateCode s) = some s := by
  cases s <;> rfl

theorem stateCode_lt (s : GState) : stateCode s < 16 := by
  cases s <;> decide

theorem stateCode_inj {s t : GState} (h : stateCode s = stateCode t) : s = t := by
  cases s <;> cases t <;> first
    | rfl
    | (simp only [stateCode] at h; exact absurd h (by decide))

/-! ## Table agreement -/

theorem stepTag_stateCode (s : GState) (k : Json.Kind) :
    stepTag (stateCode s) (kindTag k) = (stepState s k).map packTriple := by
  cases s <;> cases k <;> rfl

/-! ## Table range and packing bounds -/

theorem packTriple_range (a : Action) :
    (packTriple a).1 < 4 ∧ (packTriple a).2.1 < 16 ∧ (packTriple a).2.2 < 16 := by
  cases a with
  | replace t => simp only [packTriple]; exact ⟨by decide, stateCode_lt t, by decide⟩
  | push t c => simp only [packTriple]; exact ⟨by decide, stateCode_lt t, stateCode_lt c⟩
  | pop => simp only [packTriple]; exact ⟨by decide, by decide, by decide⟩

theorem stepTag_range (s : GState) (k : Json.Kind) {a n c : Nat}
    (h : stepTag (stateCode s) (kindTag k) = some (a, n, c)) :
    a < 4 ∧ n < 16 ∧ c < 16 := by
  rw [stepTag_stateCode] at h
  cases hs : stepState s k with
  | none => rw [hs] at h; exact absurd h (by simp)
  | some act =>
      rw [hs] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hr := packTriple_range act
      rw [h] at hr
      simpa using hr

theorem packTrans_lt (a n c : Nat) (ha : a < 4) (hn : n < 16) (hc : c < 16) :
    packTrans a n c < 2 ^ 64 := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [h64]
  unfold packTrans
  omega

/-! ## Packing round trip -/

theorem packTrans_unpack (a n c : Nat) (ha : a < 4) (hn : n < 16) :
    packTrans a n c % 4 = a ∧
    (packTrans a n c / 4) % 16 = n ∧
    packTrans a n c / 64 = c := by
  have hmul : 4 * (16 * c) = 64 * c := by
    rw [← Nat.mul_assoc]
  have hform : packTrans a n c = a + 4 * (n + 16 * c) := by
    unfold packTrans
    rw [Nat.mul_add, hmul, Nat.add_assoc]
  have h4 : 4 * (n + 16 * c) = 4 * n + 64 * c := by
    rw [Nat.mul_add, hmul]
  have hlt : a + 4 * n < 64 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hform, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [hform, Nat.add_mul_div_left _ _ (by decide : 0 < 4),
      Nat.div_eq_of_lt ha, Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hn]
  · rw [hform, h4, ← Nat.add_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 64),
      Nat.div_eq_of_lt hlt, Nat.zero_add]

/-! ## Kernel contract -/

theorem grammarStepKernel_satisfies : Kernel.Satisfies grammarStepKernel := by
  intro args m hpre
  match args with
  | [] => simp [grammarStepKernel] at hpre
  | [a] => cases a <;> simp [grammarStepKernel] at hpre
  | [a, b] =>
      cases a with
      | int st =>
          cases b with
          | int tag =>
              cases h : stepTag st.toNat tag.toNat with
              | none =>
                  exact ⟨.int 0, m, by simp [grammarStepKernel, h],
                    ⟨st, tag, rfl, rfl, by simp [h]⟩⟩
              | some p =>
                  obtain ⟨act, n, c⟩ := p
                  exact ⟨.int (packTrans act n c), m, by simp [grammarStepKernel, h],
                    ⟨st, tag, rfl, rfl, by simp [h]⟩⟩
          | undef => simp [grammarStepKernel] at hpre
          | ptr b o => simp [grammarStepKernel] at hpre
      | undef => simp [grammarStepKernel] at hpre
      | ptr b o => simp [grammarStepKernel] at hpre
  | _ :: _ :: _ :: _ => simp [grammarStepKernel] at hpre

def grammarStepVerified : VerifiedKernel := ⟨grammarStepKernel, grammarStepKernel_satisfies⟩

/-! ## Drive algebra over prefixes -/

/-- `Option.bind` is associative. -/
private theorem option_bind_assoc {α β γ : Type} (o : Option α) (f : α → Option β)
    (g : β → Option γ) :
    (o.bind f).bind g = o.bind (fun a => (f a).bind g) := by
  cases o <;> rfl

theorem drive_append (cap : Nat) (stk : List GState) (p q : List Json.Kind) :
    drive cap stk (p ++ q) = (drive cap stk p).bind (fun stk' => drive cap stk' q) := by
  induction p generalizing stk with
  | nil => simp [drive]
  | cons k ps ih => simp only [List.cons_append, drive, ih, option_bind_assoc]

theorem drive_prefix (cap : Nat) (stk : List GState) (p q : List Json.Kind)
    (stk'' : List GState) (h : drive cap stk (p ++ q) = some stk'') :
    ∃ stk', drive cap stk p = some stk' := by
  rw [drive_append] at h
  cases hp : drive cap stk p with
  | none => rw [hp] at h; simp at h
  | some stk' => exact ⟨stk', rfl⟩

/-! ## Stack invariant's depth bound -/

/-- The largest stack length reached while running `ks` from `stk`. -/
def runMax (cap : Nat) : List GState → List Json.Kind → Nat
  | stk, [] => stk.length
  | stk, k :: ks =>
      max stk.length
        (match stepStk cap stk k with
         | some stk' => runMax cap stk' ks
         | none => stk.length)

/-! ### The nesting scan's laws -/

theorem depthAux_open (cur mx : Nat) (k : Json.Kind) (ks : List Json.Kind)
    (h : opens k = true) :
    depthAux cur mx (k :: ks) = depthAux (cur + 1) (max mx (cur + 1)) ks := by
  rw [depthAux]; simp [h]

theorem depthAux_close (cur mx : Nat) (k : Json.Kind) (ks : List Json.Kind)
    (h : opens k = false) (hc : closes k = true) :
    depthAux cur mx (k :: ks) = depthAux (cur - 1) mx ks := by
  rw [depthAux]; simp [h, hc]

theorem depthAux_other (cur mx : Nat) (k : Json.Kind) (ks : List Json.Kind)
    (h : opens k = false) (hc : closes k = false) :
    depthAux cur mx (k :: ks) = depthAux cur mx ks := by
  rw [depthAux]; simp [h, hc]

/-- The running maximum never drops below its starting value. -/
theorem le_depthAux_mx (cur mx : Nat) (ks : List Json.Kind) : mx ≤ depthAux cur mx ks := by
  induction ks generalizing cur mx with
  | nil => exact Nat.le_refl mx
  | cons k ks ih =>
      cases ho : opens k with
      | true =>
          rw [depthAux_open cur mx k ks ho]
          exact Nat.le_trans (Nat.le_max_left mx (cur + 1)) (ih (cur + 1) (max mx (cur + 1)))
      | false =>
          cases hc : closes k with
          | true =>
              rw [depthAux_close cur mx k ks ho hc]
              exact ih _ _
          | false =>
              rw [depthAux_other cur mx k ks ho hc]
              exact ih _ _

/-- The running level never exceeds the running maximum. -/
theorem le_depthAux_cur (cur : Nat) (ks : List Json.Kind) : cur ≤ depthAux cur cur ks :=
  le_depthAux_mx cur cur ks

/-- The scan is monotone in both its starting level and its starting maximum. -/
theorem depthAux_mono {cur cur' mx mx' : Nat} (hc : cur ≤ cur') (hm : mx ≤ mx')
    (ks : List Json.Kind) : depthAux cur mx ks ≤ depthAux cur' mx' ks := by
  induction ks generalizing cur cur' mx mx' with
  | nil => exact hm
  | cons k ks ih =>
      cases ho : opens k with
      | true =>
          rw [depthAux_open cur mx k ks ho, depthAux_open cur' mx' k ks ho]
          exact ih (by omega) (by omega)
      | false =>
          cases hclose : closes k with
          | true =>
              rw [depthAux_close cur mx k ks ho hclose,
                depthAux_close cur' mx' k ks ho hclose]
              exact ih (by omega) hm
          | false =>
              rw [depthAux_other cur mx k ks ho hclose,
                depthAux_other cur' mx' k ks ho hclose]
              exact ih hc hm

/-- A starting maximum only raises the floor of the scan. -/
theorem depthAux_le_max (cur mx : Nat) (ks : List Json.Kind) :
    depthAux cur mx ks ≤ max mx (depthAux cur cur ks) := by
  induction ks generalizing cur mx with
  | nil => exact Nat.le_max_left _ _
  | cons k ks ih =>
      cases ho : opens k with
      | true =>
          have e2 : depthAux cur cur (k :: ks) = depthAux (cur + 1) (cur + 1) ks := by
            rw [depthAux_open cur cur k ks ho, Nat.max_eq_right (by omega)]
          rw [depthAux_open cur mx k ks ho, e2]
          refine Nat.le_trans (ih (cur + 1) (max mx (cur + 1))) ?_
          rw [Nat.max_assoc, Nat.max_eq_right (le_depthAux_cur (cur + 1) ks)]
          exact Nat.le_refl _
      | false =>
          cases hclose : closes k with
          | true =>
              have e2 : depthAux cur cur (k :: ks) = depthAux (cur - 1) cur ks :=
                depthAux_close cur cur k ks ho hclose
              rw [depthAux_close cur mx k ks ho hclose, e2]
              refine Nat.le_trans (ih (cur - 1) mx) ?_
              exact Nat.max_le.mpr
                ⟨Nat.le_max_left _ _, Nat.le_trans (depthAux_mono (by omega) (by omega) ks)
                  (Nat.le_max_right _ _)⟩
          | false =>
              rw [depthAux_other cur mx k ks ho hclose,
                depthAux_other cur cur k ks ho hclose]
              exact ih cur mx

/-! ### The step's table laws -/

theorem opens_closes (k : Json.Kind) (h : opens k = true) : closes k = false := by
  cases k <;> simp [opens, closes] at h ⊢

theorem closes_opens (k : Json.Kind) (h : closes k = true) : opens k = false := by
  cases k <;> simp [opens, closes] at h ⊢

theorem stepState_replace_neither {s : GState} {k : Json.Kind} {t : GState}
    (h : stepState s k = some (.replace t)) : opens k = false ∧ closes k = false := by
  cases s <;> cases k <;>
    simp [stepState, stepDocValue, stepDocDone, stepArrFirst, stepArrNext, stepArrAfter,
      stepObjFirst, stepObjNext, stepObjColon, stepObjValue, stepObjAfter, opens,
      closes, reduceCtorEq] at h ⊢

theorem stepState_push_opens {s : GState} {k : Json.Kind} {t c : GState}
    (h : stepState s k = some (.push t c)) : opens k = true := by
  cases s <;> cases k <;>
    simp [stepState, stepDocValue, stepDocDone, stepArrFirst, stepArrNext, stepArrAfter,
      stepObjFirst, stepObjNext, stepObjColon, stepObjValue, stepObjAfter, opens,
      closes, reduceCtorEq] at h ⊢

theorem stepState_pop_closes {s : GState} {k : Json.Kind}
    (h : stepState s k = some .pop) : closes k = true := by
  cases s <;> cases k <;>
    simp [stepState, stepDocValue, stepDocDone, stepArrFirst, stepArrNext, stepArrAfter,
      stepObjFirst, stepObjNext, stepObjColon, stepObjValue, stepObjAfter, opens,
      closes, reduceCtorEq] at h ⊢

/-! ### Length accounting and the cap -/

theorem stepStk_length (cap : Nat) (stk : List GState) (k : Json.Kind)
    {stk' : List GState} (h : stepStk cap stk k = some stk') :
    stk'.length + (if closes k then 1 else 0) =
      stk.length + (if opens k then 1 else 0) := by
  match stk with
  | [] => simp [stepStk] at h
  | s :: tl =>
      cases hst : stepState s k with
      | none => simp [stepStk, hst] at h
      | some act =>
          rw [stepStk, hst] at h
          simp only [Option.bind_some] at h
          cases act with
          | replace t =>
              simp only [applyAction, Option.some.injEq] at h
              subst h
              have hne := stepState_replace_neither hst
              simp [hne.1, hne.2] <;> omega
          | push t c =>
              simp only [applyAction] at h
              split at h
              · rename_i hcond
                injection h with h
                subst h
                have ho := stepState_push_opens hst
                have hc := opens_closes k ho
                simp [ho, hc] <;> omega
              · simp at h
          | pop =>
              simp only [applyAction, Option.some.injEq] at h
              subst h
              have hc := stepState_pop_closes hst
              have ho := closes_opens k hc
              simp [ho, hc] <;> omega

theorem stepStk_len_open (cap : Nat) (stk : List GState) (k : Json.Kind)
    {stk' : List GState} (ho : opens k = true) (h : stepStk cap stk k = some stk') :
    stk'.length = stk.length + 1 := by
  have hh := stepStk_length cap stk k h
  simp [ho, opens_closes k ho] at hh
  omega

theorem stepStk_len_close (cap : Nat) (stk : List GState) (k : Json.Kind)
    {stk' : List GState} (hc : closes k = true) (h : stepStk cap stk k = some stk') :
    stk'.length + 1 = stk.length := by
  have hh := stepStk_length cap stk k h
  simp [hc, closes_opens k hc] at hh
  omega

theorem stepStk_len_other (cap : Nat) (stk : List GState) (k : Json.Kind)
    {stk' : List GState} (ho : opens k = false) (hc : closes k = false)
    (h : stepStk cap stk k = some stk') : stk'.length = stk.length := by
  have hh := stepStk_length cap stk k h
  simp [ho, hc] at hh
  omega

theorem stepStk_length_le_cap (cap : Nat) (stk : List GState) (k : Json.Kind)
    {stk' : List GState} (hstk : stk.length ≤ cap)
    (h : stepStk cap stk k = some stk') : stk'.length ≤ cap := by
  match stk with
  | [] => simp [stepStk] at h
  | s :: tl =>
      cases hst : stepState s k with
      | none => simp [stepStk, hst] at h
      | some act =>
          rw [stepStk, hst] at h
          simp only [Option.bind_some] at h
          have hstk' : tl.length + 1 ≤ cap := by simpa using hstk
          cases act with
          | replace t =>
              simp only [applyAction, Option.some.injEq] at h
              subst h
              show tl.length + 1 ≤ cap
              exact hstk'
          | push _ c =>
              simp only [applyAction] at h
              split at h
              · rename_i hcond
                injection h with h
                subst h
                show tl.length + 1 + 1 ≤ cap
                omega
              · simp at h
          | pop =>
              simp only [applyAction, Option.some.injEq] at h
              subst h
              show tl.length ≤ cap
              omega

theorem runMax_succ (cap : Nat) (stk : List GState) (k : Json.Kind) (ks : List Json.Kind)
    {stk1 : List GState} (h : stepStk cap stk k = some stk1) :
    runMax cap stk (k :: ks) = max stk.length (runMax cap stk1 ks) := by
  simp [runMax, h]

theorem runMax_le_cap (cap : Nat) (stk : List GState) (ks : List Json.Kind)
    (h : stk.length ≤ cap) : runMax cap stk ks ≤ cap := by
  induction ks generalizing stk with
  | nil => simpa [runMax] using h
  | cons k ks ih =>
      cases hs : stepStk cap stk k with
      | none =>
          have h0 : runMax cap stk (k :: ks) = stk.length := by simp [runMax, hs]
          rw [h0]; exact h
      | some stk1 =>
          rw [runMax_succ cap stk k ks hs]
          exact Nat.max_le.mpr ⟨h, ih stk1 (stepStk_length_le_cap cap stk k h hs)⟩

theorem le_runMax_of_drive (cap : Nat) (stk : List GState) (ks : List Json.Kind)
    {stk' : List GState} (h : drive cap stk ks = some stk') :
    stk'.length ≤ runMax cap stk ks := by
  induction ks generalizing stk with
  | nil =>
      simp only [runMax]
      have hh : stk = stk' := by simpa [drive] using h
      rw [← hh]
      exact Nat.le_refl stk.length
  | cons k ks ih =>
      cases hs : stepStk cap stk k with
      | none => simp [drive, hs] at h
      | some stk1 =>
          have h1 : drive cap stk1 ks = some stk' := by simpa [drive, hs] using h
          rw [runMax_succ cap stk k ks hs]
          exact Nat.le_trans (ih stk1 h1) (Nat.le_max_right _ _)

/-- The stack's bottom frame is a document state: a reachable stack never has a
container state under everything else. -/
def BotOK : List GState → Prop
  | [] => False
  | [s] => s = .docValue ∨ s = .docDone
  | _ :: t :: tl => BotOK (t :: tl)

theorem BotOK_nil : ¬ BotOK ([] : List GState) := fun h => h

theorem BotOK_step {cap : Nat} {stk : List GState} {k : Json.Kind} {stk1 : List GState}
    (hb : BotOK stk) (h : stepStk cap stk k = some stk1) : BotOK stk1 := by
  match stk with
  | [] => exact absurd hb BotOK_nil
  | [s] =>
      cases s with
      | docValue =>
          cases k <;>
            simp only [stepState, stepDocValue, stepStk, applyAction, BotOK,
              Option.bind_some] at h ⊢ <;>
            (try split at h) <;>
            (first | (cases h; simp [BotOK]) | simp_all)
      | docDone => simp [stepStk, stepState, stepDocDone] at h
      | arrFirst => exact absurd hb (by simp [BotOK])
      | arrNext => exact absurd hb (by simp [BotOK])
      | arrAfter => exact absurd hb (by simp [BotOK])
      | objFirst => exact absurd hb (by simp [BotOK])
      | objNext => exact absurd hb (by simp [BotOK])
      | objColon => exact absurd hb (by simp [BotOK])
      | objValue => exact absurd hb (by simp [BotOK])
      | objAfter => exact absurd hb (by simp [BotOK])
  | s :: t :: tl =>
      have hb' : BotOK (t :: tl) := hb
      cases hst : stepState s k with
      | none => simp [stepStk, hst] at h
      | some act =>
          rw [stepStk, hst] at h
          simp only [Option.bind_some] at h
          cases act with
          | replace nt =>
              simp only [applyAction, Option.some.injEq] at h
              subst h
              exact hb'
          | push nt c =>
              simp only [applyAction] at h
              split at h
              · injection h with h
                subst h
                exact hb'
              · simp at h
          | pop =>
              simp only [applyAction, Option.some.injEq] at h
              subst h
              exact hb'

/-- A close token never steps a one-frame stack. -/
theorem BotOK_len_one_close {cap : Nat} {stk : List GState} {k : Json.Kind}
    {stk1 : List GState} (hb : BotOK stk) (hlen : stk.length = 1)
    (hc : closes k = true) (h : stepStk cap stk k = some stk1) : False := by
  match stk with
  | [] => simp at hlen
  | [s] =>
      have hs : s = .docValue ∨ s = .docDone := hb
      rcases hs with rfl | rfl
      · cases k <;> simp [closes, stepStk, stepState, stepDocValue] at hc h
      · cases k <;> simp [closes, stepStk, stepState, stepDocDone] at hc h
  | s :: t :: tl => simp at hlen

theorem runMax_bound (cap : Nat) (L cur : Nat) (stk : List GState) (ks : List Json.Kind)
    (hlen : stk.length ≤ L + cur) :
    runMax cap stk ks ≤ L + depthAux cur cur ks := by
  induction ks generalizing stk cur with
  | nil => simpa [runMax, depthAux] using hlen
  | cons k ks ih =>
      cases hs : stepStk cap stk k with
      | none =>
          have h0 : runMax cap stk (k :: ks) = stk.length := by simp [runMax, hs]
          rw [h0]
          have h1 : cur ≤ depthAux cur cur (k :: ks) := le_depthAux_cur cur _
          omega
      | some stk1 =>
          rw [runMax_succ cap stk k ks hs]
          cases ho : opens k with
          | true =>
              have hcl := opens_closes k ho
              have hscan : depthAux cur cur (k :: ks) =
                  depthAux (cur + 1) (cur + 1) ks := by
                rw [depthAux_open cur cur k ks ho,
                  show max cur (cur + 1) = cur + 1 by omega]
              rw [hscan]
              have hlenk := stepStk_len_open cap stk k ho hs
              have h2 : runMax cap stk1 ks ≤ L + depthAux (cur + 1) (cur + 1) ks :=
                ih (stk := stk1) (cur := cur + 1) (by omega)
              have h3 : cur ≤ depthAux (cur + 1) (cur + 1) ks :=
                Nat.le_trans (by omega) (le_depthAux_cur (cur + 1) ks)
              exact Nat.max_le.mpr ⟨by omega, h2⟩
          | false =>
              cases hc : closes k with
              | false =>
                  have hscan : depthAux cur cur (k :: ks) = depthAux cur cur ks :=
                    depthAux_other cur cur k ks ho hc
                  rw [hscan]
                  have hlenk := stepStk_len_other cap stk k ho hc hs
                  have h2 : runMax cap stk1 ks ≤ L + depthAux cur cur ks :=
                    ih (stk := stk1) (cur := cur) (by omega)
                  have h3 : cur ≤ depthAux cur cur ks := le_depthAux_cur cur ks
                  exact Nat.max_le.mpr ⟨by omega, h2⟩
              | true =>
                  have hscan : depthAux cur cur (k :: ks) = depthAux (cur - 1) cur ks :=
                    depthAux_close cur cur k ks ho hc
                  rw [hscan]
                  have hlenk := stepStk_len_close cap stk k hc hs
                  have h2 : runMax cap stk1 ks ≤ L + depthAux (cur - 1) (cur - 1) ks :=
                    ih (stk := stk1) (cur := cur - 1) (by omega)
                  have hmono : depthAux (cur - 1) (cur - 1) ks ≤ depthAux (cur - 1) cur ks :=
                    depthAux_mono (by omega) (by omega) ks
                  have h3 : cur ≤ depthAux (cur - 1) cur ks := le_depthAux_mx (cur - 1) cur ks
                  refine Nat.max_le.mpr ⟨by omega, ?_⟩
                  omega

/-- The run's stack length tracks the nesting scan: the largest reached length is
the initial one plus the scan's maximum. -/
theorem runMax_track (cap : Nat) (stk : List GState) (ks : List Json.Kind)
    {stk' : List GState}
    (h : drive cap stk ks = some stk')
    (hb : BotOK stk)
    (hlen : 1 ≤ stk.length) :
    1 + depthAux (stk.length - 1) (stk.length - 1) ks ≤ runMax cap stk ks := by
  induction ks generalizing stk with
  | nil =>
      simp only [runMax, depthAux]
      omega
  | cons k ks ih =>
      cases hs : stepStk cap stk k with
      | none => simp [drive, hs] at h
      | some stk1 =>
          have h1 : drive cap stk1 ks = some stk' := by simpa [drive, hs] using h
          have hb1 : BotOK stk1 := BotOK_step hb hs
          have hlen1 : 1 ≤ stk1.length := by
            cases stk1 with
            | nil => exact absurd hb1 BotOK_nil
            | cons s tl => simp
          have hih := ih stk1 h1 hb1 hlen1
          rw [runMax_succ cap stk k ks hs]
          cases ho : opens k with
          | true =>
              have hcl := opens_closes k ho
              have hscan : depthAux (stk.length - 1) (stk.length - 1) (k :: ks) =
                  depthAux stk.length stk.length ks := by
                rw [depthAux_open _ _ k ks ho,
                  show stk.length - 1 + 1 = stk.length by omega,
                  Nat.max_eq_right (by omega : stk.length - 1 ≤ stk.length)]
              rw [hscan]
              have hlenk := stepStk_len_open cap stk k ho hs
              have hx : stk1.length - 1 = stk.length := by omega
              rw [hx] at hih
              exact Nat.le_trans hih (Nat.le_max_right _ _)
          | false =>
              cases hc : closes k with
              | false =>
                  have hscan : depthAux (stk.length - 1) (stk.length - 1) (k :: ks) =
                      depthAux (stk.length - 1) (stk.length - 1) ks :=
                    depthAux_other _ _ k ks ho hc
                  rw [hscan]
                  have hlenk := stepStk_len_other cap stk k ho hc hs
                  have hx : stk1.length - 1 = stk.length - 1 := by omega
                  rw [hx] at hih
                  exact Nat.le_trans hih (Nat.le_max_right _ _)
              | true =>
                  have hbig : 2 ≤ stk.length := by
                    rcases Nat.lt_or_ge stk.length 2 with hlt | hge
                    · exfalso
                      exact BotOK_len_one_close hb (by omega) hc hs
                    · exact hge
                  have hscan : depthAux (stk.length - 1) (stk.length - 1) (k :: ks) ≤
                      max (stk.length - 1) (depthAux (stk.length - 2) (stk.length - 2) ks) := by
                    rw [depthAux_close _ _ k ks ho hc,
                      show stk.length - 1 - 1 = stk.length - 2 by omega]
                    exact depthAux_le_max (stk.length - 2) (stk.length - 1) ks
                  have hlenk := stepStk_len_close cap stk k hc hs
                  have hx : stk1.length - 1 = stk.length - 2 := by omega
                  rw [hx] at hih
                  have h1' : 1 + depthAux (stk.length - 1) (stk.length - 1) (k :: ks) ≤
                      1 + max (stk.length - 1)
                        (depthAux (stk.length - 2) (stk.length - 2) ks) :=
                    Nat.add_le_add_left hscan 1
                  have h2' : 1 + max (stk.length - 1)
                        (depthAux (stk.length - 2) (stk.length - 2) ks) ≤
                      max stk.length (1 + depthAux (stk.length - 2) (stk.length - 2) ks) := by
                    rcases Nat.le_total (stk.length - 1)
                      (depthAux (stk.length - 2) (stk.length - 2) ks) with hle | hle
                    · rw [Nat.max_eq_right hle, Nat.max_eq_right (by omega)]
                      omega
                    · rw [Nat.max_eq_left hle, Nat.max_eq_left (by omega)]
                      omega
                  have h3' : max stk.length
                        (1 + depthAux (stk.length - 2) (stk.length - 2) ks) ≤
                      max stk.length (runMax cap stk1 ks) :=
                    Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                      Nat.le_trans hih (Nat.le_max_right _ _)⟩
                  exact Nat.le_trans h1' (Nat.le_trans h2' h3')

theorem drive_stack_bound (cap : Nat) (stk stk' : List GState) (ks : List Json.Kind)
    (h : drive cap stk ks = some stk') :
    stk'.length ≤ stk.length + depth ks := by
  refine Nat.le_trans (le_runMax_of_drive cap stk ks h) ?_
  have := runMax_bound cap stk.length 0 stk ks (by omega)
  simpa [depth] using this

theorem drive_depth_lt_cap (cap : Nat) (hcap : 1 ≤ cap) (ks : List Json.Kind)
    (stk' : List GState) (h : drive cap [.docValue] ks = some stk') :
    depth ks < cap := by
  have hb : BotOK [.docValue] := Or.inl rfl
  have htrack := runMax_track cap [.docValue] ks h hb (by simp)
  have hcapm : runMax cap [.docValue] ks ≤ cap :=
    runMax_le_cap cap [.docValue] ks (by simpa using hcap)
  have hbnd : 1 + depth ks ≤ cap := by
    have := Nat.le_trans htrack hcapm
    simpa [depth, List.length_cons] using this
  omega

/-! ## Accept/refuse agreement with the structural relation -/

/-! ### The cap-free machine

The cap only ever refuses a push. Splitting the machine into its cap-free form and
the level budget keeps the grammar equivalence free of cap arithmetic, and the
budget lemma `runMaxInf_bound` shows the two machines agree whenever the budget
covers the nesting. -/

/-- Apply an action with no cap check: a push always succeeds. -/
def applyActionInf (tl : List GState) : Action → Option (List GState)
  | .replace t => some (t :: tl)
  | .push t c => some (c :: t :: tl)
  | .pop => some tl

/-- One cap-free step. -/
def stepStkInf (stk : List GState) (k : Json.Kind) : Option (List GState) :=
  match stk with
  | [] => none
  | s :: tl => (stepState s k).bind (applyActionInf tl)

/-- The cap-free run. -/
def driveInf : List GState → List Json.Kind → Option (List GState)
  | stk, [] => some stk
  | stk, k :: ks => (stepStkInf stk k).bind (fun stk' => driveInf stk' ks)

/-- The largest stack length reached by the cap-free run. -/
def runMaxInf : List GState → List Json.Kind → Nat
  | stk, [] => stk.length
  | stk, k :: ks =>
      max stk.length
        (match stepStkInf stk k with
         | some stk' => runMaxInf stk' ks
         | none => stk.length)

theorem runMaxInf_ge_left (stk : List GState) (ks : List Json.Kind) :
    stk.length ≤ runMaxInf stk ks := by
  cases ks with
  | nil => simp [runMaxInf]
  | cons k ks =>
      simp only [runMaxInf]
      exact Nat.le_max_left _ _

theorem runMaxInf_succ (stk : List GState) (k : Json.Kind) (ks : List Json.Kind)
    {stk1 : List GState} (h : stepStkInf stk k = some stk1) :
    runMaxInf stk (k :: ks) = max stk.length (runMaxInf stk1 ks) := by
  simp [runMaxInf, h]

theorem stepStk_to_inf {cap : Nat} {stk : List GState} {k : Json.Kind} {stk' : List GState}
    (h : stepStk cap stk k = some stk') : stepStkInf stk k = some stk' := by
  match stk with
  | [] => simp [stepStk] at h
  | s :: tl =>
      cases hst : stepState s k with
      | none => simp [stepStk, hst] at h
      | some act =>
          rw [stepStk, hst] at h
          simp only [Option.bind_some] at h
          simp only [stepStkInf, hst, Option.bind_some]
          cases act with
          | replace t => simpa [applyAction, applyActionInf] using h
          | push t c =>
              simp only [applyAction] at h
              split at h
              · injection h with h
                subst h
                simp [applyActionInf]
              · simp at h
          | pop => simpa [applyAction, applyActionInf] using h

theorem inf_to_stepStk {cap : Nat} {stk : List GState} {k : Json.Kind} {stk1 : List GState}
    (hlen : stk1.length ≤ cap) (h : stepStkInf stk k = some stk1) :
    stepStk cap stk k = some stk1 := by
  match stk with
  | [] => simp [stepStkInf] at h
  | s :: tl =>
      cases hst : stepState s k with
      | none => simp [stepStkInf, hst] at h
      | some act =>
          rw [stepStkInf, hst] at h
          simp only [Option.bind_some] at h
          simp only [stepStk, hst, Option.bind_some]
          cases act with
          | replace t => simpa [applyAction, applyActionInf] using h
          | push t c =>
              have hstep : stk1 = c :: t :: tl := by simpa [applyActionInf] using h.symm
              subst hstep
              simp only [List.length_cons] at hlen
              simp only [applyAction]
              rw [if_pos (by omega)]
          | pop => simpa [applyAction, applyActionInf] using h

theorem drive_to_inf (cap : Nat) (stk : List GState) (ks : List Json.Kind)
    {stk' : List GState} (h : drive cap stk ks = some stk') : driveInf stk ks = some stk' := by
  induction ks generalizing stk with
  | nil =>
      have hh : stk = stk' := by simpa [drive] using h
      simp only [driveInf, hh]
  | cons k ks ih =>
      cases hs : stepStk cap stk k with
      | none => simp [drive, hs] at h
      | some stk1 =>
          have h1 : drive cap stk1 ks = some stk' := by simpa [drive, hs] using h
          rw [driveInf, stepStk_to_inf hs]
          simp only [Option.bind_some]
          exact ih stk1 h1

theorem inf_to_drive (cap : Nat) (stk : List GState) (ks : List Json.Kind)
    {stk' : List GState} (hmax : runMaxInf stk ks ≤ cap) (h : driveInf stk ks = some stk') :
    drive cap stk ks = some stk' := by
  induction ks generalizing stk with
  | nil =>
      have hh : stk = stk' := by simpa [driveInf] using h
      simp only [drive, hh]
  | cons k ks ih =>
      cases hs : stepStkInf stk k with
      | none => simp [driveInf, hs] at h
      | some stk1 =>
          have h1 : driveInf stk1 ks = some stk' := by simpa [driveInf, hs] using h
          have hm : runMaxInf stk (k :: ks) = max stk.length (runMaxInf stk1 ks) :=
            runMaxInf_succ stk k ks hs
          have h1max : runMaxInf stk1 ks ≤ cap := by
            rw [hm] at hmax
            exact Nat.le_trans (Nat.le_max_right _ _) hmax
          have hlen : stk1.length ≤ cap := Nat.le_trans (runMaxInf_ge_left stk1 ks) h1max
          rw [drive, inf_to_stepStk hlen hs]
          simp only [Option.bind_some]
          exact ih stk1 h1max h1

theorem stepStkInf_length (stk : List GState) (k : Json.Kind) {stk1 : List GState}
    (h : stepStkInf stk k = some stk1) :
    stk1.length + (if closes k then 1 else 0) =
      stk.length + (if opens k then 1 else 0) := by
  match stk with
  | [] => simp [stepStkInf] at h
  | s :: tl =>
      cases hst : stepState s k with
      | none => simp [stepStkInf, hst] at h
      | some act =>
          rw [stepStkInf, hst] at h
          simp only [Option.bind_some] at h
          cases act with
          | replace t =>
              simp only [applyActionInf, Option.some.injEq] at h
              subst h
              have hne := stepState_replace_neither hst
              simp [hne.1, hne.2] <;> omega
          | push t c =>
              simp only [applyActionInf, Option.some.injEq] at h
              subst h
              have ho := stepState_push_opens hst
              have hcl := opens_closes k ho
              simp [ho, hcl] <;> omega
          | pop =>
              simp only [applyActionInf, Option.some.injEq] at h
              subst h
              have hc := stepState_pop_closes hst
              have ho := closes_opens k hc
              simp [ho, hc] <;> omega

theorem stepStkInf_len_open (stk : List GState) (k : Json.Kind) {stk1 : List GState}
    (ho : opens k = true) (h : stepStkInf stk k = some stk1) :
    stk1.length = stk.length + 1 := by
  have hh := stepStkInf_length stk k h
  simp [ho, opens_closes k ho] at hh
  omega

theorem stepStkInf_len_close (stk : List GState) (k : Json.Kind) {stk1 : List GState}
    (hc : closes k = true) (h : stepStkInf stk k = some stk1) :
    stk1.length + 1 = stk.length := by
  have hh := stepStkInf_length stk k h
  simp [hc, closes_opens k hc] at hh
  omega

theorem stepStkInf_len_other (stk : List GState) (k : Json.Kind) {stk1 : List GState}
    (ho : opens k = false) (hc : closes k = false) (h : stepStkInf stk k = some stk1) :
    stk1.length = stk.length := by
  have hh := stepStkInf_length stk k h
  simp [ho, hc] at hh
  omega

theorem runMaxInf_bound (L cur : Nat) (stk : List GState) (ks : List Json.Kind)
    (hlen : stk.length ≤ L + cur) :
    runMaxInf stk ks ≤ L + depthAux cur cur ks := by
  induction ks generalizing stk cur with
  | nil => simpa [runMaxInf, depthAux] using hlen
  | cons k ks ih =>
      cases hs : stepStkInf stk k with
      | none =>
          have h0 : runMaxInf stk (k :: ks) = stk.length := by simp [runMaxInf, hs]
          rw [h0]
          have h1 : cur ≤ depthAux cur cur (k :: ks) := le_depthAux_cur cur _
          omega
      | some stk1 =>
          rw [runMaxInf_succ stk k ks hs]
          cases ho : opens k with
          | true =>
              have hcl := opens_closes k ho
              have hscan : depthAux cur cur (k :: ks) = depthAux (cur + 1) (cur + 1) ks := by
                rw [depthAux_open cur cur k ks ho,
                  show max cur (cur + 1) = cur + 1 by omega]
              rw [hscan]
              have hlenk := stepStkInf_len_open stk k ho hs
              have h2 : runMaxInf stk1 ks ≤ L + depthAux (cur + 1) (cur + 1) ks :=
                ih (stk := stk1) (cur := cur + 1) (by omega)
              have h3 : cur ≤ depthAux (cur + 1) (cur + 1) ks :=
                Nat.le_trans (by omega) (le_depthAux_cur (cur + 1) ks)
              exact Nat.max_le.mpr ⟨by omega, h2⟩
          | false =>
              cases hc : closes k with
              | false =>
                  have hscan : depthAux cur cur (k :: ks) = depthAux cur cur ks :=
                    depthAux_other cur cur k ks ho hc
                  rw [hscan]
                  have hlenk := stepStkInf_len_other stk k ho hc hs
                  have h2 : runMaxInf stk1 ks ≤ L + depthAux cur cur ks :=
                    ih (stk := stk1) (cur := cur) (by omega)
                  have h3 : cur ≤ depthAux cur cur ks := le_depthAux_cur cur ks
                  exact Nat.max_le.mpr ⟨by omega, h2⟩
              | true =>
                  have hscan : depthAux cur cur (k :: ks) = depthAux (cur - 1) cur ks :=
                    depthAux_close cur cur k ks ho hc
                  rw [hscan]
                  have hlenk := stepStkInf_len_close stk k hc hs
                  have h2 : runMaxInf stk1 ks ≤ L + depthAux (cur - 1) (cur - 1) ks :=
                    ih (stk := stk1) (cur := cur - 1) (by omega)
                  have hmono : depthAux (cur - 1) (cur - 1) ks ≤ depthAux (cur - 1) cur ks :=
                    depthAux_mono (by omega) (by omega) ks
                  have h3 : cur ≤ depthAux (cur - 1) cur ks := le_depthAux_mx (cur - 1) cur ks
                  refine Nat.max_le.mpr ⟨by omega, ?_⟩
                  omega

/-- A phase of the structural grammar, as the machine's stack reads it. -/
inductive Phase where
  | val | arr | memb | obj
deriving DecidableEq, Repr

/-- The state a completed value replaces the entry state with. -/
def afterVal : GState → GState
  | .docValue => .docDone
  | .arrFirst => .arrAfter
  | .arrNext => .arrAfter
  | .objValue => .objAfter
  | _ => .docDone

/-- The states a value may start in. -/
def ValStart : GState → Prop
  | .docValue | .arrFirst | .arrNext | .objValue => True
  | _ => False

/-- The grammar's phrases read on the machine's stack and grammar phase: `Run ph out tl ks rem`
says the phrase's tokens are `ks` (the whole remaining list), `rem` follows the phrase, `out` is
the frame's continuation state and `tl` the stack below it. -/
inductive Run : Phase → GState → List GState → List Json.Kind → List Json.Kind → Prop where
  | atom {out tl k rest} (hk : 6 ≤ kindTag k) : Run .val out tl (k :: rest) rest
  | emptyArr {out tl rest} : Run .val out tl (.openBracket :: .closeBracket :: rest) rest
  | emptyObj {out tl rest} : Run .val out tl (.openBrace :: .closeBrace :: rest) rest
  | arr {out tl body rest} (h : Run .arr out tl body rest) :
      Run .val out tl (.openBracket :: body) rest
  | obj {out tl body rest} (h : Run .obj out tl body rest) :
      Run .val out tl (.openBrace :: body) rest
  | arrLast {out tl v rest} (h : Run .val .arrAfter (out :: tl) v (.closeBracket :: rest)) :
      Run .arr out tl v rest
  | arrMore {out tl v body rest} (h : Run .val .arrAfter (out :: tl) v (.comma :: body))
      (hr : Run .arr out tl body rest) : Run .arr out tl v rest
  | memMk {out tl v rest} (h : Run .val .objAfter (out :: tl) v rest) :
      Run .memb out tl (.string :: .colon :: v) rest
  | objLast {out tl m rest} (h : Run .memb out tl m (.closeBrace :: rest)) :
      Run .obj out tl m rest
  | objMore {out tl m body rest} (h : Run .memb out tl m (.comma :: body))
      (hr : Run .obj out tl body rest) : Run .obj out tl m rest

/-- What the machine does along a phrase: the cap-free run of the phase's tokens from its entry
state ends at its exit frame. -/
def RunSpec (ph : Phase) (out : GState) (tl : List GState)
    (ks rem : List Json.Kind) : Prop :=
  match ph with
  | .val => ∀ (s : GState), afterVal s = out → ValStart s →
      driveInf (s :: tl) ks = driveInf (out :: tl) rem
  | .arr => ∀ (s : GState), (s = .arrFirst ∨ s = .arrNext) →
      driveInf (s :: out :: tl) ks = driveInf (out :: tl) rem
  | .memb => ∀ (s : GState), (s = .objFirst ∨ s = .objNext) →
      driveInf (s :: out :: tl) ks = driveInf (.objAfter :: out :: tl) rem
  | .obj => ∀ (s : GState), (s = .objFirst ∨ s = .objNext) →
      driveInf (s :: out :: tl) ks = driveInf (out :: tl) rem

/-- The grammar a phase denotes. -/
def GramSpec (ph : Phase) (out : GState) (tl : List GState)
    (ks rem : List Json.Kind) : Prop :=
  match ph with
  | .val => V ks rem
  | .arr => ArrBody ks rem
  | .memb => Member ks rem
  | .obj => ObjBody ks rem

theorem driveInf_cons {s : GState} {tl : List GState} {k : Json.Kind} {ks : List Json.Kind}
    {act : Action} (h : stepState s k = some act) :
    driveInf (s :: tl) (k :: ks) =
      (applyActionInf tl act).bind (fun stk' => driveInf stk' ks) := by
  simp [driveInf, stepStkInf, h]

theorem stepState_val_atom {s : GState} (hs : ValStart s) {k : Json.Kind}
    (hk : 6 ≤ kindTag k) : stepState s k = some (.replace (afterVal s)) := by
  cases s <;> cases k <;> simp_all [ValStart, afterVal, stepState, stepDocValue,
    stepArrFirst, stepArrNext, stepObjValue, kindTag]

theorem stepState_arrFirst_close : stepState .arrFirst .closeBracket = some .pop := rfl
theorem stepState_objFirst_close : stepState .objFirst .closeBrace = some .pop := rfl
theorem stepState_arrAfter_close : stepState .arrAfter .closeBracket = some .pop := rfl
theorem stepState_objAfter_close : stepState .objAfter .closeBrace = some .pop := rfl
theorem stepState_arrAfter_comma : stepState .arrAfter .comma = some (.replace .arrNext) := rfl
theorem stepState_objAfter_comma : stepState .objAfter .comma = some (.replace .objNext) := rfl
theorem stepState_objFirst_string :
    stepState .objFirst .string = some (.replace .objColon) := rfl
theorem stepState_objNext_string :
    stepState .objNext .string = some (.replace .objColon) := rfl
theorem stepState_objColon_colon : stepState .objColon .colon = some (.replace .objValue) := rfl

theorem stepState_val_openBracket {s : GState} (hs : ValStart s) :
    stepState s .openBracket = some (.push (afterVal s) .arrFirst) := by
  cases s <;> simp_all [ValStart, afterVal, stepState, stepDocValue, stepArrFirst,
    stepArrNext, stepObjValue]

theorem stepState_val_openBrace {s : GState} (hs : ValStart s) :
    stepState s .openBrace = some (.push (afterVal s) .objFirst) := by
  cases s <;> simp_all [ValStart, afterVal, stepState, stepDocValue, stepArrFirst,
    stepArrNext, stepObjValue]

/-- A phrase runs exactly as its grammar reads it, with no cap in the way. -/
theorem Run_run {ph : Phase} {out : GState} {tl : List GState} {ks rem : List Json.Kind}
    (h : Run ph out tl ks rem) : RunSpec ph out tl ks rem := by
  induction h with
  | atom hk =>
      intro s hs hvs
      rw [driveInf_cons (stepState_val_atom hvs hk), applyActionInf]
      simp only [Option.bind_some]
      rw [hs]
  | emptyArr =>
      intro s hs hvs
      rw [driveInf_cons (stepState_val_openBracket hvs), applyActionInf]
      simp only [Option.bind_some]
      rw [driveInf_cons (s := .arrFirst) stepState_arrFirst_close]
      simp only [stepState, stepArrFirst, applyActionInf, Option.bind_some]
      rw [hs]
  | emptyObj =>
      intro s hs hvs
      rw [driveInf_cons (stepState_val_openBrace hvs), applyActionInf]
      simp only [Option.bind_some]
      rw [driveInf_cons (s := .objFirst) stepState_objFirst_close]
      simp only [stepState, stepObjFirst, applyActionInf, Option.bind_some]
      rw [hs]
  | arr hb ih =>
      intro s hs hvs
      rw [driveInf_cons (stepState_val_openBracket hvs), applyActionInf]
      simp only [Option.bind_some]
      rw [hs]
      exact ih .arrFirst (Or.inl rfl)
  | obj hb ih =>
      intro s hs hvs
      rw [driveInf_cons (stepState_val_openBrace hvs), applyActionInf]
      simp only [Option.bind_some]
      rw [hs]
      exact ih .objFirst (Or.inl rfl)
  | arrLast hv ih =>
      intro s hs
      rcases hs with rfl | rfl
      · rw [ih .arrFirst rfl trivial]
        rw [driveInf_cons (s := .arrAfter) stepState_arrAfter_close]
        simp only [stepState, stepArrAfter, applyActionInf, Option.bind_some]
      · rw [ih .arrNext rfl trivial]
        rw [driveInf_cons (s := .arrAfter) stepState_arrAfter_close]
        simp only [stepState, stepArrAfter, applyActionInf, Option.bind_some]
  | arrMore hv hr ihv ihr =>
      intro s hs
      rcases hs with rfl | rfl
      · rw [ihv .arrFirst rfl trivial]
        rw [driveInf_cons (s := .arrAfter) stepState_arrAfter_comma]
        simp only [stepState, stepArrAfter, applyActionInf, Option.bind_some]
        exact ihr .arrNext (Or.inr rfl)
      · rw [ihv .arrNext rfl trivial]
        rw [driveInf_cons (s := .arrAfter) stepState_arrAfter_comma]
        simp only [stepState, stepArrAfter, applyActionInf, Option.bind_some]
        exact ihr .arrNext (Or.inr rfl)
  | memMk hv ih =>
      intro s hs
      rcases hs with rfl | rfl
      · rw [driveInf_cons (s := .objFirst) stepState_objFirst_string]
        simp only [stepState, stepObjFirst, applyActionInf, Option.bind_some]
        rw [driveInf_cons (s := .objColon) stepState_objColon_colon]
        simp only [stepState, stepObjColon, applyActionInf, Option.bind_some]
        exact ih .objValue rfl trivial
      · rw [driveInf_cons (s := .objNext) stepState_objNext_string]
        simp only [stepState, stepObjNext, applyActionInf, Option.bind_some]
        rw [driveInf_cons (s := .objColon) stepState_objColon_colon]
        simp only [stepState, stepObjColon, applyActionInf, Option.bind_some]
        exact ih .objValue rfl trivial
  | objLast hm ih =>
      intro s hs
      rcases hs with rfl | rfl
      · rw [ih .objFirst (Or.inl rfl)]
        rw [driveInf_cons (s := .objAfter) stepState_objAfter_close]
        simp only [stepState, stepObjAfter, applyActionInf, Option.bind_some]
      · rw [ih .objNext (Or.inr rfl)]
        rw [driveInf_cons (s := .objAfter) stepState_objAfter_close]
        simp only [stepState, stepObjAfter, applyActionInf, Option.bind_some]
  | objMore hm hr ihm ihr =>
      intro s hs
      rcases hs with rfl | rfl
      · rw [ihm .objFirst (Or.inl rfl)]
        rw [driveInf_cons (s := .objAfter) stepState_objAfter_comma]
        simp only [stepState, stepObjAfter, applyActionInf, Option.bind_some]
        exact ihr .objNext (Or.inr rfl)
      · rw [ihm .objNext (Or.inr rfl)]
        rw [driveInf_cons (s := .objAfter) stepState_objAfter_comma]
        simp only [stepState, stepObjAfter, applyActionInf, Option.bind_some]
        exact ihr .objNext (Or.inr rfl)

/-- A run of any phase is its grammar's phrase. -/
theorem Run_gram {ph : Phase} {out : GState} {tl : List GState} {ks rem : List Json.Kind}
    (h : Run ph out tl ks rem) : GramSpec ph out tl ks rem := by
  induction h with
  | atom hk => exact V.atom hk
  | emptyArr => exact V.emptyArr
  | emptyObj => exact V.emptyObj
  | arr hb ih => exact V.arr ih
  | obj hb ih => exact V.obj ih
  | arrLast hv ih => exact ArrBody.last ih
  | arrMore hv hr ihv ihr => exact ArrBody.more ihv ihr
  | memMk hv ih => exact Member.mk ih
  | objLast hm ih => exact ObjBody.last ih
  | objMore hm hr ihm ihr => exact ObjBody.more ihm ihr

/-! #### Every grammar phrase is a run of its phase

The grammar's four relations are a mutual inductive block, so the translation to `Run` goes
through the block's mutual recursor: the four elimination motives are the four `Run`
statements, frame-quantified, and the ten premises are the ten `Run` introduction rules. -/

private theorem runPrem_atom {k : Json.Kind} {rest : List Json.Kind} (hk : 6 ≤ kindTag k) :
    ∀ (out : GState) (tl : List GState), Run .val out tl (k :: rest) rest :=
  fun _ _ => Run.atom hk

private theorem runPrem_emptyArr {rest : List Json.Kind} :
    ∀ (out : GState) (tl : List GState),
      Run .val out tl (.openBracket :: .closeBracket :: rest) rest :=
  fun _ _ => Run.emptyArr

private theorem runPrem_emptyObj {rest : List Json.Kind} :
    ∀ (out : GState) (tl : List GState),
      Run .val out tl (.openBrace :: .closeBrace :: rest) rest :=
  fun _ _ => Run.emptyObj

private theorem runPrem_arr {body rest : List Json.Kind} (h : ArrBody body rest) :
    (∀ (out : GState) (tl : List GState), Run .arr out tl body rest) →
    ∀ (out : GState) (tl : List GState),
      Run .val out tl (.openBracket :: body) rest :=
  fun ih out tl => Run.arr (ih out tl)

private theorem runPrem_obj {body rest : List Json.Kind} (h : ObjBody body rest) :
    (∀ (out : GState) (tl : List GState), Run .obj out tl body rest) →
    ∀ (out : GState) (tl : List GState),
      Run .val out tl (.openBrace :: body) rest :=
  fun ih out tl => Run.obj (ih out tl)

private theorem runPrem_arrLast {v rest : List Json.Kind}
    (h : V v (.closeBracket :: rest)) :
    (∀ (out : GState) (tl : List GState), Run .val out tl v (.closeBracket :: rest)) →
    ∀ (out : GState) (tl : List GState), Run .arr out tl v rest :=
  fun ih out tl => Run.arrLast (ih .arrAfter (out :: tl))

private theorem runPrem_arrMore {v body rest : List Json.Kind}
    (h : V v (.comma :: body)) (hr : ArrBody body rest)
    (ihv : ∀ (out : GState) (tl : List GState), Run .val out tl v (.comma :: body))
    (ihr : ∀ (out : GState) (tl : List GState), Run .arr out tl body rest) :
    ∀ (out : GState) (tl : List GState), Run .arr out tl v rest :=
  fun out tl => Run.arrMore (ihv .arrAfter (out :: tl)) (ihr out tl)

private theorem runPrem_memMk {v rest : List Json.Kind} (h : V v rest) :
    (∀ (out : GState) (tl : List GState), Run .val out tl v rest) →
    ∀ (out : GState) (tl : List GState),
      Run .memb out tl (.string :: .colon :: v) rest :=
  fun ih out tl => Run.memMk (ih .objAfter (out :: tl))

private theorem runPrem_objLast {m rest : List Json.Kind}
    (h : Member m (.closeBrace :: rest)) :
    (∀ (out : GState) (tl : List GState), Run .memb out tl m (.closeBrace :: rest)) →
    ∀ (out : GState) (tl : List GState), Run .obj out tl m rest :=
  fun ih out tl => Run.objLast (ih out tl)

private theorem runPrem_objMore {m body rest : List Json.Kind}
    (h : Member m (.comma :: body)) (hr : ObjBody body rest)
    (ihm : ∀ (out : GState) (tl : List GState), Run .memb out tl m (.comma :: body))
    (ihr : ∀ (out : GState) (tl : List GState), Run .obj out tl body rest) :
    ∀ (out : GState) (tl : List GState), Run .obj out tl m rest :=
  fun out tl => Run.objMore (ihm out tl) (ihr out tl)

/-- Every value phrase is a value run. -/
theorem Val_to_Run {ks rem : List Json.Kind} (h : V ks rem) :
    ∀ (out : GState) (tl : List GState), Run .val out tl ks rem :=
  V.rec
    (motive_1 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .val out tl a b)
    (motive_2 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .arr out tl a b)
    (motive_3 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .memb out tl a b)
    (motive_4 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .obj out tl a b)
    runPrem_atom runPrem_emptyArr runPrem_emptyObj runPrem_arr runPrem_obj
    runPrem_arrLast runPrem_arrMore runPrem_memMk runPrem_objLast runPrem_objMore h

/-- Every array body is an array run. -/
theorem ArrBody_to_Run {ks rem : List Json.Kind} (h : ArrBody ks rem) :
    ∀ (out : GState) (tl : List GState), Run .arr out tl ks rem :=
  ArrBody.rec
    (motive_1 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .val out tl a b)
    (motive_2 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .arr out tl a b)
    (motive_3 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .memb out tl a b)
    (motive_4 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .obj out tl a b)
    runPrem_atom runPrem_emptyArr runPrem_emptyObj runPrem_arr runPrem_obj
    runPrem_arrLast runPrem_arrMore runPrem_memMk runPrem_objLast runPrem_objMore h

/-- Every object member is a member run. -/
theorem Member_to_Run {ks rem : List Json.Kind} (h : Member ks rem) :
    ∀ (out : GState) (tl : List GState), Run .memb out tl ks rem :=
  Member.rec
    (motive_1 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .val out tl a b)
    (motive_2 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .arr out tl a b)
    (motive_3 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .memb out tl a b)
    (motive_4 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .obj out tl a b)
    runPrem_atom runPrem_emptyArr runPrem_emptyObj runPrem_arr runPrem_obj
    runPrem_arrLast runPrem_arrMore runPrem_memMk runPrem_objLast runPrem_objMore h

/-- Every object body is an object run. -/
theorem ObjBody_to_Run {ks rem : List Json.Kind} (h : ObjBody ks rem) :
    ∀ (out : GState) (tl : List GState), Run .obj out tl ks rem :=
  ObjBody.rec
    (motive_1 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .val out tl a b)
    (motive_2 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .arr out tl a b)
    (motive_3 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .memb out tl a b)
    (motive_4 := fun a b _ => ∀ (out : GState) (tl : List GState), Run .obj out tl a b)
    runPrem_atom runPrem_emptyArr runPrem_emptyObj runPrem_arr runPrem_obj
    runPrem_arrLast runPrem_arrMore runPrem_memMk runPrem_objLast runPrem_objMore h

/-! #### The run's decomposition

Reading a successful cap-free run back through the grammar. The stack never passes a
`docDone` with a non-empty tail, which is what makes the bottom frame a document. -/

theorem driveInf_docDone_eq (tl : List GState) (ks : List Json.Kind)
    (h : driveInf (.docDone :: tl) ks = some [.docDone]) : ks = [] ∧ tl = [] := by
  cases ks with
  | nil =>
      have hh : .docDone :: tl = [.docDone] := by simpa [driveInf] using h
      exact ⟨rfl, by simpa using hh⟩
  | cons k ks' => simp [driveInf, stepStkInf, stepState, stepDocDone] at h

theorem driveInf_tail_preserved (pre rest : List GState) (ks : List Json.Kind)
    (hrest : rest ≠ []) {stk' : List GState}
    (h : driveInf (pre ++ .docDone :: rest) ks = some stk') :
    ∃ pre', stk' = pre' ++ .docDone :: rest := by
  induction ks generalizing pre with
  | nil => exact ⟨pre, by simpa [driveInf] using h.symm⟩
  | cons k ks ih =>
      cases pre with
      | nil => simp [driveInf, stepStkInf, stepState, stepDocDone] at h
      | cons s pre' =>
          cases hs : stepStkInf (s :: (pre' ++ .docDone :: rest)) k with
          | none => simp [driveInf, hs] at h
          | some stk1 =>
              have h1 : driveInf stk1 ks = some stk' := by simpa [driveInf, hs] using h
              cases hst : stepState s k with
              | none => simp [stepStkInf, hst] at hs
              | some act =>
                  rw [stepStkInf, hst] at hs
                  simp only [Option.bind_some] at hs
                  cases act with
                  | replace t =>
                      simp only [applyActionInf, Option.some.injEq] at hs
                      subst hs
                      exact ih (t :: pre') h1
                  | push t c =>
                      simp only [applyActionInf, Option.some.injEq] at hs
                      subst hs
                      exact ih (c :: t :: pre') h1
                  | pop =>
                      simp only [applyActionInf, Option.some.injEq] at hs
                      subst hs
                      exact ih pre' h1

theorem driveInf_mid_impossible (pre : List GState) (out : GState) (tl : List GState)
    (ks : List Json.Kind) (h : driveInf (pre ++ .docDone :: out :: tl) ks = some [.docDone]) :
    False := by
  obtain ⟨pre', hpre⟩ := driveInf_tail_preserved pre (out :: tl) ks (by simp) h
  have hlen : ([.docDone] : List GState).length =
      (pre' ++ .docDone :: out :: tl).length := congrArg List.length hpre
  simp only [List.length_singleton, List.length_append, List.length_cons,
    List.length_nil] at hlen
  omega

/-- The decomposition a run from the bottom frame supports.  Every remainder the
decomposition exposes is no longer than the token list it came from, which is the
decreasing measure the induction uses. -/
def DecTop (s : GState) (tl : List GState) (ks : List Json.Kind) : Prop :=
  match s with
  | .docValue =>
      ∃ rem, rem.length ≤ ks.length ∧ Run .val .docDone tl ks rem ∧
        driveInf (.docDone :: tl) rem = some [.docDone]
  | _ => ks = [] ∧ tl = []

/-- The decomposition a run from a container frame supports. -/
def DecC (s : GState) (out : GState) (tl : List GState) (ks : List Json.Kind) : Prop :=
  match s with
  | .arrFirst =>
      (∃ rest, rest.length ≤ ks.length ∧ ks = .closeBracket :: rest ∧
        driveInf (out :: tl) rest = some [.docDone]) ∨
      (∃ rest, rest.length ≤ ks.length ∧ Run .arr out tl ks rest ∧
        driveInf (out :: tl) rest = some [.docDone])
  | .arrNext =>
      ∃ rest, rest.length ≤ ks.length ∧ Run .arr out tl ks rest ∧
        driveInf (out :: tl) rest = some [.docDone]
  | .arrAfter =>
      (∃ rest, rest.length ≤ ks.length ∧ ks = .comma :: rest ∧
        driveInf (.arrNext :: out :: tl) rest = some [.docDone]) ∨
      (∃ rest, rest.length ≤ ks.length ∧ ks = .closeBracket :: rest ∧
        driveInf (out :: tl) rest = some [.docDone])
  | .objFirst =>
      (∃ rest, rest.length ≤ ks.length ∧ ks = .closeBrace :: rest ∧
        driveInf (out :: tl) rest = some [.docDone]) ∨
      (∃ rest, rest.length ≤ ks.length ∧ Run .obj out tl ks rest ∧
        driveInf (out :: tl) rest = some [.docDone])
  | .objNext =>
      ∃ rest, rest.length ≤ ks.length ∧ Run .obj out tl ks rest ∧
        driveInf (out :: tl) rest = some [.docDone]
  | .objColon =>
      ∃ rest, rest.length ≤ ks.length ∧ ks = .colon :: rest ∧
        driveInf (.objValue :: out :: tl) rest = some [.docDone]
  | .objValue =>
      ∃ rest, rest.length ≤ ks.length ∧ Run .val .objAfter (out :: tl) ks rest ∧
        driveInf (.objAfter :: out :: tl) rest = some [.docDone]
  | .objAfter =>
      (∃ rest, rest.length ≤ ks.length ∧ ks = .comma :: rest ∧
        driveInf (.objNext :: out :: tl) rest = some [.docDone]) ∨
      (∃ rest, rest.length ≤ ks.length ∧ ks = .closeBrace :: rest ∧
        driveInf (out :: tl) rest = some [.docDone])
  | _ => False

/-- Every frame except the bottom one is a container or value-continuation state;
the two document frames occur only at the bottom.  This is what keeps a pop to a
single frame at a document state. -/
def NoDocAboveBot : List GState → Prop
  | [] => True
  | [s] => True
  | s :: t :: tl => s ≠ .docValue ∧ s ≠ .docDone ∧ NoDocAboveBot (t :: tl)

/-- A reachable stack: its bottom is a document frame and no document frame sits
above another. -/
def GoodStk (stk : List GState) : Prop := BotOK stk ∧ NoDocAboveBot stk

/-- The shape-indexed decomposition a successful cap-free run supports. -/
def DecStk (stk : List GState) (ks : List Json.Kind) : Prop :=
  match stk with
  | [] => False
  | [s] => DecTop s [] ks
  | s :: out :: tl => DecC s out tl ks

theorem GoodStk_replace {out : GState} {tl : List GState} {t : GState}
    (hb : BotOK (out :: tl)) (hnd : NoDocAboveBot (out :: tl))
    (ht1 : t ≠ .docValue) (ht2 : t ≠ .docDone) : GoodStk (t :: out :: tl) := by
  refine ⟨?_, ?_⟩
  · show BotOK (out :: tl); exact hb
  · show t ≠ .docValue ∧ t ≠ .docDone ∧ NoDocAboveBot (out :: tl)
    exact ⟨ht1, ht2, hnd⟩

theorem GoodStk_push {out : GState} {tl : List GState} {t c : GState}
    (hb : BotOK (out :: tl)) (hnd : NoDocAboveBot (out :: tl))
    (hc1 : c ≠ .docValue) (hc2 : c ≠ .docDone)
    (ht1 : t ≠ .docValue) (ht2 : t ≠ .docDone) : GoodStk (c :: t :: out :: tl) := by
  refine ⟨?_, ?_⟩
  · show BotOK (t :: out :: tl)
    show BotOK (out :: tl)
    exact hb
  · show c ≠ .docValue ∧ c ≠ .docDone ∧ NoDocAboveBot (t :: out :: tl)
    refine ⟨hc1, hc2, ?_⟩
    show t ≠ .docValue ∧ t ≠ .docDone ∧ NoDocAboveBot (out :: tl)
    exact ⟨ht1, ht2, hnd⟩

theorem GoodStk_single {s : GState} (hs : s = .docValue ∨ s = .docDone) : GoodStk [s] := by
  refine ⟨?_, ?_⟩
  · show s = .docValue ∨ s = .docDone; exact hs
  · exact trivial

theorem GoodStk_pair_docDone {c : GState} (hc1 : c ≠ .docValue) (hc2 : c ≠ .docDone) :
    GoodStk (c :: [.docDone]) := by
  refine ⟨?_, ?_⟩
  · show BotOK ([.docDone] : List GState); exact Or.inr rfl
  · show c ≠ .docValue ∧ c ≠ .docDone ∧ NoDocAboveBot ([.docDone] : List GState)
    exact ⟨hc1, hc2, trivial⟩

/-- Closing a run from a continuation frame: the array body of a value run is
completed by the decomposition of what follows the value. -/
theorem arr_run_of_val {out : GState} {tl : List GState} {ksval r : List Json.Kind}
    (hv : Run .val .arrAfter (out :: tl) ksval r)
    (hrlen : r.length ≤ ksval.length)
    (hdec : DecC .arrAfter out tl r)
    (hnext : ∀ (r2 : List Json.Kind), r2.length ≤ r.length →
      driveInf (.arrNext :: out :: tl) r2 = some [.docDone] →
      ∃ r3, r3.length ≤ r2.length ∧ Run .arr out tl r2 r3 ∧
        driveInf (out :: tl) r3 = some [.docDone]) :
    ∃ r3, r3.length ≤ ksval.length ∧ Run .arr out tl ksval r3 ∧
      driveInf (out :: tl) r3 = some [.docDone] := by
  rcases hdec with ⟨r2, hr2, heq, hd⟩ | ⟨r2, hr2, heq, hd⟩
  · obtain ⟨r3, hr3, hrun, hd3⟩ := hnext r2 (by omega) hd
    rw [heq] at hv
    exact ⟨r3, by omega, Run.arrMore hv hrun, hd3⟩
  · rw [heq] at hv
    exact ⟨r2, by omega, Run.arrLast hv, hd⟩

/-- Closing a run from an object continuation: the member run is completed by the
decomposition of what follows the member. -/
theorem obj_run_of_mem {out : GState} {tl : List GState} {m rest : List Json.Kind}
    (hm : Run .memb out tl m rest)
    (hre : rest.length ≤ m.length)
    (hdec : DecC .objAfter out tl rest)
    (hnext : ∀ (r2 : List Json.Kind), r2.length ≤ rest.length →
      driveInf (.objNext :: out :: tl) r2 = some [.docDone] →
      ∃ r3, r3.length ≤ r2.length ∧ Run .obj out tl r2 r3 ∧
        driveInf (out :: tl) r3 = some [.docDone]) :
    ∃ r3, r3.length ≤ m.length ∧ Run .obj out tl m r3 ∧
      driveInf (out :: tl) r3 = some [.docDone] := by
  rcases hdec with ⟨r2, hr2, heq, hd⟩ | ⟨r2, hr2, heq, hd⟩
  · obtain ⟨r3, hr3, hrun, hd3⟩ := hnext r2 (by omega) hd
    rw [heq] at hm
    exact ⟨r3, by omega, Run.objMore hm hrun, hd3⟩
  · rw [heq] at hm
    exact ⟨r2, by omega, Run.objLast hm, hd⟩

/-- A value position opening an array: the array body is the value. -/
theorem decC_objValue_array {out : GState} {tl : List GState} {ks' : List Json.Kind}
    (hdec : DecC .arrFirst .objAfter (out :: tl) ks') :
    DecC .objValue out tl (.openBracket :: ks') := by
  rcases hdec with ⟨r, hr, hks, hd⟩ | ⟨r, hr, hrun, hd⟩
  · refine ⟨r, ?_, ?_, hd⟩
    · rw [hks]; simp only [List.length_cons]; omega
    · rw [hks]; exact Run.emptyArr
  · exact ⟨r, by simp only [List.length_cons]; omega, Run.arr hrun, hd⟩

/-- A value position opening an object: the object body is the value. -/
theorem decC_objValue_object {out : GState} {tl : List GState} {ks' : List Json.Kind}
    (hdec : DecC .objFirst .objAfter (out :: tl) ks') :
    DecC .objValue out tl (.openBrace :: ks') := by
  rcases hdec with ⟨r, hr, hks, hd⟩ | ⟨r, hr, hrun, hd⟩
  · refine ⟨r, ?_, ?_, hd⟩
    · rw [hks]; simp only [List.length_cons]; omega
    · rw [hks]; exact Run.emptyObj
  · exact ⟨r, by simp only [List.length_cons]; omega, Run.obj hrun, hd⟩

/-- An atom as an array's first or next element. -/
theorem decC_arrFirst_atom {out : GState} {tl : List GState} {k : Json.Kind}
    {ks' : List Json.Kind} (hk : 6 ≤ kindTag k) (hdec : DecC .arrAfter out tl ks')
    (hnext : ∀ (r2 : List Json.Kind), r2.length ≤ ks'.length →
      driveInf (.arrNext :: out :: tl) r2 = some [.docDone] →
      ∃ r3, r3.length ≤ r2.length ∧ Run .arr out tl r2 r3 ∧
        driveInf (out :: tl) r3 = some [.docDone]) :
    DecC .arrFirst out tl (k :: ks') :=
  Or.inr (arr_run_of_val
    (hv := Run.atom (out := .arrAfter) (tl := out :: tl) (k := k) (rest := ks') hk)
    (by simp) hdec hnext)

theorem decC_arrNext_atom {out : GState} {tl : List GState} {k : Json.Kind}
    {ks' : List Json.Kind} (hk : 6 ≤ kindTag k) (hdec : DecC .arrAfter out tl ks')
    (hnext : ∀ (r2 : List Json.Kind), r2.length ≤ ks'.length →
      driveInf (.arrNext :: out :: tl) r2 = some [.docDone] →
      ∃ r3, r3.length ≤ r2.length ∧ Run .arr out tl r2 r3 ∧
        driveInf (out :: tl) r3 = some [.docDone]) :
    DecC .arrNext out tl (k :: ks') :=
  arr_run_of_val
    (hv := Run.atom (out := .arrAfter) (tl := out :: tl) (k := k) (rest := ks') hk)
    (by simp) hdec hnext

/-- An atom as an object member's value. -/
theorem decC_objValue_atom {out : GState} {tl : List GState} {k : Json.Kind}
    {ks' : List Json.Kind} (hk : 6 ≤ kindTag k)
    (h : driveInf (.objAfter :: out :: tl) ks' = some [.docDone]) :
    DecC .objValue out tl (k :: ks') :=
  ⟨ks', by simp, Run.atom (out := .objAfter) (tl := out :: tl) (k := k) (rest := ks') hk, h⟩

/-- Every successful cap-free run is a grammar phrase, indexed by the bottom frame
of the stack it starts from. -/
theorem driveInf_decStk (stk : List GState) (ks : List Json.Kind)
    (hgood : GoodStk stk) (h : driveInf stk ks = some [.docDone]) : DecStk stk ks := by
  have key : ∀ m, ∀ (ks : List Json.Kind), ks.length ≤ m →
      ∀ (stk : List GState), GoodStk stk →
        driveInf stk ks = some [.docDone] → DecStk stk ks := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro ks hlen stk hgood h
      cases ks with
      | nil =>
          have hstk : stk = [.docDone] := by simpa [driveInf] using h
          subst hstk
          exact ⟨rfl, rfl⟩
      | cons k ks' =>
          cases stk with
          | nil => exact hgood.1
          | cons s rest =>
              cases rest with
              | nil =>
                  -- a single bottom frame
                  have hkl : (k :: ks').length = ks'.length + 1 := by simp
                  have hs : s = .docValue ∨ s = .docDone := hgood.1
                  rcases hs with rfl | rfl
                  · -- docValue
                    cases k with
                    | null =>
                        simp only [driveInf, stepStkInf, stepState, stepDocValue,
                          applyActionInf, Option.bind_some] at h
                        have hks : ks' = [] := (driveInf_docDone_eq [] ks' h).1
                        subst hks
                        exact ⟨[], by simp, Run.atom (out := .docDone) (tl := [])
                          (k := .null) (rest := []) (by decide), by rfl⟩
                    | boolTrue =>
                        simp only [driveInf, stepStkInf, stepState, stepDocValue,
                          applyActionInf, Option.bind_some] at h
                        have hks : ks' = [] := (driveInf_docDone_eq [] ks' h).1
                        subst hks
                        exact ⟨[], by simp, Run.atom (out := .docDone) (tl := [])
                          (k := .boolTrue) (rest := []) (by decide), by rfl⟩
                    | boolFalse =>
                        simp only [driveInf, stepStkInf, stepState, stepDocValue,
                          applyActionInf, Option.bind_some] at h
                        have hks : ks' = [] := (driveInf_docDone_eq [] ks' h).1
                        subst hks
                        exact ⟨[], by simp, Run.atom (out := .docDone) (tl := [])
                          (k := .boolFalse) (rest := []) (by decide), by rfl⟩
                    | number =>
                        simp only [driveInf, stepStkInf, stepState, stepDocValue,
                          applyActionInf, Option.bind_some] at h
                        have hks : ks' = [] := (driveInf_docDone_eq [] ks' h).1
                        subst hks
                        exact ⟨[], by simp, Run.atom (out := .docDone) (tl := [])
                          (k := .number) (rest := []) (by decide), by rfl⟩
                    | string =>
                        simp only [driveInf, stepStkInf, stepState, stepDocValue,
                          applyActionInf, Option.bind_some] at h
                        have hks : ks' = [] := (driveInf_docDone_eq [] ks' h).1
                        subst hks
                        exact ⟨[], by simp, Run.atom (out := .docDone) (tl := [])
                          (k := .string) (rest := []) (by decide), by rfl⟩
                    | openBracket =>
                        simp only [driveInf, stepStkInf, stepState, stepDocValue,
                          applyActionInf, Option.bind_some] at h
                        have hdec : DecC .arrFirst .docDone [] ks' :=
                          ih ks'.length (by omega) ks' (Nat.le_refl _)
                            [.arrFirst, .docDone]
                            (GoodStk_pair_docDone (by decide) (by decide)) h
                        rcases hdec with ⟨r, hr, hks, hd⟩ | ⟨r, hr, hrun, hd⟩
                        · refine ⟨r, ?_, ?_, hd⟩
                          · rw [hks]; simp only [List.length_cons]; omega
                          · rw [hks]; exact Run.emptyArr
                        · exact ⟨r, by simp only [List.length_cons]; omega, Run.arr hrun, hd⟩
                    | openBrace =>
                        simp only [driveInf, stepStkInf, stepState, stepDocValue,
                          applyActionInf, Option.bind_some] at h
                        have hdec : DecC .objFirst .docDone [] ks' :=
                          ih ks'.length (by omega) ks' (Nat.le_refl _)
                            [.objFirst, .docDone]
                            (GoodStk_pair_docDone (by decide) (by decide)) h
                        rcases hdec with ⟨r, hr, hks, hd⟩ | ⟨r, hr, hrun, hd⟩
                        · refine ⟨r, ?_, ?_, hd⟩
                          · rw [hks]; simp only [List.length_cons]; omega
                          · rw [hks]; exact Run.emptyObj
                        · exact ⟨r, by simp only [List.length_cons]; omega, Run.obj hrun, hd⟩
                    | closeBracket =>
                        simp [driveInf, stepStkInf, stepState, stepDocValue] at h
                    | closeBrace =>
                        simp [driveInf, stepStkInf, stepState, stepDocValue] at h
                    | comma =>
                        simp [driveInf, stepStkInf, stepState, stepDocValue] at h
                    | colon =>
                        simp [driveInf, stepStkInf, stepState, stepDocValue] at h
                  · -- docDone
                    simp [driveInf, stepStkInf, stepState, stepDocDone] at h
              | cons out tl =>
                  have hkl : (k :: ks').length = ks'.length + 1 := by simp
                  obtain ⟨hb, hs1, hs2, hnd⟩ := hgood
                  -- the two recursion helpers used by the container states
                  have hdecArrAfter : ∀ (r : List Json.Kind), r.length ≤ ks'.length →
                      driveInf (.arrAfter :: out :: tl) r = some [.docDone] →
                      DecC .arrAfter out tl r := by
                    intro r hr hd
                    exact ih r.length (by omega) r (Nat.le_refl _) (.arrAfter :: out :: tl)
                      (GoodStk_replace hb hnd (by decide) (by decide)) hd
                  have hnextArr : ∀ (r2 : List Json.Kind), r2.length ≤ ks'.length →
                      driveInf (.arrNext :: out :: tl) r2 = some [.docDone] →
                      ∃ r3, r3.length ≤ r2.length ∧ Run .arr out tl r2 r3 ∧
                        driveInf (out :: tl) r3 = some [.docDone] := by
                    intro r2 hr hd
                    exact ih r2.length (by omega) r2 (Nat.le_refl _) (.arrNext :: out :: tl)
                      (GoodStk_replace hb hnd (by decide) (by decide)) hd
                  have hdecObjAfter : ∀ (r : List Json.Kind), r.length ≤ ks'.length →
                      driveInf (.objAfter :: out :: tl) r = some [.docDone] →
                      DecC .objAfter out tl r := by
                    intro r hr hd
                    exact ih r.length (by omega) r (Nat.le_refl _) (.objAfter :: out :: tl)
                      (GoodStk_replace hb hnd (by decide) (by decide)) hd
                  have hnextObj : ∀ (r2 : List Json.Kind), r2.length ≤ ks'.length →
                      driveInf (.objNext :: out :: tl) r2 = some [.docDone] →
                      ∃ r3, r3.length ≤ r2.length ∧ Run .obj out tl r2 r3 ∧
                        driveInf (out :: tl) r3 = some [.docDone] := by
                    intro r2 hr hd
                    exact ih r2.length (by omega) r2 (Nat.le_refl _) (.objNext :: out :: tl)
                      (GoodStk_replace hb hnd (by decide) (by decide)) hd
                  cases s with
                  | docValue => exact absurd rfl hs1
                  | docDone => exact absurd rfl hs2
                  | arrFirst =>
                      cases k with
                      | null =>
                          simp only [driveInf, stepStkInf, stepState, stepArrFirst,
                            applyActionInf, Option.bind_some] at h
                          exact decC_arrFirst_atom (by decide)
                            (hdecArrAfter ks' (Nat.le_refl _) h) hnextArr
                      | boolTrue =>
                          simp only [driveInf, stepStkInf, stepState, stepArrFirst,
                            applyActionInf, Option.bind_some] at h
                          exact decC_arrFirst_atom (by decide)
                            (hdecArrAfter ks' (Nat.le_refl _) h) hnextArr
                      | boolFalse =>
                          simp only [driveInf, stepStkInf, stepState, stepArrFirst,
                            applyActionInf, Option.bind_some] at h
                          exact decC_arrFirst_atom (by decide)
                            (hdecArrAfter ks' (Nat.le_refl _) h) hnextArr
                      | number =>
                          simp only [driveInf, stepStkInf, stepState, stepArrFirst,
                            applyActionInf, Option.bind_some] at h
                          exact decC_arrFirst_atom (by decide)
                            (hdecArrAfter ks' (Nat.le_refl _) h) hnextArr
                      | string =>
                          simp only [driveInf, stepStkInf, stepState, stepArrFirst,
                            applyActionInf, Option.bind_some] at h
                          exact decC_arrFirst_atom (by decide)
                            (hdecArrAfter ks' (Nat.le_refl _) h) hnextArr
                      | openBracket =>
                          simp only [driveInf, stepStkInf, stepState, stepArrFirst,
                            applyActionInf, Option.bind_some] at h
                          have hdec1 : DecC .arrFirst .arrAfter (out :: tl) ks' :=
                            ih ks'.length (by omega) ks' (Nat.le_refl _)
                              (.arrFirst :: .arrAfter :: out :: tl)
                              (GoodStk_push hb hnd (by decide) (by decide)
                                (by decide) (by decide)) h
                          rcases hdec1 with ⟨r, hr, hks, hd⟩ | ⟨r, hr, hrun, hd⟩
                          · have hkr : r.length ≤ ks'.length := by rw [hks]; simp
                            have hdec2 : DecC .arrAfter out tl r := hdecArrAfter r (by omega) hd
                            have hv : Run .val .arrAfter (out :: tl)
                                (.openBracket :: .closeBracket :: r) r := Run.emptyArr
                            have hres := arr_run_of_val hv (by simp only [List.length_cons]; omega)
                              hdec2 (by intro r2 hr2 hd2; exact hnextArr r2 (by omega) hd2)
                            rw [hks]
                            exact Or.inr hres
                          · have hdec2 : DecC .arrAfter out tl r := hdecArrAfter r (by omega) hd
                            have hv : Run .val .arrAfter (out :: tl) (.openBracket :: ks') r :=
                              Run.arr hrun
                            exact Or.inr (arr_run_of_val hv (by simp only [List.length_cons]; omega)
                              hdec2 (by intro r2 hr2 hd2; exact hnextArr r2 (by omega) hd2))
                      | openBrace =>
                          simp only [driveInf, stepStkInf, stepState, stepArrFirst,
                            applyActionInf, Option.bind_some] at h
                          have hdec1 : DecC .objFirst .arrAfter (out :: tl) ks' :=
                            ih ks'.length (by omega) ks' (Nat.le_refl _)
                              (.objFirst :: .arrAfter :: out :: tl)
                              (GoodStk_push hb hnd (by decide) (by decide)
                                (by decide) (by decide)) h
                          rcases hdec1 with ⟨r, hr, hks, hd⟩ | ⟨r, hr, hrun, hd⟩
                          · have hkr : r.length ≤ ks'.length := by rw [hks]; simp
                            have hdec2 : DecC .arrAfter out tl r := hdecArrAfter r (by omega) hd
                            have hv : Run .val .arrAfter (out :: tl)
                                (.openBrace :: .closeBrace :: r) r := Run.emptyObj
                            have hres := arr_run_of_val hv (by simp only [List.length_cons]; omega)
                              hdec2 (by intro r2 hr2 hd2; exact hnextArr r2 (by omega) hd2)
                            rw [hks]
                            exact Or.inr hres
                          · have hdec2 : DecC .arrAfter out tl r := hdecArrAfter r (by omega) hd
                            have hv : Run .val .arrAfter (out :: tl) (.openBrace :: ks') r :=
                              Run.obj hrun
                            exact Or.inr (arr_run_of_val hv (by simp only [List.length_cons]; omega)
                              hdec2 (by intro r2 hr2 hd2; exact hnextArr r2 (by omega) hd2))
                      | closeBracket =>
                          simp only [driveInf, stepStkInf, stepState, stepArrFirst,
                            applyActionInf, Option.bind_some] at h
                          exact Or.inl ⟨ks', by simp [hkl], rfl, h⟩
                      | closeBrace =>
                          simp [driveInf, stepStkInf, stepState, stepArrFirst] at h
                      | comma =>
                          simp [driveInf, stepStkInf, stepState, stepArrFirst] at h
                      | colon =>
                          simp [driveInf, stepStkInf, stepState, stepArrFirst] at h
                  | arrNext =>
                      cases k with
                      | null =>
                          simp only [driveInf, stepStkInf, stepState, stepArrNext,
                            applyActionInf, Option.bind_some] at h
                          exact decC_arrNext_atom (by decide)
                            (hdecArrAfter ks' (Nat.le_refl _) h) hnextArr
                      | boolTrue =>
                          simp only [driveInf, stepStkInf, stepState, stepArrNext,
                            applyActionInf, Option.bind_some] at h
                          exact decC_arrNext_atom (by decide)
                            (hdecArrAfter ks' (Nat.le_refl _) h) hnextArr
                      | boolFalse =>
                          simp only [driveInf, stepStkInf, stepState, stepArrNext,
                            applyActionInf, Option.bind_some] at h
                          exact decC_arrNext_atom (by decide)
                            (hdecArrAfter ks' (Nat.le_refl _) h) hnextArr
                      | number =>
                          simp only [driveInf, stepStkInf, stepState, stepArrNext,
                            applyActionInf, Option.bind_some] at h
                          exact decC_arrNext_atom (by decide)
                            (hdecArrAfter ks' (Nat.le_refl _) h) hnextArr
                      | string =>
                          simp only [driveInf, stepStkInf, stepState, stepArrNext,
                            applyActionInf, Option.bind_some] at h
                          exact decC_arrNext_atom (by decide)
                            (hdecArrAfter ks' (Nat.le_refl _) h) hnextArr
                      | openBracket =>
                          simp only [driveInf, stepStkInf, stepState, stepArrNext,
                            applyActionInf, Option.bind_some] at h
                          have hdec1 : DecC .arrFirst .arrAfter (out :: tl) ks' :=
                            ih ks'.length (by omega) ks' (Nat.le_refl _)
                              (.arrFirst :: .arrAfter :: out :: tl)
                              (GoodStk_push hb hnd (by decide) (by decide)
                                (by decide) (by decide)) h
                          rcases hdec1 with ⟨r, hr, hks, hd⟩ | ⟨r, hr, hrun, hd⟩
                          · have hkr : r.length ≤ ks'.length := by rw [hks]; simp
                            have hdec2 : DecC .arrAfter out tl r := hdecArrAfter r (by omega) hd
                            have hv : Run .val .arrAfter (out :: tl)
                                (.openBracket :: .closeBracket :: r) r := Run.emptyArr
                            have hres := arr_run_of_val hv (by simp only [List.length_cons]; omega)
                              hdec2 (by intro r2 hr2 hd2; exact hnextArr r2 (by omega) hd2)
                            rw [hks]
                            exact hres
                          · have hdec2 : DecC .arrAfter out tl r := hdecArrAfter r (by omega) hd
                            have hv : Run .val .arrAfter (out :: tl) (.openBracket :: ks') r :=
                              Run.arr hrun
                            exact arr_run_of_val hv (by simp only [List.length_cons]; omega)
                              hdec2 (by intro r2 hr2 hd2; exact hnextArr r2 (by omega) hd2)
                      | openBrace =>
                          simp only [driveInf, stepStkInf, stepState, stepArrNext,
                            applyActionInf, Option.bind_some] at h
                          have hdec1 : DecC .objFirst .arrAfter (out :: tl) ks' :=
                            ih ks'.length (by omega) ks' (Nat.le_refl _)
                              (.objFirst :: .arrAfter :: out :: tl)
                              (GoodStk_push hb hnd (by decide) (by decide)
                                (by decide) (by decide)) h
                          rcases hdec1 with ⟨r, hr, hks, hd⟩ | ⟨r, hr, hrun, hd⟩
                          · have hkr : r.length ≤ ks'.length := by rw [hks]; simp
                            have hdec2 : DecC .arrAfter out tl r := hdecArrAfter r (by omega) hd
                            have hv : Run .val .arrAfter (out :: tl)
                                (.openBrace :: .closeBrace :: r) r := Run.emptyObj
                            have hres := arr_run_of_val hv (by simp only [List.length_cons]; omega)
                              hdec2 (by intro r2 hr2 hd2; exact hnextArr r2 (by omega) hd2)
                            rw [hks]
                            exact hres
                          · have hdec2 : DecC .arrAfter out tl r := hdecArrAfter r (by omega) hd
                            have hv : Run .val .arrAfter (out :: tl) (.openBrace :: ks') r :=
                              Run.obj hrun
                            exact arr_run_of_val hv (by simp only [List.length_cons]; omega)
                              hdec2 (by intro r2 hr2 hd2; exact hnextArr r2 (by omega) hd2)
                      | closeBracket =>
                          simp [driveInf, stepStkInf, stepState, stepArrNext] at h
                      | closeBrace =>
                          simp [driveInf, stepStkInf, stepState, stepArrNext] at h
                      | comma =>
                          simp [driveInf, stepStkInf, stepState, stepArrNext] at h
                      | colon =>
                          simp [driveInf, stepStkInf, stepState, stepArrNext] at h
                  | arrAfter =>
                      cases k with
                      | comma =>
                          simp only [driveInf, stepStkInf, stepState, stepArrAfter,
                            applyActionInf, Option.bind_some] at h
                          exact Or.inl ⟨ks', by simp [hkl], rfl, h⟩
                      | closeBracket =>
                          simp only [driveInf, stepStkInf, stepState, stepArrAfter,
                            applyActionInf, Option.bind_some] at h
                          exact Or.inr ⟨ks', by simp [hkl], rfl, h⟩
                      | _ =>
                          simp [driveInf, stepStkInf, stepState, stepArrAfter] at h
                  | objFirst =>
                      cases k with
                      | closeBrace =>
                          simp only [driveInf, stepStkInf, stepState, stepObjFirst,
                            applyActionInf, Option.bind_some] at h
                          exact Or.inl ⟨ks', by simp [hkl], rfl, h⟩
                      | string =>
                          simp only [driveInf, stepStkInf, stepState, stepObjFirst,
                            applyActionInf, Option.bind_some] at h
                          have hdec1 : DecC .objColon out tl ks' :=
                            ih ks'.length (by omega) ks' (Nat.le_refl _)
                              (.objColon :: out :: tl)
                              (GoodStk_replace hb hnd (by decide) (by decide)) h
                          rcases hdec1 with ⟨r, hr, hks, hd⟩
                          have hkr : r.length ≤ ks'.length := by rw [hks]; simp
                          have hdec2 : DecC .objValue out tl r :=
                            ih r.length (by omega) r (Nat.le_refl _)
                              (.objValue :: out :: tl)
                              (GoodStk_replace hb hnd (by decide) (by decide)) hd
                          rcases hdec2 with ⟨rest, hrest, hval, hdo⟩
                          have hdec3 : DecC .objAfter out tl rest :=
                            hdecObjAfter rest (by omega) hdo
                          have hres := obj_run_of_mem
                            (hm := Run.memMk hval) (by simp only [List.length_cons]; omega)
                            hdec3
                            (by
                              intro r2 hr2 hd2
                              exact hnextObj r2 (by omega) hd2)
                          rw [hks]
                          exact Or.inr hres
                      | _ =>
                          simp [driveInf, stepStkInf, stepState, stepObjFirst] at h
                  | objNext =>
                      cases k with
                      | string =>
                          simp only [driveInf, stepStkInf, stepState, stepObjNext,
                            applyActionInf, Option.bind_some] at h
                          have hdec1 : DecC .objColon out tl ks' :=
                            ih ks'.length (by omega) ks' (Nat.le_refl _)
                              (.objColon :: out :: tl)
                              (GoodStk_replace hb hnd (by decide) (by decide)) h
                          rcases hdec1 with ⟨r, hr, hks, hd⟩
                          have hkr : r.length ≤ ks'.length := by rw [hks]; simp
                          have hdec2 : DecC .objValue out tl r :=
                            ih r.length (by omega) r (Nat.le_refl _)
                              (.objValue :: out :: tl)
                              (GoodStk_replace hb hnd (by decide) (by decide)) hd
                          rcases hdec2 with ⟨rest, hrest, hval, hdo⟩
                          have hdec3 : DecC .objAfter out tl rest :=
                            hdecObjAfter rest (by omega) hdo
                          have hres := obj_run_of_mem
                            (hm := Run.memMk hval) (by simp only [List.length_cons]; omega)
                            hdec3
                            (by
                              intro r2 hr2 hd2
                              exact hnextObj r2 (by omega) hd2)
                          rw [hks]
                          exact hres
                      | _ =>
                          simp [driveInf, stepStkInf, stepState, stepObjNext] at h
                  | objColon =>
                      cases k with
                      | colon =>
                          simp only [driveInf, stepStkInf, stepState, stepObjColon,
                            applyActionInf, Option.bind_some] at h
                          exact ⟨ks', by simp [hkl], rfl, h⟩
                      | _ =>
                          simp [driveInf, stepStkInf, stepState, stepObjColon] at h
                  | objValue =>
                      cases k with
                      | null =>
                          simp only [driveInf, stepStkInf, stepState, stepObjValue,
                            applyActionInf, Option.bind_some] at h
                          exact decC_objValue_atom (by decide) h
                      | boolTrue =>
                          simp only [driveInf, stepStkInf, stepState, stepObjValue,
                            applyActionInf, Option.bind_some] at h
                          exact decC_objValue_atom (by decide) h
                      | boolFalse =>
                          simp only [driveInf, stepStkInf, stepState, stepObjValue,
                            applyActionInf, Option.bind_some] at h
                          exact decC_objValue_atom (by decide) h
                      | number =>
                          simp only [driveInf, stepStkInf, stepState, stepObjValue,
                            applyActionInf, Option.bind_some] at h
                          exact decC_objValue_atom (by decide) h
                      | string =>
                          simp only [driveInf, stepStkInf, stepState, stepObjValue,
                            applyActionInf, Option.bind_some] at h
                          exact decC_objValue_atom (by decide) h
                      | openBracket =>
                          simp only [driveInf, stepStkInf, stepState, stepObjValue,
                            applyActionInf, Option.bind_some] at h
                          have hdec1 : DecC .arrFirst .objAfter (out :: tl) ks' :=
                            ih ks'.length (by omega) ks' (Nat.le_refl _)
                              (.arrFirst :: .objAfter :: out :: tl)
                              (GoodStk_push hb hnd (by decide) (by decide)
                                (by decide) (by decide)) h
                          exact decC_objValue_array hdec1
                      | openBrace =>
                          simp only [driveInf, stepStkInf, stepState, stepObjValue,
                            applyActionInf, Option.bind_some] at h
                          have hdec1 : DecC .objFirst .objAfter (out :: tl) ks' :=
                            ih ks'.length (by omega) ks' (Nat.le_refl _)
                              (.objFirst :: .objAfter :: out :: tl)
                              (GoodStk_push hb hnd (by decide) (by decide)
                                (by decide) (by decide)) h
                          exact decC_objValue_object hdec1
                      | _ =>
                          simp [driveInf, stepStkInf, stepState, stepObjValue] at h
                  | objAfter =>
                      cases k with
                      | comma =>
                          simp only [driveInf, stepStkInf, stepState, stepObjAfter,
                            applyActionInf, Option.bind_some] at h
                          exact Or.inl ⟨ks', by simp [hkl], rfl, h⟩
                      | closeBrace =>
                          simp only [driveInf, stepStkInf, stepState, stepObjAfter,
                            applyActionInf, Option.bind_some] at h
                          exact Or.inr ⟨ks', by simp [hkl], rfl, h⟩
                      | _ =>
                          simp [driveInf, stepStkInf, stepState, stepObjAfter] at h
  exact key ks.length ks (Nat.le_refl _) stk hgood h

theorem drive_accept_iff (cap : Nat) (hcap : 1 ≤ cap) (ks : List Json.Kind) :
    (drive cap [.docValue] ks = some [.docDone]) ↔
      StructValid ks ∧ depth ks < cap := by
  constructor
  · intro hd
    have hinf : driveInf [.docValue] ks = some [.docDone] :=
      drive_to_inf cap [.docValue] ks hd
    have hdec : DecTop .docValue [] ks := by
      have hstk := driveInf_decStk [.docValue] ks (GoodStk_single (Or.inl rfl)) hinf
      simpa [DecStk] using hstk
    rcases hdec with ⟨rem, hrem, hrun, hdr⟩
    have hremnil : rem = [] := (driveInf_docDone_eq [] rem hdr).1
    subst hremnil
    exact ⟨Run_gram hrun, drive_depth_lt_cap cap hcap ks [.docDone] hd⟩
  · rintro ⟨hvalid, hdepth⟩
    have hrun : Run .val .docDone [] ks [] := Val_to_Run hvalid .docDone []
    have hspec := Run_run hrun .docValue rfl trivial
    have hbase : driveInf [.docDone] [] = some [.docDone] := rfl
    have hinf : driveInf [.docValue] ks = some [.docDone] := by
      rw [hspec]; exact hbase
    refine inf_to_drive cap [.docValue] ks ?_ hinf
    have hbnd := runMaxInf_bound 1 0 [.docValue] ks (by simp)
    have hd' : depthAux 0 0 ks < cap := hdepth
    omega

/-! ## The C body -/

/-- `tok[k]`, the packed record word of the current token. -/
def tokLoad : Expr :=
  .deref (.addrOf (.index (.var "tok" (.ptr .u64)) (.var "k" .u64) .u64)) .u64

/-- `stack[i]`, a caller stack cell. -/
def stackCell (i : Expr) : Expr :=
  .deref (.addrOf (.index (.var "stack" (.ptr .u64)) i .u64)) .u64

/-- `stack[sp-1]`, the top state code. -/
def stackTopLoad : Expr :=
  stackCell (.arith .sub (.var "sp" .u64) (.const (.int 1) .u64) .u64)

/-- `stack[0]`, the bottom frame's state code. -/
def stackBottomLoad : Expr := stackCell (.const (.int 0) .u64)

/-- The loop condition `k < n && status == 0`. -/
def grammarLoopCond : Expr :=
  .andThen (.cmp .lt (.var "k" .u64) (.var "n" .u64))
    (.cmp .eq (.var "status" .u64) (.const (.int 0) .u64))

/-- The setup `k = 0; sp = 1; outn = 0; status = 0; stack[0] = 0`. -/
def grammarSetup : Stmt :=
  .seq (.assign (.local "k") (.const (.int 0) .u64))
    (.seq (.assign (.local "sp") (.const (.int 1) .u64))
      (.seq (.assign (.local "outn") (.const (.int 0) .u64))
        (.seq (.assign (.local "status") (.const (.int 0) .u64))
          (.assign (.index (.var "stack" (.ptr .u64)) (.const (.int 0) .u64) .u64)
            (.const (.int 0) .u64)))))

/-- The four-way action dispatch. Action 1 replaces the top, action 2 pushes
under the cap check (writing the parent's new state and the child, or setting
`status = 2` when full), action 3 pops, and the refusal action `0` sets
`status = 1`. -/
def grammarDispatch : Stmt :=
  .ite (.cmp .eq (.var "act" .u64) (.const (.int 1) .u64))
    (.assign (.index (.var "stack" (.ptr .u64))
        (.arith .sub (.var "sp" .u64) (.const (.int 1) .u64) .u64) .u64)
      (.var "newst" .u64))
    (.ite (.cmp .eq (.var "act" .u64) (.const (.int 2) .u64))
      (.ite (.cmp .lt (.var "sp" .u64) (.var "cap" .u64))
        (.seq (.assign (.index (.var "stack" (.ptr .u64))
            (.arith .sub (.var "sp" .u64) (.const (.int 1) .u64) .u64) .u64)
          (.var "newst" .u64))
          (.seq (.assign (.index (.var "stack" (.ptr .u64)) (.var "sp" .u64) .u64)
              (.var "child" .u64))
            (.assign (.local "sp")
              (.arith .add (.var "sp" .u64) (.const (.int 1) .u64) .u64))))
        (.assign (.local "status") (.const (.int 2) .u64)))
      (.ite (.cmp .eq (.var "act" .u64) (.const (.int 3) .u64))
        (.assign (.local "sp")
          (.arith .sub (.var "sp" .u64) (.const (.int 1) .u64) .u64))
        (.assign (.local "status") (.const (.int 1) .u64))))

/-- Emit the current record when the run is still live and the token is
structural: `if status == 0 && tag < 6 { out[outn] = rec; outn++ }`. -/
def grammarEmit : Stmt :=
  .ite (.andThen (.cmp .eq (.var "status" .u64) (.const (.int 0) .u64))
        (.cmp .lt (.var "tag" .u64) (.const (.int 6) .u64)))
    (.seq (.assign (.index (.var "out" (.ptr .u64)) (.var "outn" .u64) .u64)
        (.var "rec" .u64))
      (.assign (.local "outn")
        (.arith .add (.var "outn" .u64) (.const (.int 1) .u64) .u64)))
    .skip

/-- One loop iteration: read the token and the top state, consult the kernel,
unpack the action, dispatch it, emit the record, and advance. -/
def grammarLoopBody : Stmt :=
  .seq (.assign (.local "rec") tokLoad)
    (.seq (.assign (.local "st") stackTopLoad)
      (.seq (.assign (.local "tag")
          (.arith .mod (.var "rec" .u64) (.const (.int 16) .u64) .u64))
        (.seq (.extern grammarStepVerified
            [(.var "st" .u64), (.var "tag" .u64)] (some "res"))
          (.seq (.assign (.local "act")
              (.arith .mod (.var "res" .u64) (.const (.int 4) .u64) .u64))
            (.seq (.assign (.local "newst")
                (.arith .mod
                  (.arith .div (.var "res" .u64) (.const (.int 4) .u64) .u64)
                  (.const (.int 16) .u64) .u64))
              (.seq (.assign (.local "child")
                  (.arith .div (.var "res" .u64) (.const (.int 64) .u64) .u64))
                (.seq grammarDispatch
                  (.seq grammarEmit
                    (.assign (.local "k")
                      (.arith .add (.var "k" .u64) (.const (.int 1) .u64) .u64))))))))))

/-- The exit test: a live, single-frame run over `docDone` returns the count;
anything else returns the sentinel `2^64 - 1`. -/
def grammarExitStmt : Stmt :=
  .ite (.andThen
        (.andThen (.cmp .eq (.var "status" .u64) (.const (.int 0) .u64))
          (.cmp .eq (.var "sp" .u64) (.const (.int 1) .u64)))
        (.cmp .eq stackBottomLoad (.const (.int 1) .u64)))
    (.ret (some (.var "outn" .u64)))
    (.ret (some (.const (.int ((2 ^ 64 - 1 : Nat) : Int)) .u64)))

/-- The continuation after the loop: run the exit test, then stop. -/
def grammarK : Cont := .seq grammarExitStmt .stop

/-- `uint64_t grammar(uint64_t *tok, size_t n, uint64_t *stack, size_t cap,
uint64_t *out)`. -/
def grammarFunc : Func where
  name := "grammar"
  params :=
    [{ name := "tok", ty := .ptr .u64 },
     { name := "n", ty := .u64 },
     { name := "stack", ty := .ptr .u64 },
     { name := "cap", ty := .u64 },
     { name := "out", ty := .ptr .u64 }]
  ret := .u64
  body := .seq grammarSetup (.seq (.while grammarLoopCond grammarLoopBody) grammarExitStmt)

/-! ## The outcome postcondition -/

/-- The two-branch outcome: either the structure is valid within the cap and
the retained structural records are in `out`, or it is not and the result is
the sentinel; either way only the two caller buffers changed. -/
def grammarOutcomePost (bt : Block) (ot : Offset) (bs : Block) (os : Offset)
    (bo : Block) (oo : Offset) (cap n : Nat) (toks : List Json.Token)
    (m₀ : Mem) (o : Outcome) : Prop :=
  ∃ (v : Val) (m : Mem), o = .ret v m ∧
    ((StructValid (tapeKinds toks) ∧ depth (tapeKinds toks) < cap ∧
        v = .int ((structTokens toks).length : Int) ∧
        (∀ (j : Nat) (tk : Json.Token), j < (structTokens toks).length →
          (structTokens toks).get? j = some tk →
          m.load .u64 bo (oo + 8 * j) = .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int))))
     ∨ (¬ (StructValid (tapeKinds toks) ∧ depth (tapeKinds toks) < cap) ∧
        v = .int ((2 ^ 64 - 1 : Nat) : Int))) ∧
    (∀ (b' : Block) (j : Offset), b' ≠ bs → b' ≠ bo → m.cell? b' j = m₀.cell? b' j)

/-! ## Loop invariant and one-iteration refinement -/

/-- The call's memory shape, fixed across the loop: the tape cells still decode to
`toks`, the stack and out blocks keep the extent and write permission the pre granted,
and nothing outside those two blocks has changed from `m₀`. -/
def grammarFootprint (bt : Block) (ot : Offset) (bs : Block) (os : Offset)
    (bo : Block) (oo : Offset) (cap n : Nat) (toks : List Json.Token) (m₀ : Mem)
    (m : Mem) : Prop :=
  toks.length = n ∧ n < 2 ^ 30 ∧ cap < 2 ^ 64 ∧
  os % 8 = 0 ∧ oo % 8 = 0 ∧
  bt ≠ bs ∧ bt ≠ bo ∧ bs ≠ bo ∧
  (∀ (j : Nat), j < n → ∃ tk : Json.Token,
    toks.get? j = some tk ∧ tk.start < 2 ^ 30 ∧ tk.stop < 2 ^ 30 ∧
    m.load .u64 bt (ot + 8 * j) =
      .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int))) ∧
  (∃ blk : Alloc, m.blocks bs = some blk ∧ os + 8 * cap ≤ blk.size ∧
    blk.canWrite os (8 * cap) = true) ∧
  (∃ blk : Alloc, m.blocks bo = some blk ∧ oo + 8 * n ≤ blk.size ∧
    blk.canWrite oo (8 * n) = true) ∧
  (∀ (b' : Block) (j : Offset), b' ≠ bs → b' ≠ bo → m.cell? b' j = m₀.cell? b' j)

/-- The stack invariant at the loop head: the locals, the memory footprint, the
drive-prefix correspondence, the emitted prefix, and the stack cells as state codes. -/
def grammarInv (bt : Block) (ot : Offset) (bs : Block) (os : Offset)
    (bo : Block) (oo : Offset) (cap n : Nat) (toks : List Json.Token) (m₀ : Mem) :
    Env → Mem → Prop :=
  fun env m =>
    grammarFootprint bt ot bs os bo oo cap n toks m₀ m ∧
    ∃ (k sp outn status : Nat) (stk : List GState),
      env "k" = some (.int (k : Int)) ∧
      env "n" = some (.int (n : Int)) ∧
      env "sp" = some (.int (sp : Int)) ∧
      env "cap" = some (.int (cap : Int)) ∧
      env "outn" = some (.int (outn : Int)) ∧
      env "status" = some (.int (status : Int)) ∧
      env "tok" = some (.ptr bt ot) ∧
      env "stack" = some (.ptr bs os) ∧
      env "out" = some (.ptr bo oo) ∧
      k ≤ n ∧ 1 ≤ sp ∧ stk.length = sp ∧ sp ≤ cap ∧
      (status = 0 ∨ status = 1 ∨ status = 2) ∧
      (status = 0 ↔ drive cap [.docValue] (tapeKinds (toks.take k)) = some stk) ∧
      (status ≠ 0 → drive cap [.docValue] (tapeKinds (toks.take k)) = none) ∧
      outn = (structTokens (toks.take k)).length ∧
      (∀ (j : Nat) (s : GState), j < sp → stk.get? j = some s →
        m.load .u64 bs (os + 8 * (sp - 1 - j)) = .ok (.int (stateCode s : Int))) ∧
      (∀ (j : Nat) (tk : Json.Token), j < outn →
        (structTokens (toks.take k)).get? j = some tk →
        m.load .u64 bo (oo + 8 * j) =
          .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)))

def grammarVariant (env : Env) (m : Mem) : Nat :=
  match env "n", env "k" with
  | some (.int n), some (.int k) => n.toNat - k.toNat
  | _, _ => 0

def grammarSetupEnv (bt bs bo : Block) (ot os oo : Offset) (n cap : Nat) : Env :=
  ((((bindArgs grammarFunc.params
      [.ptr bt ot, .int (n : Int), .ptr bs os, .int (cap : Int), .ptr bo oo]).update
        "k" (.int 0)).update "sp" (.int 1)).update "outn" (.int 0)).update "status" (.int 0)

def grammarLoopK : Cont := .loop grammarLoopCond grammarLoopBody grammarK

/-! ### Setup witnesses and stored-word lemmas -/

theorem storedU64_blocks_other {m : Mem} {blk : Alloc} {b b' : Block} {o : Offset} {w : Int}
    (hne : b' ≠ b) : (storedU64 m blk b o w).blocks b' = m.blocks b' := by
  simp [storedU64, hne]

theorem storedU64_load_other {m : Mem} {blk : Alloc} {b b' : Block} {o o' : Offset}
    {w : Int} (c : Chunk) (hne : b' ≠ b) :
    (storedU64 m blk b o w).load c b' o' = m.load c b' o' := by
  simp [Mem.load, storedU64, hne]

theorem Alloc.canWrite_writeRange (blk : Alloc) (off : Nat) (vals : List MemVal)
    (o len : Nat) : (blk.writeRange off vals).canWrite o len = blk.canWrite o len := rfl

/-! ### Memory access facts for the loop body -/

/-- A successful load names a live block whose extent covers the access. -/
theorem load_block_bounds {m : Mem} {c : Chunk} {b : Block} {o : Offset} {v : Val}
    (h : m.load c b o = .ok v) :
    ∃ blk : Alloc, m.blocks b = some blk ∧ o + c.size ≤ blk.size := by
  cases hb : m.blocks b with
  | none =>
      have h' : m.load c b o = .error .invalidPointer := by simp [Mem.load, hb]
      rw [h'] at h
      exact absurd h (by simp)
  | some blk =>
      refine ⟨blk, rfl, ?_⟩
      by_cases hgt : o + c.size > blk.size
      · have h' : m.load c b o = .error .outOfBounds := by simp [Mem.load, hb, hgt]
        rw [h'] at h
        exact absurd h (by simp)
      · exact Nat.not_lt.mp hgt

theorem load_u64_bounds {m : Mem} {b : Block} {o : Offset} {v : Val}
    (h : m.load .u64 b o = .ok v) :
    ∃ blk : Alloc, m.blocks b = some blk ∧ o + 8 ≤ blk.size := by
  obtain ⟨blk, hb, hs⟩ := load_block_bounds h
  exact ⟨blk, hb, by simpa using hs⟩

/-- A successful load is aligned for its chunk. -/
theorem load_aligned {m : Mem} {c : Chunk} {b : Block} {o : Offset} {v : Val}
    (h : m.load c b o = .ok v) : o % c.align = 0 := by
  cases hb : m.blocks b with
  | none =>
      have h' : m.load c b o = .error .invalidPointer := by simp [Mem.load, hb]
      rw [h'] at h
      exact absurd h (by simp)
  | some blk =>
      by_cases hne : o % c.align = 0
      · exact hne
      · by_cases hgt : o + c.size > blk.size
        · have h' : m.load c b o = .error .outOfBounds := by simp [Mem.load, hb, hgt]
          rw [h'] at h
          exact absurd h (by simp)
        · have h' : m.load c b o = .error .misaligned := by simp [Mem.load, hb, hgt, hne]
          rw [h'] at h
          exact absurd h (by simp)

theorem load_u64_aligned {m : Mem} {b : Block} {o : Offset} {v : Val}
    (h : m.load .u64 b o = .ok v) : o % 8 = 0 := by
  have := load_aligned h
  simpa using this

theorem Alloc.canWrite_get {blk : Alloc} {o len i : Nat} (h : blk.canWrite o len = true)
    (hi : i < len) : blk.writable (o + i) = true := by
  unfold Alloc.canWrite at h
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

theorem Alloc.canWrite_mono {blk : Alloc} {o len o' len' : Nat}
    (h : blk.canWrite o len = true) (ho : o ≤ o') (hle : o' + len' ≤ o + len) :
    blk.canWrite o' len' = true := by
  unfold Alloc.canWrite at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro i hi
  have hi' : i < len' := List.mem_range.mp hi
  have hmem : o' + i - o < len := by omega
  have := h (o' + i - o) (List.mem_range.mpr hmem)
  rwa [show o + (o' + i - o) = o' + i by omega] at this

theorem storedU64_blocks_same {m : Mem} {blk : Alloc} {b : Block} {o : Offset} {w : Int} :
    (storedU64 m blk b o w).blocks b = some (blk.writeRange o (Chunk.encode .u64 (.int w))) := by
  simp [storedU64]

/-- A `u64` store leaves every load whose range does not meet the written word
unchanged. -/
theorem storedU64_load_disjoint {m : Mem} {blk : Alloc} {b : Block} {o : Offset} {w : Int}
    {c : Chunk} {o' : Offset} (hblk : m.blocks b = some blk)
    (hdisj : o' + c.size ≤ o ∨ o + 8 ≤ o') :
    (storedU64 m blk b o w).load c b o' = m.load c b o' := by
  have hlen : (Chunk.encode .u64 (.int w)).length = 8 := by
    simp [Chunk.encode, Chunk.encodeInt]
  have hdata : ∀ i, i < c.size →
      (blk.writeRange o (Chunk.encode .u64 (.int w))).data (o' + i) = blk.data (o' + i) := by
    intro i hi
    apply Alloc.writeRange_out
    intro hcon
    obtain ⟨h1, h2⟩ := hcon
    rw [hlen] at h2
    have hc0 : 0 < c.size := by omega
    rcases hdisj with hd | hd
    · exact Nat.not_le_of_lt (Nat.add_lt_add_left hi o') (Nat.le_trans hd h1)
    · exact Nat.not_lt.mpr (Nat.le_add_right o' i) (Nat.lt_of_lt_of_le h2 hd)
  have hcells : (List.range c.size).map (fun i =>
        (blk.writeRange o (Chunk.encode .u64 (.int w))).data (o' + i))
      = (List.range c.size).map (fun i => blk.data (o' + i)) := by
    apply List.map_congr_left
    intro i hi
    exact hdata i (List.mem_range.mp hi)
  simp [Mem.load, storedU64, Alloc.writeRange_size, hblk, hcells, if_true]

theorem Env.update_self (env : Env) (x : VarName) (v : Val) : env.update x v x = some v := by
  simp [Env.update]

theorem Env.update_other {env : Env} {x y : VarName} (h : y ≠ x) (v : Val) :
    env.update x v y = env y := by
  simp [Env.update, h]

/-! ### Evaluating the body's expressions -/

theorem eval_u64_add (env : Env) (m : Mem) (a b : Expr) (x y : Int)
    (ha : evalExpr env m a = .ok (.int x)) (hb : evalExpr env m b = .ok (.int y))
    (hx : 0 ≤ x) (hx64 : x < 2 ^ 64) (hy : 0 ≤ y) (hy64 : y < 2 ^ 64) :
    evalExpr env m (.arith .add a b .u64) = .ok (.int ((x + y) % 2 ^ 64)) := by
  simp [evalExpr, ha, hb, Val.arith, Val.ofSigned, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, Int.emod_eq_of_lt hx hx64, Int.emod_eq_of_lt hy hy64]

theorem eval_u64_sub_one (env : Env) (m : Mem) (x : VarName) (v : Nat)
    (hx : env x = some (.int (v : Int))) (hv : 1 ≤ v) (hv64 : v < 2 ^ 64) :
    evalExpr env m (.arith .sub (.var x .u64) (.const (.int 1) .u64) .u64)
      = .ok (.int ((v - 1 : Nat) : Int)) := by
  have hv0 : (0 : Int) ≤ (v : Int) := by omega
  have hcanon : (v : Int) % 2 ^ 64 = (v : Int) := Int.emod_eq_of_lt hv0 (by exact_mod_cast hv64)
  have hone : ((v : Int) - 1) = ((v - 1 : Nat) : Int) := by omega
  have hlt : ((v : Int) - 1) % 2 ^ 64 = ((v - 1 : Nat) : Int) := by
    rw [hone]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast (by omega : v - 1 < 2 ^ 64))
  have h1 : (1 : Int) % 2 ^ 64 = 1 := Int.emod_eq_of_lt (by decide) (by decide)
  have h1ne : ¬ ((1 : Int) = 0) := by decide
  simp only [evalExpr, hx, Val.arith, Val.ofSigned, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, Expr.ty, Bool.false_eq_true, if_false, false_and, hcanon, h1, h1ne, hlt]

theorem eval_u64_mod16 (env : Env) (m : Mem) (x : Expr) (v : Nat)
    (hx : evalExpr env m x = .ok (.int (v : Int))) (hv : v < 2 ^ 64) :
    evalExpr env m (.arith .mod x (.const (.int 16) .u64) .u64)
      = .ok (.int ((v % 16 : Nat) : Int)) := by
  have hv0 : (0 : Int) ≤ (v : Int) := by omega
  have hcanon : (v : Int) % 2 ^ 64 = (v : Int) := Int.emod_eq_of_lt hv0 (by exact_mod_cast hv)
  have h16 : (16 : Int) % 2 ^ 64 = 16 := Int.emod_eq_of_lt (by decide) (by decide)
  have h16ne : ¬ ((16 : Int) = 0) := by decide
  have htmod : (v : Int).tmod 16 = (v : Int) % 16 := Int.tmod_eq_emod_of_nonneg hv0
  have hfin : ((v : Int) % 16) % 2 ^ 64 = ((v % 16 : Nat) : Int) := by
    rw [Int.emod_eq_of_lt (Int.emod_nonneg (v : Int) (by decide : (16 : Int) ≠ 0)) (by
      have h1 : (v : Int) % 16 < (16 : Int) := Int.emod_lt_of_pos (v : Int) (by decide)
      omega)]
    exact (Int.natCast_emod v 16).symm
  simp only [evalExpr, hx, Val.arith, Val.ofSigned, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, Expr.ty, Bool.false_eq_true, if_false, false_and, hcanon, h16, h16ne,
    htmod, hfin]

theorem eval_u64_mod4 (env : Env) (m : Mem) (x : Expr) (v : Nat)
    (hx : evalExpr env m x = .ok (.int (v : Int))) (hv : v < 2 ^ 64) :
    evalExpr env m (.arith .mod x (.const (.int 4) .u64) .u64)
      = .ok (.int ((v % 4 : Nat) : Int)) := by
  have hv0 : (0 : Int) ≤ (v : Int) := by omega
  have hcanon : (v : Int) % 2 ^ 64 = (v : Int) := Int.emod_eq_of_lt hv0 (by exact_mod_cast hv)
  have h4 : (4 : Int) % 2 ^ 64 = 4 := Int.emod_eq_of_lt (by decide) (by decide)
  have h4ne : ¬ ((4 : Int) = 0) := by decide
  have htmod : (v : Int).tmod 4 = (v : Int) % 4 := Int.tmod_eq_emod_of_nonneg hv0
  have hfin : ((v : Int) % 4) % 2 ^ 64 = ((v % 4 : Nat) : Int) := by
    rw [Int.emod_eq_of_lt (Int.emod_nonneg (v : Int) (by decide : (4 : Int) ≠ 0)) (by
      have h1 : (v : Int) % 4 < (4 : Int) := Int.emod_lt_of_pos (v : Int) (by decide)
      omega)]
    exact (Int.natCast_emod v 4).symm
  simp only [evalExpr, hx, Val.arith, Val.ofSigned, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, Expr.ty, Bool.false_eq_true, if_false, false_and, hcanon, h4, h4ne,
    htmod, hfin]

theorem eval_u64_div4 (env : Env) (m : Mem) (x : Expr) (v : Nat)
    (hx : evalExpr env m x = .ok (.int (v : Int))) (hv : v < 2 ^ 64) :
    evalExpr env m (.arith .div x (.const (.int 4) .u64) .u64)
      = .ok (.int ((v / 4 : Nat) : Int)) := by
  have hv0 : (0 : Int) ≤ (v : Int) := by omega
  have hcanon : (v : Int) % 2 ^ 64 = (v : Int) := Int.emod_eq_of_lt hv0 (by exact_mod_cast hv)
  have h4 : (4 : Int) % 2 ^ 64 = 4 := Int.emod_eq_of_lt (by decide) (by decide)
  have h4ne : ¬ ((4 : Int) = 0) := by decide
  have htdiv : (v : Int).tdiv 4 = (v : Int) / 4 := Int.tdiv_eq_ediv_of_nonneg hv0
  have hfin : ((v : Int) / 4) % 2 ^ 64 = ((v / 4 : Nat) : Int) := by
    rw [Int.emod_eq_of_lt (Int.ediv_nonneg (a := (v : Int)) (b := 4) hv0 (by decide)) (by
      have h1 : (v : Int) / 4 ≤ (v : Int) := Int.ediv_le_self 4 hv0
      omega)]
    exact (Int.natCast_ediv v 4).symm
  simp only [evalExpr, hx, Val.arith, Val.ofSigned, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, Expr.ty, Bool.false_eq_true, if_false, false_and, hcanon, h4, h4ne,
    htdiv, hfin]

theorem eval_u64_div64 (env : Env) (m : Mem) (x : Expr) (v : Nat)
    (hx : evalExpr env m x = .ok (.int (v : Int))) (hv : v < 2 ^ 64) :
    evalExpr env m (.arith .div x (.const (.int 64) .u64) .u64)
      = .ok (.int ((v / 64 : Nat) : Int)) := by
  have hv0 : (0 : Int) ≤ (v : Int) := by omega
  have hcanon : (v : Int) % 2 ^ 64 = (v : Int) := Int.emod_eq_of_lt hv0 (by exact_mod_cast hv)
  have h64 : (64 : Int) % 2 ^ 64 = 64 := Int.emod_eq_of_lt (by decide) (by decide)
  have h64ne : ¬ ((64 : Int) = 0) := by decide
  have htdiv : (v : Int).tdiv 64 = (v : Int) / 64 := Int.tdiv_eq_ediv_of_nonneg hv0
  have hfin : ((v : Int) / 64) % 2 ^ 64 = ((v / 64 : Nat) : Int) := by
    rw [Int.emod_eq_of_lt (Int.ediv_nonneg (a := (v : Int)) (b := 64) hv0 (by decide)) (by
      have h1 : (v : Int) / 64 ≤ (v : Int) := Int.ediv_le_self 64 hv0
      omega)]
    exact (Int.natCast_ediv v 64).symm
  simp only [evalExpr, hx, Val.arith, Val.ofSigned, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, Expr.ty, Bool.false_eq_true, if_false, false_and, hcanon, h64, h64ne,
    htdiv, hfin]

theorem eval_u64_div4_mod16 (env : Env) (m : Mem) (x : Expr) (v : Nat)
    (hx : evalExpr env m x = .ok (.int (v : Int))) (hv : v < 2 ^ 64) :
    evalExpr env m (.arith .mod (.arith .div x (.const (.int 4) .u64) .u64)
        (.const (.int 16) .u64) .u64) = .ok (.int (((v / 4) % 16 : Nat) : Int)) :=
  eval_u64_mod16 env m _ (v / 4) (eval_u64_div4 env m x v hx hv) (by omega)

/-- A canonical `u64` word is its own interpretation. -/
theorem interpret_u64_of_lt {x : Nat} (h : x < 2 ^ 64) :
    Ty.interpret .u64 (x : Int) = (x : Int) := by
  simp only [Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, Bool.false_eq_true,
    if_false]
  exact nat_mod_2_64 x h

theorem interpret_u64_six : Ty.interpret .u64 (6 : Int) = 6 := by decide

theorem evalCond_eq_const (env : Env) (m : Mem) (x : VarName) (a c : Nat)
    (hx : env x = some (.int (a : Int))) :
    evalCond env m (.cmp .eq (.var x .u64) (.const (.int (c : Int)) .u64))
      = .ok (decide (a = c)) := by
  cases hd : decide (a = c) <;>
    simp [evalCond, evalExpr, hx, Val.compare, Val.truthy, hd] <;>
    first
      | exact fun h => of_decide_eq_false hd (by exact_mod_cast h)
      | exact_mod_cast of_decide_eq_true hd

theorem evalCond_lt_var (env : Env) (m : Mem) (x y : VarName) (a b : Nat)
    (hx : env x = some (.int (a : Int))) (hy : env y = some (.int (b : Int)))
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    evalCond env m (.cmp .lt (.var x .u64) (.var y .u64)) = .ok (decide (a < b)) := by
  cases hd : decide (a < b) <;>
    simp [evalCond, evalExpr, hx, hy, Val.compare, Val.truthy, hd, Expr.ty,
      interpret_u64_of_lt ha, interpret_u64_of_lt hb] <;>
    first
      | exact_mod_cast Nat.le_of_not_lt (of_decide_eq_false hd)
      | exact_mod_cast of_decide_eq_true hd

theorem evalCond_lt_const (env : Env) (m : Mem) (x : VarName) (a c : Nat)
    (hx : env x = some (.int (a : Int))) (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    evalCond env m (.cmp .lt (.var x .u64) (.const (.int (c : Int)) .u64))
      = .ok (decide (a < c)) := by
  cases hd : decide (a < c) <;>
    simp [evalCond, evalExpr, hx, Val.compare, Val.truthy, hd, Expr.ty,
      interpret_u64_of_lt ha, interpret_u64_of_lt hc] <;>
    first
      | exact_mod_cast Nat.le_of_not_lt (of_decide_eq_false hd)
      | exact_mod_cast of_decide_eq_true hd

theorem evalCond_emit_zero (env : Env) (m : Mem) (t : Nat)
    (hs : env "status" = some (.int (0 : Int))) (ht : env "tag" = some (.int (t : Int)))
    (ht64 : t < 2 ^ 64) :
    evalCond env m (.andThen (.cmp .eq (.var "status" .u64) (.const (.int 0) .u64))
        (.cmp .lt (.var "tag" .u64) (.const (.int 6) .u64))) = .ok (decide (t < 6)) := by
  cases hd : decide (t < 6) <;>
    simp [evalCond, evalExpr, hs, ht, Val.compare, Val.truthy, hd, Expr.ty,
      interpret_u64_of_lt ht64, interpret_u64_six] <;>
    first
      | exact_mod_cast Nat.le_of_not_lt (of_decide_eq_false hd)
      | exact_mod_cast of_decide_eq_true hd

theorem evalCond_emit_ne (env : Env) (m : Mem) (s : Nat)
    (hs : env "status" = some (.int (s : Int))) (hne : s ≠ 0) :
    evalCond env m (.andThen (.cmp .eq (.var "status" .u64) (.const (.int 0) .u64))
        (.cmp .lt (.var "tag" .u64) (.const (.int 6) .u64))) = .ok false := by
  have hdec : decide (s = 0) = false := by
    rw [decide_eq_false_iff_not]
    exact hne
  simp [evalCond, evalExpr, hs, Val.compare, Val.truthy, hdec]

/-! ### Pointer cells and the abstract stack's reachability shape -/

/-- A dereferenced pointer-index address loads as the same cell. -/
theorem eval_ptr_cell (env : Env) (m : Mem) (blk : Alloc) (b : Block) (o0 : Offset)
    (p : VarName) (idx : Expr) (iv : Nat)
    (hp : env p = some (.ptr b o0))
    (hi : evalExpr env m idx = .ok (.int (iv : Int)))
    (hint : idx.ty.interpret (iv : Int) = (iv : Int))
    (hblk : m.blocks b = some blk) (hin : o0 + iv * 8 ≤ blk.size) :
    evalExpr env m (.deref (.addrOf (.index (.var p (.ptr .u64)) idx .u64)) .u64)
      = m.load .u64 b (o0 + iv * 8) := by
  have harr : evalExpr env m (.var p (.ptr .u64)) = .ok (.ptr b o0) := by
    simp [evalExpr, hp]
  have haddr : evalAddr env m (.index (.var p (.ptr .u64)) idx .u64)
      = .ok (b, o0 + iv * 8) :=
    evalAddr_index_scale env m (.var p (.ptr .u64)) idx .u64 b o0 iv blk harr hi hint hblk
      (by simpa [Ty.sizeOf] using hin)
  simp [evalExpr, Chunk.ofTy?, haddr]

/-- A pointer-index store succeeds and produces `storedU64`. -/
theorem store_ptr_cell (env : Env) (m : Mem) (blk : Alloc) (b : Block) (o0 : Offset)
    (p : VarName) (idx : Expr) (iv w : Nat)
    (hp : env p = some (.ptr b o0))
    (hi : evalExpr env m idx = .ok (.int (iv : Int)))
    (hint : idx.ty.interpret (iv : Int) = (iv : Int))
    (hblk : m.blocks b = some blk) (h8 : o0 + iv * 8 + 8 ≤ blk.size)
    (hal : (o0 + iv * 8) % 8 = 0) (hcan : blk.canWrite (o0 + iv * 8) 8 = true) :
    storeLValue env m (.index (.var p (.ptr .u64)) idx .u64) (.int (w : Int))
      = .ok (storedU64 m blk b (o0 + iv * 8) (w : Int)) := by
  have harr : evalExpr env m (.var p (.ptr .u64)) = .ok (.ptr b o0) := by
    simp [evalExpr, hp]
  have haddr : evalAddr env m (.index (.var p (.ptr .u64)) idx .u64)
      = .ok (b, o0 + iv * 8) :=
    evalAddr_index_scale env m (.var p (.ptr .u64)) idx .u64 b o0 iv blk harr hi hint hblk
      (by simpa [Ty.sizeOf] using (Nat.le_trans (Nat.le_add_right _ 8) h8))
  simp [storeLValue, haddr, LValue.ty, Chunk.ofTy?, storeU64_eq_stored hblk h8 hal hcan]

/-- Reachability shape of the abstract stack: a singleton is the bottom frame, and
every element below the top is a state the table only ever pushes. -/
def SafeStk : List GState → Prop
  | [] => False
  | [s] => s = .docValue ∨ s = .docDone
  | _ :: t :: tl => SafeStk (t :: tl) ∧ (t = .docDone ∨ t = .arrAfter ∨ t = .objAfter)

theorem SafeStk_singleton_no_pop {s : GState} {k : Json.Kind} (h : SafeStk [s]) :
    stepState s k ≠ some .pop := by
  rcases h with rfl | rfl <;> cases k <;> simp [stepState, stepDocValue, stepDocDone]

theorem SafeStk_replace_singleton {k : Json.Kind} {t : GState}
    (h : stepState .docValue k = some (.replace t)) : t = .docValue ∨ t = .docDone := by
  cases k <;> simp [stepState, stepDocValue] at h
  all_goals exact Or.inr h.symm

theorem stepState_push_top {s : GState} {k : Json.Kind} {t c : GState}
    (h : stepState s k = some (.push t c)) :
    t = .docDone ∨ t = .arrAfter ∨ t = .objAfter := by
  cases s <;> cases k <;>
    simp [stepState, stepDocValue, stepDocDone, stepArrFirst, stepArrNext, stepArrAfter,
      stepObjFirst, stepObjNext, stepObjColon, stepObjValue, stepObjAfter] at h
  all_goals first
    | exact Or.inl h.1.symm
    | exact Or.inr (Or.inl h.1.symm)
    | exact Or.inr (Or.inr h.1.symm)

theorem SafeStk_step {cap : Nat} {stk : List GState} {k : Json.Kind} {stk' : List GState}
    (h : SafeStk stk) (hs : stepStk cap stk k = some stk') : SafeStk stk' := by
  cases stk with
  | nil => exact absurd h id
  | cons s tl =>
      cases tl with
      | nil =>
          cases hstep : stepState s k with
          | none => simp [stepStk, hstep] at hs
          | some a =>
              cases a with
              | replace t' =>
                  simp only [stepStk, hstep, Option.bind_some, applyAction] at hs
                  have hs' : stk' = [t'] := by simpa using hs.symm
                  subst hs'
                  rcases h with h0 | h0
                  · subst h0
                    exact SafeStk_replace_singleton hstep
                  · subst h0
                    simp [stepState, stepDocDone] at hstep
              | push t' c =>
                  simp only [stepStk, hstep, Option.bind_some, applyAction] at hs
                  split at hs
                  · have hs' : stk' = [c, t'] := by simpa using hs.symm
                    subst hs'
                    rcases h with h0 | h0
                    · subst h0
                      have ht' : t' = .docDone := by
                        cases k <;> simp [stepState, stepDocValue] at hstep
                        all_goals exact hstep.1.symm
                      subst ht'
                      exact ⟨Or.inr rfl, Or.inl rfl⟩
                    · subst h0
                      simp [stepState, stepDocDone] at hstep
                  · simp at hs
              | pop =>
                  simp only [stepStk, hstep, Option.bind_some, applyAction] at hs
                  exact absurd hstep (SafeStk_singleton_no_pop h)
      | cons t tl' =>
          have hsafe : SafeStk (t :: tl') := h.1
          have ht : t = .docDone ∨ t = .arrAfter ∨ t = .objAfter := h.2
          cases hstep : stepState s k with
          | none => simp [stepStk, hstep] at hs
          | some a =>
              cases a with
              | replace t' =>
                  simp only [stepStk, hstep, Option.bind_some, applyAction] at hs
                  have hs' : stk' = t' :: t :: tl' := by simpa using hs.symm
                  subst hs'
                  exact ⟨hsafe, ht⟩
              | push t' c =>
                  simp only [stepStk, hstep, Option.bind_some, applyAction] at hs
                  split at hs
                  · have hs' : stk' = c :: t' :: t :: tl' := by simpa using hs.symm
                    subst hs'
                    exact ⟨⟨hsafe, ht⟩, stepState_push_top hstep⟩
                  · simp at hs
              | pop =>
                  simp only [stepStk, hstep, Option.bind_some, applyAction] at hs
                  have hs' : stk' = t :: tl' := by simpa using hs.symm
                  subst hs'
                  exact hsafe

theorem SafeStk_drive {cap : Nat} {ks : List Json.Kind} {stk : List GState}
    (h : drive cap [.docValue] ks = some stk) : SafeStk stk := by
  have H : ∀ (ks : List Json.Kind) (stk₀ stk : List GState), SafeStk stk₀ →
      drive cap stk₀ ks = some stk → SafeStk stk := by
    intro ks
    induction ks with
    | nil =>
        intro stk₀ stk hs hd
        simp only [drive] at hd
        have h' : stk = stk₀ := by simpa using hd.symm
        subst h'
        exact hs
    | cons k ks ih =>
        intro stk₀ stk hs hd
        simp only [drive] at hd
        cases hstep : stepStk cap stk₀ k with
        | none => rw [hstep] at hd; simp at hd
        | some stk₁ =>
            rw [hstep] at hd
            exact ih stk₁ stk (SafeStk_step hs hstep) hd
  exact H ks [.docValue] stk (Or.inl rfl) h

/-- A drive result of length one is the bottom frame. -/
theorem SafeStk_singleton_of_length {stk : List GState} (h : SafeStk stk)
    (hlen : stk.length = 1) : ∃ s, stk = [s] ∧ (s = .docValue ∨ s = .docDone) := by
  cases stk with
  | nil => simp at hlen
  | cons s tl =>
      cases tl with
      | nil => exact ⟨s, rfl, h⟩
      | cons t tl' => simp at hlen

/-! ### Tape-prefix algebra -/

theorem drive_singleton (cap : Nat) (stk : List GState) (k : Json.Kind) :
    drive cap stk [k] = stepStk cap stk k := by
  simp [drive, Option.bind_some]

theorem tapeKinds_take_succ {toks : List Json.Token} {k : Nat} {tk : Json.Token}
    (hget : toks.get? k = some tk) :
    tapeKinds (toks.take (k + 1)) = tapeKinds (toks.take k) ++ [tk.kind] := by
  obtain ⟨hk, hEq⟩ := List.getElem?_eq_some_iff.mp (by simpa [List.get?] using hget)
  rw [List.take_succ_eq_append_getElem hk, hEq]
  simp [tapeKinds, List.map_append]

theorem structTokens_take_succ_lt {toks : List Json.Token} {k : Nat} {tk : Json.Token}
    (hget : toks.get? k = some tk) (h : kindTag tk.kind < 6) :
    structTokens (toks.take (k + 1)) = structTokens (toks.take k) ++ [tk] := by
  obtain ⟨hk, hEq⟩ := List.getElem?_eq_some_iff.mp (by simpa [List.get?] using hget)
  rw [List.take_succ_eq_append_getElem hk, hEq]
  simp [structTokens, List.filter_append, h]

theorem structTokens_take_succ_nlt {toks : List Json.Token} {k : Nat} {tk : Json.Token}
    (hget : toks.get? k = some tk) (h : ¬ kindTag tk.kind < 6) :
    structTokens (toks.take (k + 1)) = structTokens (toks.take k) := by
  obtain ⟨hk, hEq⟩ := List.getElem?_eq_some_iff.mp (by simpa [List.get?] using hget)
  rw [List.take_succ_eq_append_getElem hk, hEq]
  simp [structTokens, List.filter_append, h]

theorem get?_append_singleton_length {α : Type} (l : List α) (x : α) :
    (l ++ [x]).get? l.length = some x := by
  simp [List.get?, List.getElem?_append_right]

theorem get?_append_singleton_left {α : Type} (l : List α) (x : α) {j : Nat}
    (hj : j < l.length) : (l ++ [x]).get? j = l.get? j := by
  simp [List.get?, List.getElem?_append_left hj]

theorem drive_none_of_take_none {cap : Nat} {k n : Nat} {toks : List Json.Token}
    (hk : k ≤ n) (hlen : toks.length = n)
    (h : drive cap [.docValue] (tapeKinds (toks.take k)) = none) :
    drive cap [.docValue] (tapeKinds toks) = none := by
  have htake : toks.take k ++ toks.drop k = toks := List.take_append_drop k toks
  have hkinds : tapeKinds (toks.take k) ++ tapeKinds (toks.drop k) = tapeKinds toks := by
    simp [tapeKinds, List.map_append, htake]
  rw [← hkinds, drive_append, h]
  simp

theorem not_valid_of_drive_none {cap : Nat} (hcap : 1 ≤ cap) {ks : List Json.Kind}
    (h : drive cap [.docValue] ks = none) :
    ¬ (StructValid ks ∧ depth ks < cap) := by
  intro hval
  have := (drive_accept_iff cap hcap ks).mpr hval
  rw [h] at this
  exact absurd this (by simp)

/-! ### Footprint preservation under the loop's stores -/

theorem footprint_store_stack {bt : Block} {ot : Offset} {bs : Block} {os : Offset}
    {bo : Block} {oo : Offset} {cap n : Nat} {toks : List Json.Token} {m₀ : Mem} {m : Mem}
    (h : grammarFootprint bt ot bs os bo oo cap n toks m₀ m)
    {blk : Alloc} (hblk : m.blocks bs = some blk) (o : Offset) (w : Int) :
    grammarFootprint bt ot bs os bo oo cap n toks m₀ (storedU64 m blk bs o w) := by
  obtain ⟨hlen, hn, hcap, hos, hoo, hne1, hne2, hne3, htape, hstk, hout, hframe⟩ := h
  refine ⟨hlen, hn, hcap, hos, hoo, hne1, hne2, hne3, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨tk, hget, h1, h2, hl⟩ := htape j hj
    exact ⟨tk, hget, h1, h2, by rw [storedU64_load_other .u64 hne1]; exact hl⟩
  · obtain ⟨b, hb, hsize, hwr⟩ := hstk
    have hb' : m.blocks bs = some b := hb
    rw [hblk] at hb'
    obtain rfl : b = blk := by simpa using hb'.symm
    exact ⟨Alloc.writeRange b o (Chunk.encode .u64 (.int w)), storedU64_blocks_same,
      by rw [Alloc.writeRange_size]; exact hsize,
      by rw [Alloc.canWrite_writeRange]; exact hwr⟩
  · obtain ⟨b, hb, hsize, hwr⟩ := hout
    exact ⟨b, by rw [storedU64_blocks_other (Ne.symm hne3)]; exact hb, hsize, hwr⟩
  · intro b' j hb1 hb2
    rw [storedU64_cell_other (m := m) (blk := blk) (o := o) (w := w) hb1]
    exact hframe b' j hb1 hb2

theorem footprint_store_out {bt : Block} {ot : Offset} {bs : Block} {os : Offset}
    {bo : Block} {oo : Offset} {cap n : Nat} {toks : List Json.Token} {m₀ : Mem} {m : Mem}
    (h : grammarFootprint bt ot bs os bo oo cap n toks m₀ m)
    {blk : Alloc} (hblk : m.blocks bo = some blk) (o : Offset) (w : Int) :
    grammarFootprint bt ot bs os bo oo cap n toks m₀ (storedU64 m blk bo o w) := by
  obtain ⟨hlen, hn, hcap, hos, hoo, hne1, hne2, hne3, htape, hstk, hout, hframe⟩ := h
  refine ⟨hlen, hn, hcap, hos, hoo, hne1, hne2, hne3, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨tk, hget, h1, h2, hl⟩ := htape j hj
    exact ⟨tk, hget, h1, h2, by rw [storedU64_load_other .u64 hne2]; exact hl⟩
  · obtain ⟨b, hb, hsize, hwr⟩ := hstk
    exact ⟨b, by rw [storedU64_blocks_other hne3]; exact hb, hsize, hwr⟩
  · obtain ⟨b, hb, hsize, hwr⟩ := hout
    have hb' : m.blocks bo = some b := hb
    rw [hblk] at hb'
    obtain rfl : b = blk := by simpa using hb'.symm
    exact ⟨Alloc.writeRange b o (Chunk.encode .u64 (.int w)), storedU64_blocks_same,
      by rw [Alloc.writeRange_size]; exact hsize,
      by rw [Alloc.canWrite_writeRange]; exact hwr⟩
  · intro b' j hb1 hb2
    rw [storedU64_cell_other (m := m) (blk := blk) (o := o) (w := w) hb2]
    exact hframe b' j hb1 hb2

theorem evalExprs_pair (env : Env) (m : Mem) (a b : Expr) (x y : Val)
    (ha : evalExpr env m a = .ok x) (hb : evalExpr env m b = .ok y) :
    evalExprs env m [a, b] = .ok [x, y] := by
  simp [evalExprs, ha, hb]

theorem grammarSetupEnv_k (bt bs bo : Block) (ot os oo : Offset) (n cap : Nat) :
    grammarSetupEnv bt bs bo ot os oo n cap "k" = some (.int (0 : Int)) := by
  simp [grammarSetupEnv, Env.update]

theorem grammarSetupEnv_n (bt bs bo : Block) (ot os oo : Offset) (n cap : Nat) :
    grammarSetupEnv bt bs bo ot os oo n cap "n" = some (.int (n : Int)) := by
  simp [grammarSetupEnv, Env.update, bindArgs, grammarFunc]

theorem grammarSetupEnv_sp (bt bs bo : Block) (ot os oo : Offset) (n cap : Nat) :
    grammarSetupEnv bt bs bo ot os oo n cap "sp" = some (.int (1 : Int)) := by
  simp [grammarSetupEnv, Env.update]

theorem grammarSetupEnv_cap (bt bs bo : Block) (ot os oo : Offset) (n cap : Nat) :
    grammarSetupEnv bt bs bo ot os oo n cap "cap" = some (.int (cap : Int)) := by
  simp [grammarSetupEnv, Env.update, bindArgs, grammarFunc]

theorem grammarSetupEnv_outn (bt bs bo : Block) (ot os oo : Offset) (n cap : Nat) :
    grammarSetupEnv bt bs bo ot os oo n cap "outn" = some (.int (0 : Int)) := by
  simp [grammarSetupEnv, Env.update]

theorem grammarSetupEnv_status (bt bs bo : Block) (ot os oo : Offset) (n cap : Nat) :
    grammarSetupEnv bt bs bo ot os oo n cap "status" = some (.int (0 : Int)) := by
  simp [grammarSetupEnv, Env.update]

theorem grammarSetupEnv_tok (bt bs bo : Block) (ot os oo : Offset) (n cap : Nat) :
    grammarSetupEnv bt bs bo ot os oo n cap "tok" = some (.ptr bt ot) := by
  simp [grammarSetupEnv, Env.update, bindArgs, grammarFunc]

theorem grammarSetupEnv_stack (bt bs bo : Block) (ot os oo : Offset) (n cap : Nat) :
    grammarSetupEnv bt bs bo ot os oo n cap "stack" = some (.ptr bs os) := by
  simp [grammarSetupEnv, Env.update, bindArgs, grammarFunc]

theorem grammarSetupEnv_out (bt bs bo : Block) (ot os oo : Offset) (n cap : Nat) :
    grammarSetupEnv bt bs bo ot os oo n cap "out" = some (.ptr bo oo) := by
  simp [grammarSetupEnv, Env.update, bindArgs, grammarFunc]

/-- `stack[0]` evaluates to the `u64` load at `(bs, os)` when the stack pointer is
bound and the cell lies at the block's base. -/
theorem stackBottomLoad_eval (env : Env) (m : Mem) (blk : Alloc) (bs : Block) (os : Offset)
    (hstack : env "stack" = some (.ptr bs os)) (hblk : m.blocks bs = some blk)
    (hle : os ≤ blk.size) :
    evalExpr env m stackBottomLoad = m.load .u64 bs os := by
  have hnot : ¬ ((os : Int) < 0) := by omega
  simp [stackBottomLoad, stackCell, evalExpr, evalAddr, Expr.ty, Chunk.ofTy?,
    hstack, hblk, Ty.interpret, Ty.isSigned, Val.normalize, Ty.sizeOf, Ty.bitWidth,
    Mem.ptrAdd, hle, Int.zero_emod, Int.toNat_natCast, hnot]

/-- The exit test: `status == 0 && sp == 1 && stack[0] == 1`. -/
def grammarExitCond : Expr :=
  .andThen (.andThen (.cmp .eq (.var "status" .u64) (.const (.int 0) .u64))
    (.cmp .eq (.var "sp" .u64) (.const (.int 1) .u64)))
    (.cmp .eq stackBottomLoad (.const (.int 1) .u64))

theorem grammarExitStmt_eq : grammarExitStmt =
    .ite grammarExitCond (.ret (some (.var "outn" .u64)))
      (.ret (some (.const (.int ((2 ^ 64 - 1 : Nat) : Int)) .u64))) := rfl

/-- The exit test reads off the three exact conditions. -/
theorem exitCond_eval (env : Env) (m : Mem) (blk : Alloc) (bs : Block) (os : Offset)
    (status sp c : Int) (hstatus : env "status" = some (.int status))
    (hsp : env "sp" = some (.int sp)) (hstack : env "stack" = some (.ptr bs os))
    (hblk : m.blocks bs = some blk) (hle : os ≤ blk.size)
    (hload : m.load .u64 bs os = .ok (.int c)) :
    evalCond env m grammarExitCond =
      .ok (decide (status = 0) && decide (sp = 1) && decide (c = 1)) := by
  have hloadE : evalExpr env m stackBottomLoad = .ok (.int c) := by
    rw [stackBottomLoad_eval env m blk bs os hstack hblk hle]
    exact hload
  cases h1 : decide (status = 0) <;> cases h2 : decide (sp = 1) <;>
    cases h3 : decide (c = 1) <;>
    simp [grammarExitCond, evalCond, evalExpr, hstatus, hsp, hloadE, Val.compare,
      Val.truthy, Expr.ty, h1, h2, h3]

/-- A nonempty stack has a last frame. -/
theorem exists_get?_last : ∀ (l : List GState) (sp : Nat), l.length = sp → 1 ≤ sp →
    ∃ s, l.get? (sp - 1) = some s
  | [], sp, h, _ => by simp at h; omega
  | a :: rest, sp, h, _ => by
      cases rest with
      | nil =>
          have hsp : sp = 1 := by simpa using h.symm
          subst hsp
          exact ⟨a, by simp [List.get?]⟩
      | cons b rest' =>
          have hlen : (a :: b :: rest').length = rest'.length + 2 := by simp
          have hsp : sp = rest'.length + 2 := by omega
          obtain ⟨s, hs⟩ := exists_get?_last (b :: rest') (rest'.length + 1)
            (by simp) (by omega)
          refine ⟨s, ?_⟩
          rw [hsp, show rest'.length + 2 - 1 = rest'.length + 1 by omega]
          rw [show rest'.length + 1 - 1 = rest'.length by omega] at hs
          simpa [List.get?] using hs

/-- The loop condition `k < n && status == 0` reads off its two exact tests. -/
theorem loopCond_eval (env : Env) (m : Mem) (k n status : Nat)
    (hk : env "k" = some (.int (k : Int))) (hn : env "n" = some (.int (n : Int)))
    (hs : env "status" = some (.int (status : Int))) :
    evalCond env m grammarLoopCond =
      .ok (decide ((k : Int) % 18446744073709551616 < (n : Int) % 18446744073709551616) &&
        decide ((status : Int) = 0)) := by
  cases h1 : decide ((k : Int) % 18446744073709551616 < (n : Int) % 18446744073709551616) <;>
    cases h2 : decide ((status : Int) = 0) <;>
    simp [grammarLoopCond, evalCond, evalExpr, hk, hn, hs, Val.compare, Val.truthy,
      Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, Expr.ty, h1, h2]
  all_goals
    simp at h2
    omega

theorem grammar_inv_init (bt : Block) (ot : Offset) (bs : Block) (os : Offset)
    (bo : Block) (oo : Offset) (cap n : Nat) (toks : List Json.Token)
    {m : Mem} {blk blkOut : Alloc}
    (hcap : 1 ≤ cap) (hcap64 : cap < 2 ^ 64) (hn : n < 2 ^ 30) (hlen : toks.length = n)
    (hne1 : bt ≠ bs) (hne2 : bt ≠ bo) (hne3 : bs ≠ bo)
    (htape : ∀ (j : Nat), j < n → ∃ tk : Json.Token,
      toks.get? j = some tk ∧ tk.start < 2 ^ 30 ∧ tk.stop < 2 ^ 30 ∧
      m.load .u64 bt (ot + 8 * j) =
        .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)))
    (hblk : m.blocks bs = some blk) (hsize : os + 8 * cap ≤ blk.size)
    (hal : os % 8 = 0) (hao : oo % 8 = 0) (hwr : blk.canWrite os (8 * cap) = true)
    (hblkOut : m.blocks bo = some blkOut) (hsizeOut : oo + 8 * n ≤ blkOut.size)
    (hwrOut : blkOut.canWrite oo (8 * n) = true) :
    grammarInv bt ot bs os bo oo cap n toks m
      (grammarSetupEnv bt bs bo ot os oo n cap)
      (storedU64 m blk bs os (stateCode .docValue)) := by
  have hfoot : grammarFootprint bt ot bs os bo oo cap n toks m
      (storedU64 m blk bs os (stateCode .docValue)) := by
    refine ⟨hlen, hn, hcap64, hal, hao, hne1, hne2, hne3, ?_, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨tk, hget, hs, ht, hload⟩ := htape j hj
      exact ⟨tk, hget, hs, ht, by rw [storedU64_load_other .u64 hne1]; exact hload⟩
    · refine ⟨blk.writeRange os (Chunk.encode .u64 (.int (stateCode .docValue))),
        ?_, ?_, ?_⟩
      · simp [storedU64]
      · rw [Alloc.writeRange_size]; exact hsize
      · rw [Alloc.canWrite_writeRange]; exact hwr
    · refine ⟨blkOut, ?_, hsizeOut, hwrOut⟩
      simp only [storedU64]
      rw [if_neg (Ne.symm hne3)]
      exact hblkOut
    · intro b' j hb1 hb2
      rw [storedU64_cell_other (m := m) (blk := blk) (o := os)
        (w := (stateCode .docValue : Int)) hb1]
  refine ⟨hfoot, 0, 1, 0, 0, [.docValue], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact grammarSetupEnv_k bt bs bo ot os oo n cap
  · exact grammarSetupEnv_n bt bs bo ot os oo n cap
  · exact grammarSetupEnv_sp bt bs bo ot os oo n cap
  · exact grammarSetupEnv_cap bt bs bo ot os oo n cap
  · exact grammarSetupEnv_outn bt bs bo ot os oo n cap
  · exact grammarSetupEnv_status bt bs bo ot os oo n cap
  · exact grammarSetupEnv_tok bt bs bo ot os oo n cap
  · exact grammarSetupEnv_stack bt bs bo ot os oo n cap
  · exact grammarSetupEnv_out bt bs bo ot os oo n cap
  · exact Nat.zero_le n
  · exact Nat.le_refl 1
  · simp
  · exact hcap
  · exact Or.inl rfl
  · simp [tapeKinds, drive]
  · intro h; exact absurd rfl h
  · simp [structTokens]
  · intro j s hj hget
    have hj0 : j = 0 := by omega
    subst hj0
    have hs : s = .docValue := by
      simp [List.get?] at hget
      exact hget.symm
    subst hs
    have h8 : 8 ≤ 8 * cap := by
      have := Nat.mul_le_mul_left 8 hcap
      simpa using this
    have hb : os + 8 ≤ blk.size :=
      Nat.le_trans (Nat.add_le_add_left h8 os) hsize
    have hw0 : (0 : Int) ≤ (stateCode .docValue : Int) := by decide
    have hw1 : (stateCode .docValue : Int) < 2 ^ 64 := by decide
    simpa using storedU64_load (m := m) (blk := blk) (b := bs) (o := os)
      (w := (stateCode .docValue : Int)) hblk hb hal hw0 hw1
  · intro j tk hj _
    exact absurd hj (by omega)

/-! ### The exit test with a stopped run -/

theorem exitCond_eval_ne (env : Env) (m : Mem) (status : Nat)
    (hstatus : env "status" = some (.int (status : Int))) (hne : status ≠ 0) :
    evalCond env m grammarExitCond = .ok false := by
  have hdec : decide (status = 0) = false := by
    rw [decide_eq_false_iff_not]
    exact hne
  simp [grammarExitCond, evalCond, evalExpr, hstatus, Val.compare, Val.truthy, hdec]

/-- A stopped run (nonzero status) exits to the sentinel. -/
theorem grammar_exit_refuse (bt : Block) (ot : Offset) (bs : Block) (os : Offset)
    (bo : Block) (oo : Offset) (cap n : Nat) (toks : List Json.Token) (m₀ : Mem)
    (env : Env) (m : Mem) {status : Nat}
    (hstatus : env "status" = some (.int (status : Int))) (hne : status ≠ 0)
    (hframe : ∀ (b' : Block) (j : Offset), b' ≠ bs → b' ≠ bo →
      m.cell? b' j = m₀.cell? b' j)
    (hnotvalid : ¬ (StructValid (tapeKinds toks) ∧ depth (tapeKinds toks) < cap)) :
    ∃ o, grammarOutcomePost bt ot bs os bo oo cap n toks m₀ o ∧
      HaltFrom (finish env m grammarK) o := by
  refine ⟨.ret (.int ((2 ^ 64 - 1 : Nat) : Int)) m, ?_, ?_⟩
  · exact ⟨.int ((2 ^ 64 - 1 : Nat) : Int), m, rfl, Or.inr ⟨hnotvalid, rfl⟩, hframe⟩
  · have hfin : finish env m grammarK = .step ⟨env, m, grammarExitStmt, .stop⟩ := rfl
    rw [hfin]
    have hstep1 : Step ⟨env, m, grammarExitStmt, .stop⟩
        (.step ⟨env, m,
          .ret (some (.const (.int ((2 ^ 64 - 1 : Nat) : Int)) .u64)), .stop⟩) := by
      rw [grammarExitStmt_eq]
      exact Step.iteFalse (exitCond_eval_ne env m status hstatus hne)
    have hret : HaltsTo ⟨env, m,
          .ret (some (.const (.int ((2 ^ 64 - 1 : Nat) : Int)) .u64)), .stop⟩
        (.ret (.int ((2 ^ 64 - 1 : Nat) : Int)) m) := by
      apply HaltsTo.ret
      exact Step.retSomeResume (by simp [evalExpr]) (ResumeRet.stop env m _)
    exact HaltFrom.step (HaltsTo.step hstep1 hret)

/-! ### The body's statement pieces and the shared pass tail -/

def sRec : Stmt := .assign (.local "rec") tokLoad
def sSt : Stmt := .assign (.local "st") stackTopLoad
def sTag : Stmt := .assign (.local "tag")
  (.arith .mod (.var "rec" .u64) (.const (.int 16) .u64) .u64)
def sExtern : Stmt :=
  .extern grammarStepVerified [(.var "st" .u64), (.var "tag" .u64)] (some "res")
def sAct : Stmt := .assign (.local "act")
  (.arith .mod (.var "res" .u64) (.const (.int 4) .u64) .u64)
def sNewst : Stmt := .assign (.local "newst")
  (.arith .mod (.arith .div (.var "res" .u64) (.const (.int 4) .u64) .u64)
    (.const (.int 16) .u64) .u64)
def sChild : Stmt := .assign (.local "child")
  (.arith .div (.var "res" .u64) (.const (.int 64) .u64) .u64)
def sK : Stmt := .assign (.local "k")
  (.arith .add (.var "k" .u64) (.const (.int 1) .u64) .u64)

def r9 : Stmt := sK
def r8 : Stmt := .seq grammarEmit r9
def r7 : Stmt := .seq grammarDispatch r8
def r6 : Stmt := .seq sChild r7
def r5 : Stmt := .seq sNewst r6
def r4 : Stmt := .seq sAct r5
def r3 : Stmt := .seq sExtern r4
def r2 : Stmt := .seq sTag r3
def r1 : Stmt := .seq sSt r2

theorem grammarVariant_eq (env : Env) (m : Mem) {k n : Nat}
    (hk : env "k" = some (.int (k : Int))) (hn : env "n" = some (.int (n : Int))) :
    grammarVariant env m = n - k := by
  simp [grammarVariant, hk, hn]

theorem grammar_exit (bt : Block) (ot : Offset) (bs : Block) (os : Offset)
    (bo : Block) (oo : Offset) (cap n : Nat) (toks : List Json.Token) (m₀ : Mem) :
    ∀ (env : Env) (m : Mem), grammarInv bt ot bs os bo oo cap n toks m₀ env m →
    evalCond env m grammarLoopCond = .ok false →
    ∃ o, grammarOutcomePost bt ot bs os bo oo cap n toks m₀ o ∧
      HaltFrom (finish env m grammarK) o := by
  intro env m hI hfalse
  rcases hI with ⟨hfoot, k, sp, outn, status, stk, hk, hn, hsp, hcapenv, houtn,
    hstatusEnv, htok, hstack, houtPtr, hklen, hsp1, hstklen, hspcap, hstatus3, hdrive,
    hnodrive, houtnEq, hcells, hout⟩
  rcases hfoot with ⟨hlen, hn30, hcap64, halOs, halOo, hne1, hne2, hne3, htape, hstkblk,
    houtblk, hframe⟩
  obtain ⟨blk, hblk, hblksize, hblkwr⟩ := hstkblk
  have hcap1 : 1 ≤ cap := by omega
  have hle : os ≤ blk.size :=
    Nat.le_trans (Nat.le_add_right os (8 * cap)) hblksize
  obtain ⟨top, htop⟩ := exists_get?_last stk sp hstklen hsp1
  have hloadTop : m.load .u64 bs (os + 8 * (sp - 1 - (sp - 1))) =
      .ok (.int (stateCode top : Int)) := hcells (sp - 1) top (by omega) htop
  have hloadTop' : m.load .u64 bs os = .ok (.int (stateCode top : Int)) := by
    simpa using hloadTop
  have hcondE := exitCond_eval env m blk bs os (status : Int) (sp : Int)
    (stateCode top : Int) hstatusEnv hsp hstack hblk hle hloadTop'
  have hloopE := loopCond_eval env m k n status hk hn hstatusEnv
  -- when the status is live, the loop stops only at the end of the tape
  have hkn : status = 0 → k = n := by
    intro hs0
    have hdec2 : decide ((status : Int) = 0) = true := by
      rw [decide_eq_true_eq]; exact_mod_cast hs0
    have hdec1 : decide ((k : Int) % 18446744073709551616 <
        (n : Int) % 18446744073709551616) = false := by
      have hh := hfalse
      rw [hloopE, hdec2, Bool.and_true] at hh
      simpa only [Except.ok.injEq] using hh
    have hklt : ¬ ((k : Int) % 18446744073709551616 <
        (n : Int) % 18446744073709551616) := by
      rwa [decide_eq_false_iff_not] at hdec1
    have hknlt : ¬ (k < n) := by
      intro hlt
      have hk64 : k < 2 ^ 64 := by omega
      have hn64 : n < 2 ^ 64 := by omega
      have hmk : (k : Int) % 18446744073709551616 = (k : Int) := by
        simpa using nat_mod_2_64 k hk64
      have hmn : (n : Int) % 18446744073709551616 = (n : Int) := by
        simpa using nat_mod_2_64 n hn64
      have hcast : (k : Int) < (n : Int) := by exact_mod_cast hlt
      have hh := hklt
      rw [hmk, hmn] at hh
      exact hh hcast
    omega
  have htake {k' : Nat} (h : n ≤ k') : toks.take k' = toks := by
    apply List.take_of_length_le
    omega
  -- the drive of a refused prefix is a refusal of the whole tape
  have hprefix_none : status ≠ 0 →
      drive cap [.docValue] (tapeKinds toks) = none := by
    intro hsne
    have hnone := hnodrive hsne
    have hkinds : tapeKinds (toks.take k) ++ tapeKinds (toks.drop k) = tapeKinds toks := by
      simp only [tapeKinds]
      rw [← List.map_append, List.take_append_drop]
    rw [← hkinds, drive_append, hnone]
    simp
  -- the exit test decides acceptance or refusal
  cases hcond : evalCond env m grammarExitCond with
  | error fe =>
      rw [hcondE] at hcond
      simp at hcond
  | ok b =>
      cases b with
      | true =>
          have hcondT : evalCond env m grammarExitCond = .ok true := hcond
          rw [hcondE] at hcond
          simp only [Except.ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨hs0, hsp1'⟩, hc1⟩ := hcond
          have hstatus0 : status = 0 := by exact_mod_cast hs0
          have hsp1n : sp = 1 := by exact_mod_cast hsp1'
          have hc1n : stateCode top = 1 := by exact_mod_cast hc1
          have htopdoc : top = .docDone := stateCode_inj (by rw [hc1n]; rfl)
          have hkn' : k = n := hkn hstatus0
          have htakek : toks.take k = toks := htake (by omega)
          have hdriveToks : drive cap [.docValue] (tapeKinds toks) = some [.docDone] := by
            have hd : drive cap [.docValue] (tapeKinds (toks.take k)) = some stk :=
              hdrive.mp hstatus0
            rw [htakek] at hd
            -- the invariant stack is the bottom frame alone
            have hstk1 : stk = [top] := by
              have hlen1 : stk.length = 1 := by omega
              have htop0 : stk.get? 0 = some top := by
                have hh := htop; rw [hsp1n] at hh; simpa using hh
              cases stk with
              | nil => simp at hlen1
              | cons x xs =>
                  cases xs with
                  | nil =>
                      have hx : x = top := by
                        have hh : ([x] : List GState).get? 0 = some top := by
                          simpa using htop0
                        simpa [List.get?] using hh
                      subst hx; rfl
                  | cons y ys => simp at hlen1
            rw [hstk1, htopdoc] at hd
            exact hd
          have hvalid : StructValid (tapeKinds toks) ∧ depth (tapeKinds toks) < cap :=
            (drive_accept_iff cap hcap1 (tapeKinds toks)).mp hdriveToks
          have houtnCount : outn = (structTokens toks).length := by
            rw [houtnEq, htakek]
          refine ⟨.ret (.int (outn : Int)) m, ?_, ?_⟩
          · refine ⟨.int (outn : Int), m, rfl, Or.inl ?_, hframe⟩
            refine ⟨hvalid.1, hvalid.2, ?_, ?_⟩
            · rw [houtnCount]
            · intro j tk hj hget
              have hj' : j < outn := by omega
              exact hout j tk hj' (by simpa [htakek] using hget)
          · have hstep1 : Step ⟨env, m, grammarExitStmt, .stop⟩
                (.step ⟨env, m, .ret (some (.var "outn" .u64)), .stop⟩) := by
              rw [grammarExitStmt_eq]
              exact Step.iteTrue hcondT
            have hret : HaltsTo ⟨env, m, .ret (some (.var "outn" .u64)), .stop⟩
                (.ret (.int (outn : Int)) m) := by
              apply HaltsTo.ret
              exact Step.retSomeResume (by simp [evalExpr, houtn]) (ResumeRet.stop env m _)
            have hfin : finish env m grammarK =
                .step ⟨env, m, grammarExitStmt, .stop⟩ := rfl
            rw [hfin]
            exact HaltFrom.step (HaltsTo.step hstep1 hret)
      | false =>
          have hcondF : evalCond env m grammarExitCond = .ok false := hcond
          have hnotvalid : ¬ (StructValid (tapeKinds toks) ∧ depth (tapeKinds toks) < cap) := by
            by_cases hs0 : status = 0
            · -- live status: the test would have accepted
              intro hval
              have hkn' : k = n := hkn hs0
              have htakek : toks.take k = toks := htake (by omega)
              have hd : drive cap [.docValue] (tapeKinds toks) = some stk := by
                have h := hdrive.mp hs0; rwa [htakek] at h
              have hdt : drive cap [.docValue] (tapeKinds toks) = some [.docDone] :=
                (drive_accept_iff cap hcap1 (tapeKinds toks)).mpr hval
              rw [hd] at hdt
              injection hdt with hstk
              have hsp1n : sp = 1 := by rw [← hstklen, hstk]; rfl
              have htop0 : stk.get? 0 = some top := by
                have hh := htop; rw [hsp1n] at hh; simpa using hh
              have htopdoc : top = .docDone := by
                have hh : ([.docDone] : List GState).get? 0 = some top := by
                  rw [← hstk]; exact htop0
                have hh' : (GState.docDone : GState) = top := by simpa [List.get?] using hh
                exact hh'.symm
              have hc1n : stateCode top = 1 := by rw [htopdoc]; rfl
              have hdec2 : decide ((status : Int) = 0) = true := by
                rw [decide_eq_true_eq]; exact_mod_cast hs0
              have hdec3 : decide ((sp : Int) = 1) = true := by
                rw [decide_eq_true_eq]; exact_mod_cast hsp1n
              have hdec4 : decide ((stateCode top : Int) = 1) = true := by
                rw [decide_eq_true_eq]; exact_mod_cast hc1n
              rw [hcondE] at hcondF
              rw [hdec2, hdec3, hdec4] at hcondF
              simp at hcondF
            · have hnone := hprefix_none hs0
              intro hval
              have hdt : drive cap [.docValue] (tapeKinds toks) = some [.docDone] :=
                (drive_accept_iff cap hcap1 (tapeKinds toks)).mpr hval
              rw [hnone] at hdt
              simp at hdt
          refine ⟨.ret (.int ((2 ^ 64 - 1 : Nat) : Int)) m, ?_, ?_⟩
          · refine ⟨.int ((2 ^ 64 - 1 : Nat) : Int), m, rfl,
              Or.inr ⟨hnotvalid, rfl⟩, hframe⟩
          · have hstep1 : Step ⟨env, m, grammarExitStmt, .stop⟩
                (.step ⟨env, m,
                  .ret (some (.const (.int ((2 ^ 64 - 1 : Nat) : Int)) .u64)), .stop⟩) := by
              rw [grammarExitStmt_eq]
              exact Step.iteFalse hcondF
            have hret : HaltsTo ⟨env, m,
                  .ret (some (.const (.int ((2 ^ 64 - 1 : Nat) : Int)) .u64)), .stop⟩
                (.ret (.int ((2 ^ 64 - 1 : Nat) : Int)) m) := by
              apply HaltsTo.ret
              exact Step.retSomeResume (by simp [evalExpr]) (ResumeRet.stop env m _)
            have hfin : finish env m grammarK =
                .step ⟨env, m, grammarExitStmt, .stop⟩ := rfl
            rw [hfin]
            exact HaltFrom.step (HaltsTo.step hstep1 hret)

/-- A conjunction of two integer comparisons evaluates without faulting. -/
theorem evalCond_andThen_int (env : Env) (m : Mem) (a b : Expr)
    (ha : ∃ x : Int, evalExpr env m a = .ok (.int x))
    (hb : ∃ y : Int, evalExpr env m b = .ok (.int y)) :
    ∃ c, evalCond env m (.andThen a b) = .ok c := by
  obtain ⟨x, ha⟩ := ha
  obtain ⟨y, hb⟩ := hb
  refine ⟨(!decide (x = 0)) && (!decide (y = 0)), ?_⟩
  simp only [evalCond, evalExpr, ha, hb, Val.truthy]
  cases hx : (!decide (x = 0)) <;> cases hy : (!decide (y = 0)) <;> simp_all

theorem grammar_faultless (bt : Block) (ot : Offset) (bs : Block) (os : Offset)
    (bo : Block) (oo : Offset) (cap n : Nat) (toks : List Json.Token) (m₀ : Mem) :
    ∀ (env : Env) (m : Mem) (f : Fault),
    grammarInv bt ot bs os bo oo cap n toks m₀ env m →
    evalCond env m grammarLoopCond = .error f →
    grammarOutcomePost bt ot bs os bo oo cap n toks m₀ (.fault f) := by
  intro env m f hI herr
  rcases hI with ⟨hfoot, k, sp, outn, status, stk, hk, hn, hsp, hcapenv, houtn,
    hstatusEnv, htok, hstack, houtPtr, hklen, hsp1, hstklen, hspcap, hstatus3, hdrive,
    hnodrive, houtnEq, hcells, hout⟩
  have hc1 : ∃ x : Int, evalExpr env m (.cmp .lt (.var "k" .u64) (.var "n" .u64))
      = .ok (.int x) := by
    refine ⟨(if decide ((k : Int) % (2 : Int) ^ 64 < (n : Int) % (2 : Int) ^ 64)
      then 1 else 0), ?_⟩
    simp [evalExpr, hk, hn, Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth,
      Expr.ty, Val.normalize]
  have hc2 : ∃ y : Int,
      evalExpr env m (.cmp .eq (.var "status" .u64) (.const (.int 0) .u64))
        = .ok (.int y) := by
    refine ⟨(if decide ((status : Int) = 0) then 1 else 0), ?_⟩
    simp [evalExpr, hstatusEnv, Val.compare]
  have hloop : ∃ c, evalCond env m grammarLoopCond = .ok c := by
    have h := evalCond_andThen_int env m
      (.cmp .lt (.var "k" .u64) (.var "n" .u64))
      (.cmp .eq (.var "status" .u64) (.const (.int 0) .u64)) hc1 hc2
    simpa [grammarLoopCond] using h
  have hok : evalCond env m grammarLoopCond ≠ .error f := by
    obtain ⟨c, hc⟩ := hloop
    rw [hc]; simp
  exact absurd herr hok

/-- A finite-run relation composes. -/
theorem Steps_trans {s t u : State} (h : Steps s t) (h' : Steps t u) : Steps s u := by
  induction h with
  | refl => exact h'
  | step hs _ ih => exact Steps.step hs (ih h')

/-- The loop continuation's exit step from an outcome-level `HaltFrom`. -/
theorem haltFrom_step_inv {s : State} {o : Outcome} (h : HaltFrom (.step s) o) :
    HaltsTo s o := by
  cases h with
  | step hh => exact hh

theorem get?_tail (a : GState) (tl : List GState) {j : Nat} (hj : 1 ≤ j) :
    (a :: tl).get? j = tl.get? (j - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp [List.get?]

theorem mod8_off (o k : Nat) : (o + k * 8) % 8 = o % 8 :=
  Nat.add_mul_mod_self_right o k 8

theorem off_k8_bound {os cap base k : Nat} (hlen : os + 8 * cap ≤ base) (h : k + 1 ≤ cap) :
    os + k * 8 + 8 ≤ base := by
  have h1 : k * 8 + 8 ≤ cap * 8 := by
    rw [show k * 8 + 8 = (k + 1) * 8 by rw [Nat.add_mul, Nat.one_mul]]
    exact Nat.mul_le_mul_right 8 h
  calc os + k * 8 + 8 = os + (k * 8 + 8) := Nat.add_assoc _ _ _
    _ ≤ os + cap * 8 := Nat.add_le_add_left h1 os
    _ = os + 8 * cap := by rw [Nat.mul_comm cap 8]
    _ ≤ base := hlen

theorem off_k8_canWrite {blk : Alloc} {os cap k : Nat} (h : blk.canWrite os (8 * cap) = true)
    (hk : k + 1 ≤ cap) : blk.canWrite (os + k * 8) 8 = true := by
  apply Alloc.canWrite_mono h (Nat.le_add_right os (k * 8))
  have h1 : k * 8 + 8 ≤ cap * 8 := by
    rw [show k * 8 + 8 = (k + 1) * 8 by rw [Nat.add_mul, Nat.one_mul]]
    exact Nat.mul_le_mul_right 8 hk
  calc os + k * 8 + 8 = os + (k * 8 + 8) := Nat.add_assoc _ _ _
    _ ≤ os + cap * 8 := Nat.add_le_add_left h1 os
    _ = os + 8 * cap := by rw [Nat.mul_comm cap 8]

theorem grammarInv_mk {bt : Block} {ot : Offset} {bs : Block} {os : Offset}
    {bo : Block} {oo : Offset} {cap n : Nat} {toks : List Json.Token} {m₀ : Mem}
    {env : Env} {m : Mem}
    (hfoot : grammarFootprint bt ot bs os bo oo cap n toks m₀ m)
    {k sp outn status : Nat} {stk : List GState}
    (h1 : env "k" = some (.int (k : Int))) (h2 : env "n" = some (.int (n : Int)))
    (h3 : env "sp" = some (.int (sp : Int))) (h4 : env "cap" = some (.int (cap : Int)))
    (h5 : env "outn" = some (.int (outn : Int)))
    (h6 : env "status" = some (.int (status : Int)))
    (h7 : env "tok" = some (.ptr bt ot)) (h8 : env "stack" = some (.ptr bs os))
    (h9 : env "out" = some (.ptr bo oo))
    (h10 : k ≤ n) (h11 : 1 ≤ sp) (h12 : stk.length = sp) (h13 : sp ≤ cap)
    (h14 : status = 0 ∨ status = 1 ∨ status = 2)
    (h15 : status = 0 ↔ drive cap [.docValue] (tapeKinds (toks.take k)) = some stk)
    (h16 : status ≠ 0 → drive cap [.docValue] (tapeKinds (toks.take k)) = none)
    (h17 : outn = (structTokens (toks.take k)).length)
    (h18 : ∀ (j : Nat) (s : GState), j < sp → stk.get? j = some s →
      m.load .u64 bs (os + 8 * (sp - 1 - j)) = .ok (.int (stateCode s : Int)))
    (h19 : ∀ (j : Nat) (tk : Json.Token), j < outn →
      (structTokens (toks.take k)).get? j = some tk →
      m.load .u64 bo (oo + 8 * j) =
        .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int))) :
    grammarInv bt ot bs os bo oo cap n toks m₀ env m :=
  ⟨hfoot, k, sp, outn, status, stk, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19⟩

/-- The last part of a live loop pass (`status = 0`). -/
theorem grammar_pass_live (bt : Block) (ot : Offset) (bs : Block) (os : Offset)
    (bo : Block) (oo : Offset) (cap n : Nat) (toks : List Json.Token) (m₀ : Mem)
    {env : Env} {m : Mem} {k : Nat} {env0 : Env} {m0 : Mem}
    (hsteps : Steps ⟨env, m, grammarLoopBody, grammarLoopK⟩ ⟨env0, m0, sK, grammarLoopK⟩)
    (hkn : k < n) (hk64 : k < 2 ^ 64) (hn64 : n < 2 ^ 64)
    (hkEnv : env "k" = some (.int (k : Int))) (hnEnv : env "n" = some (.int (n : Int)))
    (hkm : env0 "k" = some (.int (k : Int))) (hnm : env0 "n" = some (.int (n : Int)))
    (hstatus0 : (env0.update "k" (.int ((k + 1 : Nat) : Int))) "status"
      = some (.int (0 : Int)))
    (hI : grammarInv bt ot bs os bo oo cap n toks m₀
      (env0.update "k" (.int ((k + 1 : Nat) : Int))) m0) :
    (∃ env' m', grammarInv bt ot bs os bo oo cap n toks m₀ env' m' ∧
      evalCond env' m' grammarLoopCond = .ok true ∧
      grammarVariant env' m' < grammarVariant env m ∧
      Steps ⟨env, m, grammarLoopBody, grammarLoopK⟩ ⟨env', m', grammarLoopBody, grammarLoopK⟩)
    ∨ (∃ o, grammarOutcomePost bt ot bs os bo oo cap n toks m₀ o ∧
      HaltsTo ⟨env, m, grammarLoopBody, grammarLoopK⟩ o) := by
  let envE : Env := env0.update "k" (.int ((k + 1 : Nat) : Int))
  have hIE : grammarInv bt ot bs os bo oo cap n toks m₀ envE m0 := hI
  have hkE : envE "k" = some (.int ((k + 1 : Nat) : Int)) := by simp [envE, Env.update]
  have hnE : envE "n" = some (.int (n : Int)) := by simp [envE, Env.update, hnm]
  have hinc : evalExpr env0 m0 (.arith .add (.var "k" .u64) (.const (.int 1) .u64) .u64)
      = .ok (.int ((k + 1 : Nat) : Int)) := by
    have h := eval_u64_add env0 m0 (.var "k" .u64) (.const (.int 1) .u64) (k : Int) 1
      (by simp [evalExpr, hkm]) (by simp [evalExpr]) (by omega) (by exact_mod_cast hk64)
      (by omega) (by decide)
    have h' : ((k : Int) + 1) % 2 ^ 64 = ((k + 1 : Nat) : Int) := by
      rw [show ((k : Int) + 1) = ((k + 1 : Nat) : Int) by omega]
      exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast (by omega : k + 1 < 2 ^ 64))
    rw [h'] at h
    exact h
  have hcondE := loopCond_eval envE m0 (k + 1) n 0 hkE hnE hstatus0
  by_cases hlt : k + 1 < n
  · have hmk : ((k + 1 : Nat) : Int) % 18446744073709551616 = ((k + 1 : Nat) : Int) := by
      simpa using nat_mod_2_64 (k + 1) (by omega)
    have hmn : (n : Int) % 18446744073709551616 = (n : Int) := by
      simpa using nat_mod_2_64 n hn64
    have h1 : decide (((k + 1 : Nat) : Int) % 18446744073709551616
        < (n : Int) % 18446744073709551616) = true := by
      rw [decide_eq_true_eq, hmk, hmn]
      exact_mod_cast hlt
    have hcondT : evalCond envE m0 grammarLoopCond = .ok true := by
      rw [hcondE, h1]
      simp
    refine Or.inl ⟨envE, m0, hIE, hcondT, ?_, ?_⟩
    · have hv1 : grammarVariant envE m0 = n - (k + 1) := grammarVariant_eq envE m0 hkE hnE
      have hv0 : grammarVariant env m = n - k := grammarVariant_eq env m hkEnv hnEnv
      rw [hv1, hv0]
      omega
    · exact Steps_trans hsteps
        (Steps.step (Step.assignLocal hinc (Resume.loopTrue hcondT)) (Steps.refl _))
  · have hmk : ((k + 1 : Nat) : Int) % 18446744073709551616 = ((k + 1 : Nat) : Int) := by
      simpa using nat_mod_2_64 (k + 1) (by omega)
    have hmn : (n : Int) % 18446744073709551616 = (n : Int) := by
      simpa using nat_mod_2_64 n hn64
    have h1 : decide (((k + 1 : Nat) : Int) % 18446744073709551616
        < (n : Int) % 18446744073709551616) = false := by
      rw [decide_eq_false_iff_not, hmk, hmn]
      intro hcon
      exact hlt (by exact_mod_cast hcon)
    have hcondF : evalCond envE m0 grammarLoopCond = .ok false := by
      rw [hcondE, h1]
      simp
    have hstepE : Step ⟨env0, m0, sK, grammarLoopK⟩
        (.step ⟨envE, m0, grammarExitStmt, .stop⟩) :=
      Step.assignLocal hinc (Resume.loopFalse hcondF (Resume_finish envE m0 grammarK))
    obtain ⟨o, hpost, hhalt⟩ := grammar_exit bt ot bs os bo oo cap n toks m₀ envE m0 hIE hcondF
    have hh : HaltsTo ⟨envE, m0, grammarExitStmt, .stop⟩ o := haltFrom_step_inv hhalt
    exact Or.inr ⟨o, hpost, Steps.sound hsteps (HaltsTo.step hstepE hh)⟩

/-- The last part of a stopped loop pass (`status ≠ 0`). -/
theorem grammar_pass_stop (bt : Block) (ot : Offset) (bs : Block) (os : Offset)
    (bo : Block) (oo : Offset) (cap n : Nat) (toks : List Json.Token) (m₀ : Mem)
    {env : Env} {m : Mem} {k : Nat} {env0 : Env} {m0 : Mem} {status0 : Nat}
    (hsteps : Steps ⟨env, m, grammarLoopBody, grammarLoopK⟩ ⟨env0, m0, sK, grammarLoopK⟩)
    (hk64 : k < 2 ^ 64) (hn64 : n < 2 ^ 64) (hcap1 : 1 ≤ cap)
    (hkm : env0 "k" = some (.int (k : Int))) (hnm : env0 "n" = some (.int (n : Int)))
    (hstatus0 : (env0.update "k" (.int ((k + 1 : Nat) : Int))) "status"
      = some (.int (status0 : Int)))
    (hne : status0 ≠ 0)
    (hdrive0 : drive cap [.docValue] (tapeKinds (toks.take (k + 1))) = none)
    (hklen : toks.length = n) (hk1n : k + 1 ≤ n)
    (hframe : ∀ (b' : Block) (j : Offset), b' ≠ bs → b' ≠ bo →
      m0.cell? b' j = m₀.cell? b' j) :
    (∃ env' m', grammarInv bt ot bs os bo oo cap n toks m₀ env' m' ∧
      evalCond env' m' grammarLoopCond = .ok true ∧
      grammarVariant env' m' < grammarVariant env m ∧
      Steps ⟨env, m, grammarLoopBody, grammarLoopK⟩ ⟨env', m', grammarLoopBody, grammarLoopK⟩)
    ∨ (∃ o, grammarOutcomePost bt ot bs os bo oo cap n toks m₀ o ∧
      HaltsTo ⟨env, m, grammarLoopBody, grammarLoopK⟩ o) := by
  let envE : Env := env0.update "k" (.int ((k + 1 : Nat) : Int))
  have hkE : envE "k" = some (.int ((k + 1 : Nat) : Int)) := by simp [envE, Env.update]
  have hinc : evalExpr env0 m0 (.arith .add (.var "k" .u64) (.const (.int 1) .u64) .u64)
      = .ok (.int ((k + 1 : Nat) : Int)) := by
    have h := eval_u64_add env0 m0 (.var "k" .u64) (.const (.int 1) .u64) (k : Int) 1
      (by simp [evalExpr, hkm]) (by simp [evalExpr]) (by omega) (by exact_mod_cast hk64)
      (by omega) (by decide)
    have h' : ((k : Int) + 1) % 2 ^ 64 = ((k + 1 : Nat) : Int) := by
      rw [show ((k : Int) + 1) = ((k + 1 : Nat) : Int) by omega]
      exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast (by omega : k + 1 < 2 ^ 64))
    rw [h'] at h
    exact h
  have h2 : decide (((status0 : Nat) : Int) = 0) = false := by
    rw [decide_eq_false_iff_not]
    intro hcon
    exact hne (by omega)
  have hnE : envE "n" = some (.int (n : Int)) := by simp [envE, Env.update, hnm]
  have hcondE := loopCond_eval envE m0 (k + 1) n status0 hkE hnE hstatus0
  have hcondF : evalCond envE m0 grammarLoopCond = .ok false := by
    rw [hcondE, h2]
    simp
  have hstepE : Step ⟨env0, m0, sK, grammarLoopK⟩
      (.step ⟨envE, m0, grammarExitStmt, .stop⟩) :=
    Step.assignLocal hinc (Resume.loopFalse hcondF (Resume_finish envE m0 grammarK))
  have hnoneAll : drive cap [.docValue] (tapeKinds toks) = none :=
    drive_none_of_take_none hk1n hklen hdrive0
  have hnotvalid : ¬ (StructValid (tapeKinds toks) ∧ depth (tapeKinds toks) < cap) :=
    not_valid_of_drive_none hcap1 hnoneAll
  have hstatusE : envE "status" = some (.int (status0 : Int)) := by
    simpa [envE] using hstatus0
  obtain ⟨o, hpost, hhalt⟩ := grammar_exit_refuse bt ot bs os bo oo cap n toks m₀
    envE m0 hstatusE hne hframe hnotvalid
  have hh : HaltsTo ⟨envE, m0, grammarExitStmt, .stop⟩ o := haltFrom_step_inv hhalt
  exact Or.inr ⟨o, hpost, Steps.sound hsteps (HaltsTo.step hstepE hh)⟩

theorem off_one_mul (sp : Nat) (h : 1 ≤ sp) : (sp - 1) * 8 + 8 = sp * 8 := by
  have h1 : (sp - 1) * 8 + 8 = ((sp - 1) + 1) * 8 := by rw [Nat.add_mul, Nat.one_mul]
  rw [h1, Nat.sub_add_cancel h]

theorem off_sub_le {sp j : Nat} (hj : 1 ≤ j) (hjs : j ≤ sp) : sp - j + 1 ≤ sp := by
  have h := Nat.add_le_add_left hj (sp - j)
  rw [Nat.sub_add_cancel hjs] at h
  exact h

theorem off_sub_le_pred {sp j : Nat} (hj : 2 ≤ j) (hjs : j ≤ sp) :
    sp - j + 1 ≤ sp - 1 := by
  have hsp2 : 2 ≤ sp := Nat.le_trans hj hjs
  have h2 : sp - j + (j - 1) = sp - 1 := by omega
  have h := Nat.add_le_add_left (show 1 ≤ j - 1 by omega) (sp - j)
  rw [h2] at h
  exact h

theorem stepState_push_kindTag_lt {s : GState} {k : Json.Kind} {t c : GState}
    (h : stepState s k = some (.push t c)) : kindTag k < 6 := by
  cases s <;> cases k <;>
    (simp [stepState, stepDocValue, stepDocDone, stepArrFirst, stepArrNext, stepArrAfter,
      stepObjFirst, stepObjNext, stepObjColon, stepObjValue, stepObjAfter] at h ⊢; try decide)

theorem stepState_pop_kindTag_lt {s : GState} {k : Json.Kind}
    (h : stepState s k = some .pop) : kindTag k < 6 := by
  cases s <;> cases k <;>
    (simp [stepState, stepDocValue, stepDocDone, stepArrFirst, stepArrNext, stepArrAfter,
      stepObjFirst, stepObjNext, stepObjColon, stepObjValue, stepObjAfter] at h ⊢; try decide)

set_option maxRecDepth 1000000 in
theorem grammar_pass (bt : Block) (ot : Offset) (bs : Block) (os : Offset)
    (bo : Block) (oo : Offset) (cap n : Nat) (toks : List Json.Token) (m₀ : Mem) :
    ∀ (env : Env) (m : Mem), grammarInv bt ot bs os bo oo cap n toks m₀ env m →
    evalCond env m grammarLoopCond = .ok true →
    (∃ env' m', grammarInv bt ot bs os bo oo cap n toks m₀ env' m' ∧
      evalCond env' m' grammarLoopCond = .ok true ∧
      grammarVariant env' m' < grammarVariant env m ∧
      Steps ⟨env, m, grammarLoopBody, grammarLoopK⟩ ⟨env', m', grammarLoopBody, grammarLoopK⟩)
    ∨ (∃ o, grammarOutcomePost bt ot bs os bo oo cap n toks m₀ o ∧
      HaltsTo ⟨env, m, grammarLoopBody, grammarLoopK⟩ o) := by
  intro env m hI hcond
  rcases hI with ⟨hfoot, k, sp, outn, status, stk, hk, hn, hsp, hcapenv, houtn, hstatusEnv,
    htok, hstack, houtPtr, hklen, hsp1, hstklen, hspcap, hstatus3, hdrive, hnodrive,
    houtnEq, hcells, hout⟩
  have hfootKeep : grammarFootprint bt ot bs os bo oo cap n toks m₀ m := hfoot
  rcases hfoot with ⟨hlen, hn30, hcap64, halOs, halOo, hne1, hne2, hne3, htape, hstkblk,
    houtblk, hframe⟩
  obtain ⟨blk, hblk, hblksize, hblkwr⟩ := hstkblk
  obtain ⟨blkOut, hblkOut, hblkOutSize, hblkOutWr⟩ := houtblk
  have hcondE := loopCond_eval env m k n status hk hn hstatusEnv
  rw [hcondE] at hcond
  simp only [Except.ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨hkl, hs0⟩ := hcond
  have hstatus0 : status = 0 := by exact_mod_cast hs0
  have hk64 : k < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hkn : k < n := by
    have hmk : (k : Int) % 18446744073709551616 = (k : Int) := by
      simpa using nat_mod_2_64 k hk64
    have hmn : (n : Int) % 18446744073709551616 = (n : Int) := by
      simpa using nat_mod_2_64 n hn64
    rw [hmk, hmn] at hkl
    exact_mod_cast hkl
  have hcap1 : 1 ≤ cap := by omega
  have hsp64 : sp < 2 ^ 64 := by omega
  have hkl' : k < toks.length := by omega
  obtain ⟨tk, hgetk, hstart, hstop, hloadk⟩ := htape k (by omega)
  obtain ⟨s, hsget⟩ : ∃ s, stk.get? 0 = some s := by
    cases stk with
    | nil => simp at hstklen; omega
    | cons a as => exact ⟨a, by simp [List.get?]⟩
  obtain ⟨tl, hstkEq⟩ : ∃ tl, stk = s :: tl := by
    cases stk with
    | nil => simp [List.get?] at hsget
    | cons a as =>
        have ha : a = s := by simpa [List.get?] using hsget
        exact ⟨as, by simp [ha]⟩
  subst hstkEq
  have hloadTop : m.load .u64 bs (os + 8 * (sp - 1)) = .ok (.int (stateCode s : Int)) := by
    have h := hcells 0 s (by omega) (by simp [List.get?])
    simpa using h
  have hread : evalExpr env m tokLoad = .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)) := by
    obtain ⟨blkTok, hblkTok, hboundTok⟩ := load_u64_bounds hloadk
    have h1 := eval_ptr_cell env m blkTok bt ot "tok" (.var "k" .u64) k htok
      (by simp [evalExpr, hk]) (interpret_u64_of_lt hk64) hblkTok (by
        rw [Nat.mul_comm k 8]
        exact Nat.le_trans (Nat.le_add_right _ 8) hboundTok)
    have h2 : ot + k * 8 = ot + 8 * k := by rw [Nat.mul_comm k 8]
    rw [h2] at h1
    exact h1.trans hloadk
  let env1 : Env := env.update "rec" (.int (encodeRecord tk.kind tk.start tk.stop : Int))
  have hstackTop : evalExpr env1 m stackTopLoad = .ok (.int (stateCode s : Int)) := by
    have hsub := eval_u64_sub_one env1 m "sp" sp (by simp [env1, Env.update, hsp]) hsp1 hsp64
    have h := eval_ptr_cell env1 m blk bs os "stack"
      (.arith .sub (.var "sp" .u64) (.const (.int 1) .u64) .u64) (sp - 1)
      (by simp [env1, Env.update, hstack]) hsub
      (by simpa [Expr.ty] using interpret_u64_of_lt (by omega : sp - 1 < 2 ^ 64))
      hblk (by
        rw [Nat.mul_comm (sp - 1) 8]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (by omega)) os)
          hblksize)
    have harg : os + (sp - 1) * 8 = os + 8 * (sp - 1 - 0) := by
      rw [Nat.mul_comm (sp - 1) 8, Nat.sub_zero]
    rw [harg] at h
    exact h.trans hloadTop
  let env2 : Env := env1.update "st" (.int (stateCode s : Int))
  have htagE : evalExpr env2 m (.arith .mod (.var "rec" .u64) (.const (.int 16) .u64) .u64)
      = .ok (.int (kindTag tk.kind : Int)) := by
    have hrec2 : env2 "rec" = some (.int (encodeRecord tk.kind tk.start tk.stop : Int)) := by
      simp [env2, env1, Env.update]
    have h := eval_u64_mod16 env2 m (.var "rec" .u64) (encodeRecord tk.kind tk.start tk.stop)
      (by simp [evalExpr, hrec2]) (encodeRecord_lt tk.kind hstart hstop)
    rwa [encodeRecord_mod] at h
  let env3 : Env := env2.update "tag" (.int (kindTag tk.kind : Int))
  have hsteps0 : Steps ⟨env, m, grammarLoopBody, grammarLoopK⟩
      ⟨env3, m, sExtern, .seq r4 grammarLoopK⟩ :=
    Steps.step Step.seq
      (Steps.step (Step.assignLocal hread (Resume.seq _ _ _ _))
        (Steps.step Step.seq
          (Steps.step (Step.assignLocal hstackTop (Resume.seq _ _ _ _))
            (Steps.step Step.seq
              (Steps.step (Step.assignLocal htagE (Resume.seq _ _ _ _))
                (Steps.step Step.seq (Steps.refl _)))))))
  cases hstep : stepState s tk.kind with
  | none =>
      let vres : Int := 0
      let env4 : Env := env3.update "res" (.int vres)
      let env5 : Env := env4.update "act" (.int 0)
      let env6 : Env := env5.update "newst" (.int 0)
      let env7 : Env := env6.update "child" (.int 0)
      let env8 : Env := env7.update "status" (.int 1)
      have hargs : evalExprs env3 m [(.var "st" .u64), (.var "tag" .u64)]
          = .ok [.int (stateCode s), .int (kindTag tk.kind : Int)] :=
        evalExprs_pair env3 m _ _ _ _
          (by simp [evalExpr, env3, env2, Env.update])
          (by simp [evalExpr, env3, Env.update])
      have hexec : grammarStepKernel.exec [.int (stateCode s), .int (kindTag tk.kind : Int)] m
          = .ok (.int vres) m := by
        simp [grammarStepKernel, stepTag_stateCode, hstep, vres]
      have hstepExt : Step ⟨env3, m, sExtern, .seq r4 grammarLoopK⟩
          (.step ⟨env4, m, r4, grammarLoopK⟩) :=
        Step.extern hargs (by rfl) hexec (Resume.seq _ _ _ _)
      have hact : evalExpr env4 m
          (.arith .mod (.var "res" .u64) (.const (.int 4) .u64) .u64) = .ok (.int 0) := by
        have h := eval_u64_mod4 env4 m (.var "res" .u64) 0
          (by simp [evalExpr, env4, Env.update, vres]) (by decide)
        simpa using h
      have hnewst : evalExpr env5 m
          (.arith .mod (.arith .div (.var "res" .u64) (.const (.int 4) .u64) .u64)
            (.const (.int 16) .u64) .u64) = .ok (.int 0) := by
        have h := eval_u64_div4_mod16 env5 m (.var "res" .u64) 0
          (by simp [evalExpr, env5, env4, Env.update, vres]) (by decide)
        simpa using h
      have hchild : evalExpr env6 m
          (.arith .div (.var "res" .u64) (.const (.int 64) .u64) .u64) = .ok (.int 0) := by
        have h := eval_u64_div64 env6 m (.var "res" .u64) 0
          (by simp [evalExpr, env6, env5, env4, Env.update, vres]) (by decide)
        simpa using h
      have hcondAct1 : evalCond env7 m
          (.cmp .eq (.var "act" .u64) (.const (.int 1) .u64)) = .ok false := by
        have h := evalCond_eq_const env7 m "act" 0 1
          (by simp [env7, env6, env5, Env.update])
        simpa using h
      have hcondAct2 : evalCond env7 m
          (.cmp .eq (.var "act" .u64) (.const (.int 2) .u64)) = .ok false := by
        have h := evalCond_eq_const env7 m "act" 0 2
          (by simp [env7, env6, env5, Env.update])
        simpa using h
      have hcondAct3 : evalCond env7 m
          (.cmp .eq (.var "act" .u64) (.const (.int 3) .u64)) = .ok false := by
        have h := evalCond_eq_const env7 m "act" 0 3
          (by simp [env7, env6, env5, Env.update])
        simpa using h
      have hdispatch : Steps ⟨env7, m, grammarDispatch, .seq r8 grammarLoopK⟩
          ⟨env8, m, r8, grammarLoopK⟩ :=
        Steps.step (Step.iteFalse hcondAct1)
          (Steps.step (Step.iteFalse hcondAct2)
            (Steps.step (Step.iteFalse hcondAct3)
              (Steps.step (Step.assignLocal (by rfl) (Resume.seq _ _ _ _))
                (Steps.refl _))))
      have hcondEmit : evalCond env8 m
          (.andThen (.cmp .eq (.var "status" .u64) (.const (.int 0) .u64))
            (.cmp .lt (.var "tag" .u64) (.const (.int 6) .u64))) = .ok false :=
        evalCond_emit_ne env8 m 1 (by simp [env8, env7, Env.update]) (by decide)
      have hemit : Steps ⟨env8, m, r8, grammarLoopK⟩
          ⟨env8, m, sK, grammarLoopK⟩ :=
        Steps.step Step.seq
          (Steps.step (Step.iteFalse hcondEmit)
            (Steps.step (Step.skip (Resume.seq _ _ _ _)) (Steps.refl _)))
      have hsteps : Steps ⟨env, m, grammarLoopBody, grammarLoopK⟩ ⟨env8, m, sK, grammarLoopK⟩ :=
        Steps_trans hsteps0
          (Steps_trans (Steps.step hstepExt (Steps.step Step.seq
              (Steps.step (Step.assignLocal hact (Resume.seq _ _ _ _))
                (Steps.step Step.seq
                  (Steps.step (Step.assignLocal hnewst (Resume.seq _ _ _ _))
                    (Steps.step Step.seq
                      (Steps.step (Step.assignLocal hchild (Resume.seq _ _ _ _))
                        (Steps.step Step.seq hdispatch))))))))
            hemit)
      have hdrive0 : drive cap [.docValue] (tapeKinds (toks.take (k + 1))) = none := by
        rw [tapeKinds_take_succ hgetk, drive_append, hdrive.mp hstatus0]
        simp [drive_singleton, stepStk, hstep]
      have hkm : env8 "k" = some (.int (k : Int)) := by
        simp [env8, env7, env6, env5, env4, env3, env2, env1, Env.update, hk]
      have hnm : env8 "n" = some (.int (n : Int)) := by
        simp [env8, env7, env6, env5, env4, env3, env2, env1, Env.update, hn]
      have hstatusSt : (env8.update "k" (.int ((k + 1 : Nat) : Int))) "status"
          = some (.int (1 : Int)) := by
        simp [env8, Env.update]
      exact grammar_pass_stop bt ot bs os bo oo cap n toks m₀ hsteps hk64 hn64 hcap1 hkm hnm
        hstatusSt (by decide) hdrive0 hlen (by omega) hframe
  | some act =>
      cases act with
      | replace t' =>
          let resv : Nat := packTrans 1 (stateCode t') 0
          let env4 : Env := env3.update "res" (.int (resv : Int))
          let env5 : Env := env4.update "act" (.int 1)
          let env6 : Env := env5.update "newst" (.int (stateCode t'))
          let env7 : Env := env6.update "child" (.int 0)
          have hresv_lt : resv < 2 ^ 64 :=
            packTrans_lt 1 (stateCode t') 0 (by decide) (stateCode_lt t') (by decide)
          have hunp := packTrans_unpack 1 (stateCode t') 0 (by decide) (stateCode_lt t')
          have hargs : evalExprs env3 m [(.var "st" .u64), (.var "tag" .u64)]
              = .ok [.int (stateCode s), .int (kindTag tk.kind : Int)] :=
            evalExprs_pair env3 m _ _ _ _
              (by simp [evalExpr, env3, env2, Env.update])
              (by simp [evalExpr, env3, Env.update])
          have hexec : grammarStepKernel.exec [.int (stateCode s), .int (kindTag tk.kind : Int)] m
              = .ok (.int (resv : Int)) m := by
            simp [grammarStepKernel, stepTag_stateCode, hstep, resv, packTriple]
          have hstepExt : Step ⟨env3, m, sExtern, .seq r4 grammarLoopK⟩
              (.step ⟨env4, m, r4, grammarLoopK⟩) :=
            Step.extern hargs (by rfl) hexec (Resume.seq _ _ _ _)
          have hactE : evalExpr env4 m
              (.arith .mod (.var "res" .u64) (.const (.int 4) .u64) .u64) = .ok (.int 1) := by
            have h := eval_u64_mod4 env4 m (.var "res" .u64) resv
              (by simp [evalExpr, env4, Env.update, resv]) hresv_lt
            rw [hunp.1] at h
            simpa using h
          have hnewstE : evalExpr env5 m
              (.arith .mod (.arith .div (.var "res" .u64) (.const (.int 4) .u64) .u64)
                (.const (.int 16) .u64) .u64) = .ok (.int (stateCode t')) := by
            have h := eval_u64_div4_mod16 env5 m (.var "res" .u64) resv
              (by simp [evalExpr, env5, env4, Env.update, resv]) hresv_lt
            rw [hunp.2.1] at h
            simpa using h
          have hchildE : evalExpr env6 m
              (.arith .div (.var "res" .u64) (.const (.int 64) .u64) .u64) = .ok (.int 0) := by
            have h := eval_u64_div64 env6 m (.var "res" .u64) resv
              (by simp [evalExpr, env6, env5, env4, Env.update, resv]) hresv_lt
            rw [hunp.2.2] at h
            simpa using h
          have hcond1T : evalCond env7 m
              (.cmp .eq (.var "act" .u64) (.const (.int 1) .u64)) = .ok true := by
            have h := evalCond_eq_const env7 m "act" 1 1
              (by simp [env7, env6, env5, Env.update])
            simpa using h
          have hstack7 : env7 "stack" = some (.ptr bs os) := by
            simp [env7, env6, env5, env4, env3, env2, env1, Env.update, hstack]
          have hsp7 : env7 "sp" = some (.int (sp : Int)) := by
            simp [env7, env6, env5, env4, env3, env2, env1, Env.update, hsp]
          have heNewst : evalExpr env7 m (.var "newst" .u64) = .ok (.int (stateCode t')) := by
            simp [evalExpr, env7, env6, Env.update]
          have hstore1 : storeLValue env7 m
              (.index (.var "stack" (.ptr .u64))
                (.arith .sub (.var "sp" .u64) (.const (.int 1) .u64) .u64) .u64)
              (.int (stateCode t')) =
              .ok (storedU64 m blk bs (os + (sp - 1) * 8) (stateCode t' : Int)) :=
            store_ptr_cell env7 m blk bs os "stack"
              (.arith .sub (.var "sp" .u64) (.const (.int 1) .u64) .u64) (sp - 1) (stateCode t')
              hstack7
              (eval_u64_sub_one env7 m "sp" sp hsp7 hsp1 hsp64)
              (by simpa [Expr.ty] using interpret_u64_of_lt (by omega : sp - 1 < 2 ^ 64))
              hblk (off_k8_bound hblksize (by omega : sp - 1 + 1 ≤ cap))
              (by rw [mod8_off, halOs])
              (off_k8_canWrite hblkwr (by omega : sp - 1 + 1 ≤ cap))
          let m1 : Mem := storedU64 m blk bs (os + (sp - 1) * 8) (stateCode t' : Int)
          have hdispatch : Steps ⟨env7, m, grammarDispatch, .seq r8 grammarLoopK⟩
              ⟨env7, m1, r8, grammarLoopK⟩ :=
            Steps.step (Step.iteTrue hcond1T)
              (Steps.step (Step.assignHeap heNewst hstore1 (Resume.seq _ _ _ _))
                (Steps.refl _))
          have hstatus7 : env7 "status" = some (.int (0 : Int)) := by
            simp [env7, env6, env5, env4, env3, env2, env1, Env.update, hstatusEnv, hstatus0]
          have htag7 : env7 "tag" = some (.int (kindTag tk.kind : Int)) := by
            simp [env7, env6, env5, env4, env3, env2, Env.update]
          have heRec : evalExpr env7 m1 (.var "rec" .u64)
              = .ok (.int (encodeRecord tk.kind tk.start tk.stop)) := by
            simp [evalExpr, env7, env6, env5, env4, env3, env2, env1, Env.update]
          have hdriveK : drive cap [.docValue] (tapeKinds (toks.take k)) = some (s :: tl) :=
            hdrive.mp hstatus0
          have hdriveSucc : drive cap [.docValue] (tapeKinds (toks.take (k + 1)))
              = some (t' :: tl) := by
            rw [tapeKinds_take_succ hgetk, drive_append, hdriveK]
            simp only [Option.bind_some]
            rw [drive_singleton]
            simp [stepStk, hstep, applyAction]
          have hcellsBase : ∀ (j : Nat) (sj : GState), j < sp → (t' :: tl).get? j = some sj →
              m1.load .u64 bs (os + 8 * (sp - 1 - j)) = .ok (.int (stateCode sj)) := by
            intro j sj hj hget
            dsimp only [m1]
            by_cases hj0 : j = 0
            · subst hj0
              have hsj : sj = t' := by
                have hh : (t' :: tl).get? 0 = some sj := hget
                simp [List.get?] at hh
                exact hh.symm
              rw [hsj]
              have hb : os + (sp - 1) * 8 + 8 ≤ blk.size :=
                off_k8_bound hblksize (by omega : sp - 1 + 1 ≤ cap)
              have hal : (os + (sp - 1) * 8) % 8 = 0 := by rw [mod8_off, halOs]
              have hload := storedU64_load (m := m) (blk := blk) (b := bs)
                (o := os + (sp - 1) * 8) (w := (stateCode t' : Int)) hblk hb hal
                (by have := stateCode_lt t'; omega)
                (by have := stateCode_lt t'; omega)
              simp only [Nat.sub_zero]
              rw [show os + 8 * (sp - 1) = os + (sp - 1) * 8 by rw [Nat.mul_comm]]
              exact hload
            · have hj1 : 1 ≤ j := by omega
              have hgettail : tl.get? (j - 1) = some sj := by
                have h := hget
                rw [get?_tail t' tl hj1] at h
                exact h
              have hgetold : (s :: tl).get? j = some sj := by
                rw [get?_tail s tl hj1]
                exact hgettail
              have hold := hcells j sj hj hgetold
              have hdisj : os + 8 * (sp - 1 - j) + 8 ≤ os + (sp - 1) * 8 := by
                have hsub : sp - 1 - j + 1 ≤ sp - 1 := by omega
                have h8 : 8 * (sp - 1 - j + 1) ≤ 8 * (sp - 1) :=
                  Nat.mul_le_mul_left 8 hsub
                have hmul : 8 * (sp - 1 - j + 1) = 8 * (sp - 1 - j) + 8 := by
                  rw [Nat.mul_add, Nat.mul_one]
                calc os + 8 * (sp - 1 - j) + 8
                    = os + (8 * (sp - 1 - j) + 8) := by rw [Nat.add_assoc]
                  _ = os + 8 * (sp - 1 - j + 1) := by rw [← hmul]
                  _ ≤ os + 8 * (sp - 1) := Nat.add_le_add_left h8 os
                  _ = os + (sp - 1) * 8 := by rw [Nat.mul_comm]
              rw [storedU64_load_disjoint (m := m) (blk := blk) (b := bs)
                (o := os + (sp - 1) * 8) (w := (stateCode t' : Int)) (c := .u64)
                (o' := os + 8 * (sp - 1 - j)) hblk (Or.inl hdisj)]
              exact hold
          have houtn_le_k : outn ≤ k := by
            have h1 : (structTokens (toks.take k)).length ≤ (toks.take k).length :=
              List.length_filter_le _ _
            have h2 : (toks.take k).length ≤ k := by
              rw [List.length_take]
              omega
            rw [houtnEq]
            omega
          have houtn_lt_n : outn < n := by
            have hkl'' : k < toks.length := by omega
            omega
          have houtn_lt : outn < 2 ^ 64 := by omega
          have hfoot1 : grammarFootprint bt ot bs os bo oo cap n toks m₀ m1 :=
            footprint_store_stack hfootKeep hblk (os + (sp - 1) * 8) (stateCode t' : Int)
          have htl : tl.length = sp - 1 := by
            have h := hstklen
            simp [List.length_cons] at h
            omega
          have h12 : (t' :: tl).length = sp := by
            simp [List.length_cons]
            omega
          by_cases hlt6 : kindTag tk.kind < 6
          · have hcondEmitT : evalCond env7 m1
                (.andThen (.cmp .eq (.var "status" .u64) (.const (.int 0) .u64))
                  (.cmp .lt (.var "tag" .u64) (.const (.int 6) .u64))) = .ok true := by
              have h := evalCond_emit_zero env7 m1 (kindTag tk.kind) hstatus7 htag7
                (by have h := kindTag_lt tk.kind; omega)
              rw [decide_eq_true_eq.mpr hlt6] at h
              simpa using h
            have hout7 : env7 "out" = some (.ptr bo oo) := by
              simp [env7, env6, env5, env4, env3, env2, env1, Env.update, houtPtr]
            have houtn7 : env7 "outn" = some (.int (outn : Int)) := by
              simp [env7, env6, env5, env4, env3, env2, env1, Env.update, houtn]
            have hblkOut1 : m1.blocks bo = some blkOut := by
              dsimp only [m1]
              rw [storedU64_blocks_other (Ne.symm hne3)]
              exact hblkOut
            have hstoreOut : storeLValue env7 m1
                (.index (.var "out" (.ptr .u64)) (.var "outn" .u64) .u64)
                (.int (encodeRecord tk.kind tk.start tk.stop)) =
                .ok (storedU64 m1 blkOut bo (oo + outn * 8)
                  (encodeRecord tk.kind tk.start tk.stop : Int)) :=
              store_ptr_cell env7 m1 blkOut bo oo "out" (.var "outn" .u64) outn
                (encodeRecord tk.kind tk.start tk.stop)
                hout7
                (by simp [evalExpr, env7, env6, env5, env4, env3, env2, env1, Env.update, houtn])
                (by simpa [Expr.ty] using interpret_u64_of_lt houtn_lt)
                hblkOut1
                (off_k8_bound hblkOutSize (by omega : outn + 1 ≤ n))
                (by rw [mod8_off, halOo])
                (off_k8_canWrite hblkOutWr (by omega : outn + 1 ≤ n))
            let m3 : Mem := storedU64 m1 blkOut bo (oo + outn * 8)
              (encodeRecord tk.kind tk.start tk.stop : Int)
            let env9 : Env := env7.update "outn" (.int ((outn + 1 : Nat) : Int))
            have houtnInc : evalExpr env7 m3
                (.arith .add (.var "outn" .u64) (.const (.int 1) .u64) .u64)
                = .ok (.int ((outn + 1 : Nat) : Int)) := by
              have h := eval_u64_add env7 m3 (.var "outn" .u64) (.const (.int 1) .u64) (outn : Int) 1
                (by simp [evalExpr, env7, env6, env5, env4, env3, env2, env1, Env.update, houtn])
                (by simp [evalExpr]) (by omega) (by exact_mod_cast houtn_lt) (by omega) (by decide)
              have h' : ((outn : Int) + 1) % 2 ^ 64 = ((outn + 1 : Nat) : Int) := by
                rw [show ((outn : Int) + 1) = ((outn + 1 : Nat) : Int) by omega]
                exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast (by omega : outn + 1 < 2 ^ 64))
              rw [h'] at h
              exact h
            have hemit : Steps ⟨env7, m1, r8, grammarLoopK⟩ ⟨env9, m3, sK, grammarLoopK⟩ :=
              Steps.step Step.seq
                (Steps.step (Step.iteTrue hcondEmitT)
                  (Steps.step Step.seq
                    (Steps.step (Step.assignHeap heRec hstoreOut (Resume.seq _ _ _ _))
                      (Steps.step (Step.assignLocal houtnInc (Resume.seq _ _ _ _))
                        (Steps.refl _)))))
            have houtnSucc : (outn + 1) = (structTokens (toks.take (k + 1))).length := by
              rw [structTokens_take_succ_lt hgetk hlt6, List.length_append, List.length_singleton,
                houtnEq]
            have hfoot3 : grammarFootprint bt ot bs os bo oo cap n toks m₀ m3 :=
              footprint_store_out hfoot1 hblkOut1 (oo + outn * 8)
                (encodeRecord tk.kind tk.start tk.stop : Int)
            have hcells' : ∀ (j : Nat) (sj : GState), j < sp → (t' :: tl).get? j = some sj →
                m3.load .u64 bs (os + 8 * (sp - 1 - j)) = .ok (.int (stateCode sj)) := by
              intro j sj hj hget
              dsimp only [m3]
              rw [storedU64_load_other .u64 hne3]
              exact hcellsBase j sj hj hget
            have hout' : ∀ (j : Nat) (tkj : Json.Token), j < outn + 1 →
                (structTokens (toks.take (k + 1))).get? j = some tkj →
                m3.load .u64 bo (oo + 8 * j)
                  = .ok (.int (encodeRecord tkj.kind tkj.start tkj.stop)) := by
              intro j tkj hj hgetj
              dsimp only [m3]
              rw [structTokens_take_succ_lt hgetk hlt6] at hgetj
              by_cases hjlt : j < outn
              · have hgetold : (structTokens (toks.take k)).get? j = some tkj := by
                  have hjlen : j < (structTokens (toks.take k)).length := by
                    rw [← houtnEq]
                    exact hjlt
                  rw [get?_append_singleton_left _ _ hjlen] at hgetj
                  exact hgetj
                have hold := hout j tkj hjlt hgetold
                rw [storedU64_load_disjoint (m := m1) (blk := blkOut) (b := bo)
                  (o := oo + outn * 8) (w := (encodeRecord tk.kind tk.start tk.stop : Int))
                  (c := .u64) (o' := oo + 8 * j) hblkOut1
                  (Or.inl (by
                    rw [Nat.add_assoc]
                    apply Nat.add_le_add_left
                    calc 8 * j + 8 = 8 * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]
                      _ ≤ 8 * outn := Nat.mul_le_mul_left 8 (by omega)
                      _ = outn * 8 := by rw [Nat.mul_comm]))]
                rw [storedU64_load_other .u64 (Ne.symm hne3)]
                exact hold
              · have hjeq : j = outn := by omega
                rw [hjeq] at hgetj ⊢
                have hlast := get?_append_singleton_length (structTokens (toks.take k)) tk
                rw [houtnEq] at hgetj
                have htk : tkj = tk := by
                  have : some tkj = some tk := by rw [← hgetj]; exact hlast
                  exact Option.some.inj this
                rw [htk]
                have hb : oo + outn * 8 + 8 ≤ blkOut.size :=
                  off_k8_bound hblkOutSize (by omega : outn + 1 ≤ n)
                have hal : (oo + outn * 8) % 8 = 0 := by rw [mod8_off, halOo]
                have henc := encodeRecord_lt tk.kind hstart hstop
                have hload := storedU64_load (m := m1) (blk := blkOut) (b := bo)
                  (o := oo + outn * 8) (w := (encodeRecord tk.kind tk.start tk.stop : Int))
                  hblkOut1 hb hal (by exact_mod_cast Nat.zero_le _) (by exact_mod_cast henc)
                rw [show oo + 8 * outn = oo + outn * 8 by rw [Nat.mul_comm]]
                exact hload
            let envE : Env := env9.update "k" (.int ((k + 1 : Nat) : Int))
            have hkm9 : env9 "k" = some (.int (k : Int)) := by
              simp [env9, env7, env6, env5, env4, env3, env2, env1, Env.update, hk]
            have hnm9 : env9 "n" = some (.int (n : Int)) := by
              simp [env9, env7, env6, env5, env4, env3, env2, env1, Env.update, hn]
            have hstatusE : envE "status" = some (.int (0 : Int)) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update,
                hstatusEnv, hstatus0]
            have h1 : envE "k" = some (.int ((k + 1 : Nat) : Int)) := by simp [envE, Env.update]
            have h2 : envE "n" = some (.int (n : Int)) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update, hn]
            have h3 : envE "sp" = some (.int (sp : Int)) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update, hsp]
            have h4 : envE "cap" = some (.int (cap : Int)) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update, hcapenv]
            have h5 : envE "outn" = some (.int ((outn + 1 : Nat) : Int)) := by
              simp [envE, env9, Env.update]
            have h6 : envE "status" = some (.int (0 : Int)) := hstatusE
            have h7 : envE "tok" = some (.ptr bt ot) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update, htok]
            have h8 : envE "stack" = some (.ptr bs os) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update, hstack]
            have h9 : envE "out" = some (.ptr bo oo) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update, houtPtr]
            have h10 : k + 1 ≤ n := by omega
            have h15 : (0 : Nat) = 0 ↔
                drive cap [.docValue] (tapeKinds (toks.take (k + 1))) = some (t' :: tl) :=
              ⟨fun _ => hdriveSucc, fun _ => rfl⟩
            have hI : grammarInv bt ot bs os bo oo cap n toks m₀ envE m3 :=
              grammarInv_mk hfoot3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hsp1 h12 hspcap
                (Or.inl rfl) h15 (fun h => absurd rfl h) houtnSucc hcells' hout'
            have hsteps : Steps ⟨env, m, grammarLoopBody, grammarLoopK⟩
                ⟨env9, m3, sK, grammarLoopK⟩ :=
              Steps_trans hsteps0
                (Steps_trans
                  (Steps.step hstepExt
                    (Steps.step Step.seq
                      (Steps.step (Step.assignLocal hactE (Resume.seq _ _ _ _))
                        (Steps.step Step.seq
                          (Steps.step (Step.assignLocal hnewstE (Resume.seq _ _ _ _))
                            (Steps.step Step.seq
                              (Steps.step (Step.assignLocal hchildE (Resume.seq _ _ _ _))
                                (Steps.step Step.seq hdispatch))))))))
                  hemit)
            exact grammar_pass_live bt ot bs os bo oo cap n toks m₀ hsteps hkn hk64 hn64 hk hn
              hkm9 hnm9 hstatusE hI
          · have hcondEmitF : evalCond env7 m1
                (.andThen (.cmp .eq (.var "status" .u64) (.const (.int 0) .u64))
                  (.cmp .lt (.var "tag" .u64) (.const (.int 6) .u64))) = .ok false := by
              have hdec : decide (kindTag tk.kind < 6) = false := by
                rw [decide_eq_false_iff_not]
                exact hlt6
              have h := evalCond_emit_zero env7 m1 (kindTag tk.kind) hstatus7 htag7
                (by have h := kindTag_lt tk.kind; omega)
              rw [hdec] at h
              simpa using h
            let env9 : Env := env7
            let m3 : Mem := m1
            have hemit : Steps ⟨env7, m1, r8, grammarLoopK⟩ ⟨env9, m3, sK, grammarLoopK⟩ :=
              Steps.step Step.seq
                (Steps.step (Step.iteFalse hcondEmitF)
                  (Steps.step (Step.skip (Resume.seq _ _ _ _)) (Steps.refl _)))
            have houtnSame : outn = (structTokens (toks.take (k + 1))).length := by
              rw [structTokens_take_succ_nlt hgetk hlt6]
              exact houtnEq
            have hfoot3 : grammarFootprint bt ot bs os bo oo cap n toks m₀ m3 := hfoot1
            have hcells' : ∀ (j : Nat) (sj : GState), j < sp → (t' :: tl).get? j = some sj →
                m3.load .u64 bs (os + 8 * (sp - 1 - j)) = .ok (.int (stateCode sj)) :=
              hcellsBase
            have hout' : ∀ (j : Nat) (tkj : Json.Token), j < outn →
                (structTokens (toks.take (k + 1))).get? j = some tkj →
                m3.load .u64 bo (oo + 8 * j)
                  = .ok (.int (encodeRecord tkj.kind tkj.start tkj.stop)) := by
              intro j tkj hj hgetj
              dsimp only [m3, m1]
              rw [structTokens_take_succ_nlt hgetk hlt6] at hgetj
              have hold := hout j tkj hj hgetj
              rw [storedU64_load_other .u64 (Ne.symm hne3)]
              exact hold
            let envE : Env := env9.update "k" (.int ((k + 1 : Nat) : Int))
            have hkm9 : env9 "k" = some (.int (k : Int)) := by
              simp [env9, env7, env6, env5, env4, env3, env2, env1, Env.update, hk]
            have hnm9 : env9 "n" = some (.int (n : Int)) := by
              simp [env9, env7, env6, env5, env4, env3, env2, env1, Env.update, hn]
            have hstatusE : envE "status" = some (.int (0 : Int)) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update,
                hstatusEnv, hstatus0]
            have h1 : envE "k" = some (.int ((k + 1 : Nat) : Int)) := by simp [envE, Env.update]
            have h2 : envE "n" = some (.int (n : Int)) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update, hn]
            have h3 : envE "sp" = some (.int (sp : Int)) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update, hsp]
            have h4 : envE "cap" = some (.int (cap : Int)) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update, hcapenv]
            have h5 : envE "outn" = some (.int (outn : Int)) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update, houtn]
            have h6 : envE "status" = some (.int (0 : Int)) := hstatusE
            have h7 : envE "tok" = some (.ptr bt ot) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update, htok]
            have h8 : envE "stack" = some (.ptr bs os) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update, hstack]
            have h9 : envE "out" = some (.ptr bo oo) := by
              simp [envE, env9, env7, env6, env5, env4, env3, env2, env1, Env.update, houtPtr]
            have h10 : k + 1 ≤ n := by omega
            have h15 : (0 : Nat) = 0 ↔
                drive cap [.docValue] (tapeKinds (toks.take (k + 1))) = some (t' :: tl) :=
              ⟨fun _ => hdriveSucc, fun _ => rfl⟩
            have hI : grammarInv bt ot bs os bo oo cap n toks m₀ envE m3 :=
              grammarInv_mk hfoot3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hsp1 h12 hspcap
                (Or.inl rfl) h15 (fun h => absurd rfl h) houtnSame hcells' hout'
            have hsteps : Steps ⟨env, m, grammarLoopBody, grammarLoopK⟩
                ⟨env9, m3, sK, grammarLoopK⟩ :=
              Steps_trans hsteps0
                (Steps_trans
                  (Steps.step hstepExt
                    (Steps.step Step.seq
                      (Steps.step (Step.assignLocal hactE (Resume.seq _ _ _ _))
                        (Steps.step Step.seq
                          (Steps.step (Step.assignLocal hnewstE (Resume.seq _ _ _ _))
                            (Steps.step Step.seq
                              (Steps.step (Step.assignLocal hchildE (Resume.seq _ _ _ _))
                                (Steps.step Step.seq hdispatch))))))))
                  hemit)
            exact grammar_pass_live bt ot bs os bo oo cap n toks m₀ hsteps hkn hk64 hn64 hk hn
              hkm9 hnm9 hstatusE hI
      | push t' c =>
          let resv : Nat := packTrans 2 (stateCode t') (stateCode c)
          let env4 : Env := env3.update "res" (.int (resv : Int))
          let env5 : Env := env4.update "act" (.int 2)
          let env6 : Env := env5.update "newst" (.int (stateCode t'))
          let env7 : Env := env6.update "child" (.int (stateCode c))
          have hresv_lt : resv < 2 ^ 64 :=
            packTrans_lt 2 (stateCode t') (stateCode c) (by decide) (stateCode_lt t')
              (stateCode_lt c)
          have hunp := packTrans_unpack 2 (stateCode t') (stateCode c) (by decide)
            (stateCode_lt t')
          have hargs : evalExprs env3 m [(.var "st" .u64), (.var "tag" .u64)]
              = .ok [.int (stateCode s), .int (kindTag tk.kind : Int)] :=
            evalExprs_pair env3 m _ _ _ _
              (by simp [evalExpr, env3, env2, Env.update])
              (by simp [evalExpr, env3, Env.update])
          have hexec : grammarStepKernel.exec [.int (stateCode s), .int (kindTag tk.kind : Int)] m
              = .ok (.int (resv : Int)) m := by
            simp [grammarStepKernel, stepTag_stateCode, hstep, resv, packTriple]
          have hstepExt : Step ⟨env3, m, sExtern, .seq r4 grammarLoopK⟩
              (.step ⟨env4, m, r4, grammarLoopK⟩) :=
            Step.extern hargs (by rfl) hexec (Resume.seq _ _ _ _)
          have hactE : evalExpr env4 m
              (.arith .mod (.var "res" .u64) (.const (.int 4) .u64) .u64) = .ok (.int 2) := by
            have h := eval_u64_mod4 env4 m (.var "res" .u64) resv
              (by simp [evalExpr, env4, Env.update, resv]) hresv_lt
            rw [hunp.1] at h
            simpa using h
          have hnewstE : evalExpr env5 m
              (.arith .mod (.arith .div (.var "res" .u64) (.const (.int 4) .u64) .u64)
                (.const (.int 16) .u64) .u64) = .ok (.int (stateCode t')) := by
            have h := eval_u64_div4_mod16 env5 m (.var "res" .u64) resv
              (by simp [evalExpr, env5, env4, Env.update, resv]) hresv_lt
            rw [hunp.2.1] at h
            simpa using h
          have hchildE : evalExpr env6 m
              (.arith .div (.var "res" .u64) (.const (.int 64) .u64) .u64)
              = .ok (.int (stateCode c)) := by
            have h := eval_u64_div64 env6 m (.var "res" .u64) resv
              (by simp [evalExpr, env6, env5, env4, Env.update, resv]) hresv_lt
            rw [hunp.2.2] at h
            simpa using h
          have hlt6 : kindTag tk.kind < 6 := stepState_push_kindTag_lt hstep
          have hstatus7 : env7 "status" = some (.int (0 : Int)) := by
            simp [env7, env6, env5, env4, env3, env2, env1, Env.update, hstatusEnv, hstatus0]
          have htag7 : env7 "tag" = some (.int (kindTag tk.kind : Int)) := by
            simp [env7, env6, env5, env4, env3, env2, Env.update]
          have hstack7 : env7 "stack" = some (.ptr bs os) := by
            simp [env7, env6, env5, env4, env3, env2, env1, Env.update, hstack]
          have hout7 : env7 "out" = some (.ptr bo oo) := by
            simp [env7, env6, env5, env4, env3, env2, env1, Env.update, houtPtr]
          have hsp7 : env7 "sp" = some (.int (sp : Int)) := by
            simp [env7, env6, env5, env4, env3, env2, env1, Env.update, hsp]
          have hcap7 : env7 "cap" = some (.int (cap : Int)) := by
            simp [env7, env6, env5, env4, env3, env2, env1, Env.update, hcapenv]
          have houtn7 : env7 "outn" = some (.int (outn : Int)) := by
            simp [env7, env6, env5, env4, env3, env2, env1, Env.update, houtn]
          have hsteps7 : Steps ⟨env, m, grammarLoopBody, grammarLoopK⟩
              ⟨env7, m, r7, grammarLoopK⟩ :=
            Steps_trans hsteps0
              (Steps.step hstepExt
                (Steps.step Step.seq
                  (Steps.step (Step.assignLocal hactE (Resume.seq _ _ _ _))
                    (Steps.step Step.seq
                      (Steps.step (Step.assignLocal hnewstE (Resume.seq _ _ _ _))
                        (Steps.step Step.seq
                          (Steps.step (Step.assignLocal hchildE (Resume.seq _ _ _ _))
                            (Steps.refl _)))))))) 
          have hstepSeq7 : Steps ⟨env7, m, r7, grammarLoopK⟩
              ⟨env7, m, grammarDispatch, .seq r8 grammarLoopK⟩ :=
            Steps.step Step.seq (Steps.refl _)
          have hcond1F : evalCond env7 m
              (.cmp .eq (.var "act" .u64) (.const (.int 1) .u64)) = .ok false := by
            have h := evalCond_eq_const env7 m "act" 2 1
              (by simp [env7, env6, env5, Env.update])
            simpa using h
          have hcond2T : evalCond env7 m
              (.cmp .eq (.var "act" .u64) (.const (.int 2) .u64)) = .ok true := by
            have h := evalCond_eq_const env7 m "act" 2 2
              (by simp [env7, env6, env5, Env.update])
            simpa using h
          have hdriveK : drive cap [.docValue] (tapeKinds (toks.take k)) = some (s :: tl) :=
            hdrive.mp hstatus0
          have htl1 : tl.length + 1 = sp := by
            have := hstklen
            simp [List.length_cons] at this
            omega
          have houtn_le_k : outn ≤ k := by
            have h1 : (structTokens (toks.take k)).length ≤ (toks.take k).length :=
              List.length_filter_le _ _
            have h2 : (toks.take k).length ≤ k := by
              rw [List.length_take]
              omega
            rw [houtnEq]
            omega
          have houtn_lt_n : outn < n := by
            have hkl'' : k < toks.length := by omega
            omega
          have houtn_lt : outn < 2 ^ 64 := by omega
          by_cases hspcap' : sp < cap
          · have hcondSpT : evalCond env7 m
                (.cmp .lt (.var "sp" .u64) (.var "cap" .u64)) = .ok true := by
              have h := evalCond_lt_var env7 m "sp" "cap" sp cap hsp7 hcap7 hsp64 hcap64
              rw [decide_eq_true_eq.mpr hspcap'] at h
              simpa using h
            let m1 : Mem := storedU64 m blk bs (os + (sp - 1) * 8) (stateCode t' : Int)
            have heNewst : evalExpr env7 m (.var "newst" .u64) = .ok (.int (stateCode t')) := by
              simp [evalExpr, env7, env6, Env.update]
            have heChild : evalExpr env7 m1 (.var "child" .u64) = .ok (.int (stateCode c)) := by
              simp [evalExpr, env7, Env.update]
            have hstore1 : storeLValue env7 m
                (.index (.var "stack" (.ptr .u64))
                  (.arith .sub (.var "sp" .u64) (.const (.int 1) .u64) .u64) .u64)
                (.int (stateCode t')) =
                .ok (storedU64 m blk bs (os + (sp - 1) * 8) (stateCode t' : Int)) :=
              store_ptr_cell env7 m blk bs os "stack"
                (.arith .sub (.var "sp" .u64) (.const (.int 1) .u64) .u64) (sp - 1)
                (stateCode t') hstack7
                (eval_u64_sub_one env7 m "sp" sp hsp7 hsp1 hsp64)
                (by simpa [Expr.ty] using interpret_u64_of_lt (by omega : sp - 1 < 2 ^ 64))
                hblk (off_k8_bound hblksize (by omega : sp - 1 + 1 ≤ cap))
                (by rw [mod8_off, halOs])
                (off_k8_canWrite hblkwr (by omega : sp - 1 + 1 ≤ cap))
            let blk2 : Alloc := blk.writeRange (os + (sp - 1) * 8)
              (Chunk.encode .u64 (.int (stateCode t' : Int)))
            have hblk1 : m1.blocks bs = some blk2 := by
              dsimp only [m1, blk2]
              exact storedU64_blocks_same
            have hstore2 : storeLValue env7 m1
                (.index (.var "stack" (.ptr .u64)) (.var "sp" .u64) .u64)
                (.int (stateCode c)) =
                .ok (storedU64 m1 blk2 bs (os + sp * 8) (stateCode c : Int)) :=
              store_ptr_cell env7 m1 blk2 bs os "stack" (.var "sp" .u64) sp (stateCode c)
                hstack7
                (by simp [evalExpr, env7, env6, env5, env4, env3, env2, env1, Env.update, hsp])
                (by simpa [Expr.ty] using interpret_u64_of_lt hsp64)
                hblk1
                (by
                  show os + sp * 8 + 8 ≤ (blk.writeRange (os + (sp - 1) * 8) _).size
                  rw [Alloc.writeRange_size]
                  exact off_k8_bound hblksize (by omega : sp + 1 ≤ cap))
                (by rw [mod8_off, halOs])
                (off_k8_canWrite hblkwr (by omega : sp + 1 ≤ cap))
            let m2 : Mem := storedU64 m1 blk2 bs (os + sp * 8) (stateCode c : Int)
            have hspInc : evalExpr env7 m2
                (.arith .add (.var "sp" .u64) (.const (.int 1) .u64) .u64)
                = .ok (.int ((sp + 1 : Nat) : Int)) := by
              have h := eval_u64_add env7 m2 (.var "sp" .u64) (.const (.int 1) .u64) (sp : Int) 1
                (by simp [evalExpr, env7, env6, env5, env4, env3, env2, env1, Env.update, hsp])
                (by simp [evalExpr]) (by omega) (by exact_mod_cast hsp64) (by omega) (by decide)
              have h' : ((sp : Int) + 1) % 2 ^ 64 = ((sp + 1 : Nat) : Int) := by
                rw [show ((sp : Int) + 1) = ((sp + 1 : Nat) : Int) by omega]
                exact Int.emod_eq_of_lt (by omega)
                  (by exact_mod_cast (by omega : sp + 1 < 2 ^ 64))
              rw [h'] at h
              exact h
            let env8d : Env := env7.update "sp" (.int ((sp + 1 : Nat) : Int))
            have hdispatch : Steps ⟨env7, m, grammarDispatch, .seq r8 grammarLoopK⟩
                ⟨env8d, m2, r8, grammarLoopK⟩ :=
              Steps.step (Step.iteFalse hcond1F)
                (Steps.step (Step.iteTrue hcond2T)
                  (Steps.step (Step.iteTrue hcondSpT)
                    (Steps.step Step.seq
                      (Steps.step (Step.assignHeap heNewst hstore1 (Resume.seq _ _ _ _))
                        (Steps.step Step.seq
                          (Steps.step (Step.assignHeap heChild hstore2 (Resume.seq _ _ _ _))
                            (Steps.step (Step.assignLocal hspInc (Resume.seq _ _ _ _))
                              (Steps.refl _))))))))
            have hstatus8 : env8d "status" = some (.int (0 : Int)) := by
              simp [env8d, Env.update, hstatus7]
            have htag8 : env8d "tag" = some (.int (kindTag tk.kind : Int)) := by
              simp [env8d, Env.update, htag7]
            have hout8 : env8d "out" = some (.ptr bo oo) := by
              simp [env8d, Env.update, hout7]
            have hcondEmitT : evalCond env8d m2
                (.andThen (.cmp .eq (.var "status" .u64) (.const (.int 0) .u64))
                  (.cmp .lt (.var "tag" .u64) (.const (.int 6) .u64))) = .ok true := by
              have h := evalCond_emit_zero env8d m2 (kindTag tk.kind) hstatus8 htag8
                (by have h := kindTag_lt tk.kind; omega)
              rw [decide_eq_true_eq.mpr hlt6] at h
              simpa using h
            have heRec : evalExpr env8d m2 (.var "rec" .u64)
                = .ok (.int (encodeRecord tk.kind tk.start tk.stop)) := by
              simp [evalExpr, env8d, env7, env6, env5, env4, env3, env2, env1, Env.update]
            have hblkOut2 : m2.blocks bo = some blkOut := by
              dsimp only [m2, m1]
              rw [storedU64_blocks_other (Ne.symm hne3)]
              rw [storedU64_blocks_other (Ne.symm hne3)]
              exact hblkOut
            have hstoreOut : storeLValue env8d m2
                (.index (.var "out" (.ptr .u64)) (.var "outn" .u64) .u64)
                (.int (encodeRecord tk.kind tk.start tk.stop)) =
                .ok (storedU64 m2 blkOut bo (oo + outn * 8)
                  (encodeRecord tk.kind tk.start tk.stop : Int)) :=
              store_ptr_cell env8d m2 blkOut bo oo "out" (.var "outn" .u64) outn
                (encodeRecord tk.kind tk.start tk.stop)
                hout8
                (by simp [evalExpr, env8d, env7, env6, env5, env4, env3, env2, env1,
                  Env.update, houtn])
                (by simpa [Expr.ty] using interpret_u64_of_lt houtn_lt)
                hblkOut2
                (off_k8_bound hblkOutSize (by omega : outn + 1 ≤ n))
                (by rw [mod8_off, halOo])
                (off_k8_canWrite hblkOutWr (by omega : outn + 1 ≤ n))
            let m3 : Mem := storedU64 m2 blkOut bo (oo + outn * 8)
              (encodeRecord tk.kind tk.start tk.stop : Int)
            let env9 : Env := env8d.update "outn" (.int ((outn + 1 : Nat) : Int))
            have houtnInc : evalExpr env8d m3
                (.arith .add (.var "outn" .u64) (.const (.int 1) .u64) .u64)
                = .ok (.int ((outn + 1 : Nat) : Int)) := by
              have h := eval_u64_add env8d m3 (.var "outn" .u64) (.const (.int 1) .u64)
                (outn : Int) 1
                (by simp [evalExpr, env8d, env7, env6, env5, env4, env3, env2, env1,
                  Env.update, houtn])
                (by simp [evalExpr]) (by omega) (by exact_mod_cast houtn_lt) (by omega) (by decide)
              have h' : ((outn : Int) + 1) % 2 ^ 64 = ((outn + 1 : Nat) : Int) := by
                rw [show ((outn : Int) + 1) = ((outn + 1 : Nat) : Int) by omega]
                exact Int.emod_eq_of_lt (by omega)
                  (by exact_mod_cast (by omega : outn + 1 < 2 ^ 64))
              rw [h'] at h
              exact h
            have hemit : Steps ⟨env8d, m2, r8, grammarLoopK⟩ ⟨env9, m3, sK, grammarLoopK⟩ :=
              Steps.step Step.seq
                (Steps.step (Step.iteTrue hcondEmitT)
                  (Steps.step Step.seq
                    (Steps.step (Step.assignHeap heRec hstoreOut (Resume.seq _ _ _ _))
                      (Steps.step (Step.assignLocal houtnInc (Resume.seq _ _ _ _))
                        (Steps.refl _)))))
            have houtnSucc : (outn + 1) = (structTokens (toks.take (k + 1))).length := by
              rw [structTokens_take_succ_lt hgetk hlt6, List.length_append, List.length_singleton,
                houtnEq]
            have hfoot1 : grammarFootprint bt ot bs os bo oo cap n toks m₀ m1 :=
              footprint_store_stack hfootKeep hblk (os + (sp - 1) * 8) (stateCode t' : Int)
            have hfoot2 : grammarFootprint bt ot bs os bo oo cap n toks m₀ m2 :=
              footprint_store_stack hfoot1 hblk1 (os + sp * 8) (stateCode c : Int)
            have hfoot3 : grammarFootprint bt ot bs os bo oo cap n toks m₀ m3 :=
              footprint_store_out hfoot2 hblkOut2 (oo + outn * 8)
                (encodeRecord tk.kind tk.start tk.stop : Int)
            have hdriveSucc : drive cap [.docValue] (tapeKinds (toks.take (k + 1)))
                = some (c :: t' :: tl) := by
              rw [tapeKinds_take_succ hgetk, drive_append, hdriveK]
              simp only [Option.bind_some]
              rw [drive_singleton]
              have hcond : tl.length + 1 < cap := by omega
              simp [stepStk, hstep, applyAction, hcond]
            have hcells' : ∀ (j : Nat) (sj : GState), j < sp + 1 →
                (c :: t' :: tl).get? j = some sj →
                m3.load .u64 bs (os + 8 * (sp + 1 - 1 - j)) = .ok (.int (stateCode sj)) := by
              intro j sj hj hget
              dsimp only [m3]
              rw [storedU64_load_other .u64 hne3]
              by_cases hj0 : j = 0
              · subst hj0
                have hsj : sj = c := by
                  have hh : (c :: t' :: tl).get? 0 = some sj := hget
                  simp [List.get?] at hh
                  exact hh.symm
                rw [hsj]
                rw [show sp + 1 - 1 - 0 = sp by omega]
                rw [show os + 8 * sp = os + sp * 8 by rw [Nat.mul_comm]]
                dsimp only [m2]
                exact storedU64_load (m := m1) (blk := blk2) (b := bs)
                  (o := os + sp * 8) (w := (stateCode c : Int)) hblk1
                  (by
                    show os + sp * 8 + 8 ≤ blk2.size
                    rw [show blk2.size = blk.size by simp [blk2, Alloc.writeRange_size]]
                    exact off_k8_bound hblksize (by omega : sp + 1 ≤ cap))
                  (by rw [mod8_off, halOs])
                  (by have := stateCode_lt c; omega)
                  (by have := stateCode_lt c; omega)
              · by_cases hj1 : j = 1
                · subst hj1
                  have hsj : sj = t' := by
                    have hh : (c :: t' :: tl).get? 1 = some sj := hget
                    simp [List.get?] at hh
                    exact hh.symm
                  rw [hsj]
                  rw [show sp + 1 - 1 - 1 = sp - 1 by omega]
                  rw [show os + 8 * (sp - 1) = os + (sp - 1) * 8 by rw [Nat.mul_comm]]
                  dsimp only [m2]
                  rw [storedU64_load_disjoint (m := m1) (blk := blk2) (b := bs)
                    (o := os + sp * 8) (w := (stateCode c : Int)) (c := .u64)
                    (o' := os + (sp - 1) * 8) hblk1
                    (Or.inl (by
                      show os + (sp - 1) * 8 + 8 ≤ os + sp * 8
                      rw [Nat.add_assoc, off_one_mul sp hsp1]
                      exact Nat.le_refl _))]
                  exact storedU64_load (m := m) (blk := blk) (b := bs)
                    (o := os + (sp - 1) * 8) (w := (stateCode t' : Int)) hblk
                    (off_k8_bound hblksize (by omega : sp - 1 + 1 ≤ cap))
                    (by rw [mod8_off, halOs])
                    (by have := stateCode_lt t'; omega)
                    (by have := stateCode_lt t'; omega)
                · have hj2 : 2 ≤ j := by omega
                  have hoff : sp + 1 - 1 - j = sp - j := by omega
                  rw [hoff]
                  have hgettail : tl.get? (j - 2) = some sj := by
                    have h := hget
                    rw [get?_tail c (t' :: tl) (by omega)] at h
                    rw [get?_tail t' tl (by omega)] at h
                    rwa [show j - 1 - 1 = j - 2 by omega] at h
                  have hgetold : (s :: tl).get? (j - 1) = some sj := by
                    rw [get?_tail s tl (by omega)]
                    rwa [show j - 1 - 1 = j - 2 by omega]
                  have hold := hcells (j - 1) sj (by omega) hgetold
                  dsimp only [m2]
                  rw [storedU64_load_disjoint (m := m1) (blk := blk2) (b := bs)
                    (o := os + sp * 8) (w := (stateCode c : Int)) (c := .u64)
                    (o' := os + 8 * (sp - j)) hblk1
                    (Or.inl (by
                      show os + 8 * (sp - j) + 8 ≤ os + sp * 8
                      rw [Nat.add_assoc]
                      apply Nat.add_le_add_left
                      calc 8 * (sp - j) + 8 = 8 * (sp - j + 1) := by
                            rw [Nat.mul_add, Nat.mul_one]
                        _ ≤ 8 * sp := Nat.mul_le_mul_left 8
                            (off_sub_le (by omega) (by omega))
                        _ = sp * 8 := by rw [Nat.mul_comm]))]
                  rw [storedU64_load_disjoint (m := m) (blk := blk) (b := bs)
                    (o := os + (sp - 1) * 8) (w := (stateCode t' : Int)) (c := .u64)
                    (o' := os + 8 * (sp - j)) hblk
                    (Or.inl (by
                      show os + 8 * (sp - j) + 8 ≤ os + (sp - 1) * 8
                      rw [Nat.add_assoc]
                      apply Nat.add_le_add_left
                      calc 8 * (sp - j) + 8 = 8 * (sp - j + 1) := by
                            rw [Nat.mul_add, Nat.mul_one]
                        _ ≤ 8 * (sp - 1) := Nat.mul_le_mul_left 8
                            (off_sub_le_pred (by omega) (by omega))
                        _ = (sp - 1) * 8 := by rw [Nat.mul_comm]))]
                  rw [show sp - 1 - (j - 1) = sp - j by omega] at hold
                  exact hold
            have hout' : ∀ (j : Nat) (tkj : Json.Token), j < outn + 1 →
                (structTokens (toks.take (k + 1))).get? j = some tkj →
                m3.load .u64 bo (oo + 8 * j)
                  = .ok (.int (encodeRecord tkj.kind tkj.start tkj.stop)) := by
              intro j tkj hj hgetj
              dsimp only [m3]
              rw [structTokens_take_succ_lt hgetk hlt6] at hgetj
              by_cases hjlt : j < outn
              · have hgetold : (structTokens (toks.take k)).get? j = some tkj := by
                  have hjlen : j < (structTokens (toks.take k)).length := by
                    rw [← houtnEq]
                    exact hjlt
                  rw [get?_append_singleton_left _ _ hjlen] at hgetj
                  exact hgetj
                have hold := hout j tkj hjlt hgetold
                rw [storedU64_load_disjoint (m := m2) (blk := blkOut) (b := bo)
                  (o := oo + outn * 8) (w := (encodeRecord tk.kind tk.start tk.stop : Int))
                  (c := .u64) (o' := oo + 8 * j) hblkOut2
                  (Or.inl (by
                    rw [Nat.add_assoc]
                    apply Nat.add_le_add_left
                    calc 8 * j + 8 = 8 * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]
                      _ ≤ 8 * outn := Nat.mul_le_mul_left 8 (by omega)
                      _ = outn * 8 := by rw [Nat.mul_comm]))]
                rw [storedU64_load_other .u64 (Ne.symm hne3)]
                rw [storedU64_load_other .u64 (Ne.symm hne3)]
                exact hold
              · have hjeq : j = outn := by omega
                rw [hjeq] at hgetj ⊢
                have hlast := get?_append_singleton_length (structTokens (toks.take k)) tk
                rw [houtnEq] at hgetj
                have htk : tkj = tk := by
                  have : some tkj = some tk := by rw [← hgetj]; exact hlast
                  exact Option.some.inj this
                rw [htk]
                have hb : oo + outn * 8 + 8 ≤ blkOut.size :=
                  off_k8_bound hblkOutSize (by omega : outn + 1 ≤ n)
                have hal : (oo + outn * 8) % 8 = 0 := by rw [mod8_off, halOo]
                have henc := encodeRecord_lt tk.kind hstart hstop
                have hload := storedU64_load (m := m2) (blk := blkOut) (b := bo)
                  (o := oo + outn * 8) (w := (encodeRecord tk.kind tk.start tk.stop : Int))
                  hblkOut2 hb hal (by exact_mod_cast Nat.zero_le _) (by exact_mod_cast henc)
                rw [show oo + 8 * outn = oo + outn * 8 by rw [Nat.mul_comm]]
                exact hload
            let envE : Env := env9.update "k" (.int ((k + 1 : Nat) : Int))
            have hkm9 : env9 "k" = some (.int (k : Int)) := by
              simp [env9, env8d, env7, env6, env5, env4, env3, env2, env1, Env.update, hk]
            have hnm9 : env9 "n" = some (.int (n : Int)) := by
              simp [env9, env8d, env7, env6, env5, env4, env3, env2, env1, Env.update, hn]
            have hstatusE : envE "status" = some (.int (0 : Int)) := by
              simp [envE, env9, env8d, env7, env6, env5, env4, env3, env2, env1, Env.update,
                hstatusEnv, hstatus0]
            have h1 : envE "k" = some (.int ((k + 1 : Nat) : Int)) := by
              simp [envE, Env.update]
            have h2 : envE "n" = some (.int (n : Int)) := by
              simp [envE, env9, env8d, env7, env6, env5, env4, env3, env2, env1, Env.update, hn]
            have h3 : envE "sp" = some (.int ((sp + 1 : Nat) : Int)) := by
              simp [envE, env9, env8d, Env.update]
            have h4 : envE "cap" = some (.int (cap : Int)) := by
              simp [envE, env9, env8d, env7, env6, env5, env4, env3, env2, env1, Env.update,
                hcapenv]
            have h5 : envE "outn" = some (.int ((outn + 1 : Nat) : Int)) := by
              simp [envE, env9, Env.update]
            have h6 : envE "status" = some (.int (0 : Int)) := hstatusE
            have h7 : envE "tok" = some (.ptr bt ot) := by
              simp [envE, env9, env8d, env7, env6, env5, env4, env3, env2, env1, Env.update, htok]
            have h8 : envE "stack" = some (.ptr bs os) := by
              simp [envE, env9, env8d, env7, env6, env5, env4, env3, env2, env1, Env.update,
                hstack]
            have h9 : envE "out" = some (.ptr bo oo) := by
              simp [envE, env9, env8d, env7, env6, env5, env4, env3, env2, env1, Env.update,
                houtPtr]
            have h10 : k + 1 ≤ n := by omega
            have h12 : (c :: t' :: tl).length = sp + 1 := by
              simp [List.length_cons]
              omega
            have h15 : (0 : Nat) = 0 ↔
                drive cap [.docValue] (tapeKinds (toks.take (k + 1))) = some (c :: t' :: tl) :=
              ⟨fun _ => hdriveSucc, fun _ => rfl⟩
            have hI : grammarInv bt ot bs os bo oo cap n toks m₀ envE m3 :=
              grammarInv_mk hfoot3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (by omega : 1 ≤ sp + 1)
                h12 hspcap' (Or.inl rfl) h15 (fun h => absurd rfl h) houtnSucc hcells' hout'
            have hsteps : Steps ⟨env, m, grammarLoopBody, grammarLoopK⟩
                ⟨env9, m3, sK, grammarLoopK⟩ :=
              Steps_trans hsteps7 (Steps_trans hstepSeq7 (Steps_trans hdispatch hemit))
            exact grammar_pass_live bt ot bs os bo oo cap n toks m₀ hsteps hkn hk64 hn64 hk hn
              hkm9 hnm9 hstatusE hI
          · have hcondSpF : evalCond env7 m
                (.cmp .lt (.var "sp" .u64) (.var "cap" .u64)) = .ok false := by
              have hdec : decide (sp < cap) = false := by
                rw [decide_eq_false_iff_not]
                exact hspcap'
              have h := evalCond_lt_var env7 m "sp" "cap" sp cap hsp7 hcap7 hsp64 hcap64
              rw [hdec] at h
              simpa using h
            let envZ : Env := env7.update "status" (.int 2)
            have hdispatch : Steps ⟨env7, m, grammarDispatch, .seq r8 grammarLoopK⟩
                ⟨envZ, m, r8, grammarLoopK⟩ :=
              Steps.step (Step.iteFalse hcond1F)
                (Steps.step (Step.iteTrue hcond2T)
                  (Steps.step (Step.iteFalse hcondSpF)
                    (Steps.step (Step.assignLocal (by rfl) (Resume.seq _ _ _ _))
                      (Steps.refl _))))
            have hcondEmitF : evalCond envZ m
                (.andThen (.cmp .eq (.var "status" .u64) (.const (.int 0) .u64))
                  (.cmp .lt (.var "tag" .u64) (.const (.int 6) .u64))) = .ok false :=
              evalCond_emit_ne envZ m 2 (by simp [envZ, Env.update]) (by decide)
            have hemit : Steps ⟨envZ, m, r8, grammarLoopK⟩
                ⟨envZ, m, sK, grammarLoopK⟩ :=
              Steps.step Step.seq
                (Steps.step (Step.iteFalse hcondEmitF)
                  (Steps.step (Step.skip (Resume.seq _ _ _ _)) (Steps.refl _)))
            have hdriveNone : drive cap [.docValue] (tapeKinds (toks.take (k + 1))) = none := by
              rw [tapeKinds_take_succ hgetk, drive_append, hdriveK]
              simp only [Option.bind_some]
              rw [drive_singleton]
              have hcond : ¬ (tl.length + 1 < cap) := by omega
              simp [stepStk, hstep, applyAction, hcond]
            have hkmZ : envZ "k" = some (.int (k : Int)) := by
              simp [envZ, env7, env6, env5, env4, env3, env2, env1, Env.update, hk]
            have hnmZ : envZ "n" = some (.int (n : Int)) := by
              simp [envZ, env7, env6, env5, env4, env3, env2, env1, Env.update, hn]
            have hstatusZ : (envZ.update "k" (.int ((k + 1 : Nat) : Int))) "status"
                = some (.int (2 : Int)) := by
              simp [envZ, Env.update]
            have hsteps : Steps ⟨env, m, grammarLoopBody, grammarLoopK⟩
                ⟨envZ, m, sK, grammarLoopK⟩ :=
              Steps_trans hsteps7 (Steps_trans hstepSeq7 (Steps_trans hdispatch hemit))
            exact grammar_pass_stop bt ot bs os bo oo cap n toks m₀ hsteps hk64 hn64 hcap1
              hkmZ hnmZ hstatusZ (by decide) hdriveNone hlen (by omega) hframe
      | pop =>
          let resv : Nat := packTrans 3 0 0
          let env4 : Env := env3.update "res" (.int (resv : Int))
          let env5 : Env := env4.update "act" (.int 3)
          let env6 : Env := env5.update "newst" (.int 0)
          let env7 : Env := env6.update "child" (.int 0)
          have hresv_lt : resv < 2 ^ 64 := by
            have := packTrans_lt 3 0 0 (by decide) (by decide) (by decide)
            simpa [resv] using this
          have hunp := packTrans_unpack 3 0 0 (by decide) (by decide)
          have hargs : evalExprs env3 m [(.var "st" .u64), (.var "tag" .u64)]
              = .ok [.int (stateCode s), .int (kindTag tk.kind : Int)] :=
            evalExprs_pair env3 m _ _ _ _
              (by simp [evalExpr, env3, env2, Env.update])
              (by simp [evalExpr, env3, Env.update])
          have hexec : grammarStepKernel.exec [.int (stateCode s), .int (kindTag tk.kind : Int)] m
              = .ok (.int (resv : Int)) m := by
            simp [grammarStepKernel, stepTag_stateCode, hstep, resv, packTriple]
          have hstepExt : Step ⟨env3, m, sExtern, .seq r4 grammarLoopK⟩
              (.step ⟨env4, m, r4, grammarLoopK⟩) :=
            Step.extern hargs (by rfl) hexec (Resume.seq _ _ _ _)
          have hactE : evalExpr env4 m
              (.arith .mod (.var "res" .u64) (.const (.int 4) .u64) .u64) = .ok (.int 3) := by
            have h := eval_u64_mod4 env4 m (.var "res" .u64) resv
              (by simp [evalExpr, env4, Env.update, resv]) hresv_lt
            rw [hunp.1] at h
            simpa using h
          have hnewstE : evalExpr env5 m
              (.arith .mod (.arith .div (.var "res" .u64) (.const (.int 4) .u64) .u64)
                (.const (.int 16) .u64) .u64) = .ok (.int 0) := by
            have h := eval_u64_div4_mod16 env5 m (.var "res" .u64) resv
              (by simp [evalExpr, env5, env4, Env.update, resv]) hresv_lt
            rw [hunp.2.1] at h
            simpa using h
          have hchildE : evalExpr env6 m
              (.arith .div (.var "res" .u64) (.const (.int 64) .u64) .u64) = .ok (.int 0) := by
            have h := eval_u64_div64 env6 m (.var "res" .u64) resv
              (by simp [evalExpr, env6, env5, env4, Env.update, resv]) hresv_lt
            rw [hunp.2.2] at h
            simpa using h
          have hlt6 : kindTag tk.kind < 6 := stepState_pop_kindTag_lt hstep
          have hstatus7 : env7 "status" = some (.int (0 : Int)) := by
            simp [env7, env6, env5, env4, env3, env2, env1, Env.update, hstatusEnv, hstatus0]
          have htag7 : env7 "tag" = some (.int (kindTag tk.kind : Int)) := by
            simp [env7, env6, env5, env4, env3, env2, Env.update]
          have hstack7 : env7 "stack" = some (.ptr bs os) := by
            simp [env7, env6, env5, env4, env3, env2, env1, Env.update, hstack]
          have hout7 : env7 "out" = some (.ptr bo oo) := by
            simp [env7, env6, env5, env4, env3, env2, env1, Env.update, houtPtr]
          have hsp7 : env7 "sp" = some (.int (sp : Int)) := by
            simp [env7, env6, env5, env4, env3, env2, env1, Env.update, hsp]
          have houtn7 : env7 "outn" = some (.int (outn : Int)) := by
            simp [env7, env6, env5, env4, env3, env2, env1, Env.update, houtn]
          have hsteps7 : Steps ⟨env, m, grammarLoopBody, grammarLoopK⟩
              ⟨env7, m, r7, grammarLoopK⟩ :=
            Steps_trans hsteps0
              (Steps.step hstepExt
                (Steps.step Step.seq
                  (Steps.step (Step.assignLocal hactE (Resume.seq _ _ _ _))
                    (Steps.step Step.seq
                      (Steps.step (Step.assignLocal hnewstE (Resume.seq _ _ _ _))
                        (Steps.step Step.seq
                          (Steps.step (Step.assignLocal hchildE (Resume.seq _ _ _ _))
                            (Steps.refl _))))))))
          have hstepSeq7 : Steps ⟨env7, m, r7, grammarLoopK⟩
              ⟨env7, m, grammarDispatch, .seq r8 grammarLoopK⟩ :=
            Steps.step Step.seq (Steps.refl _)
          have hcond1F : evalCond env7 m
              (.cmp .eq (.var "act" .u64) (.const (.int 1) .u64)) = .ok false := by
            have h := evalCond_eq_const env7 m "act" 3 1
              (by simp [env7, env6, env5, Env.update])
            simpa using h
          have hcond2F : evalCond env7 m
              (.cmp .eq (.var "act" .u64) (.const (.int 2) .u64)) = .ok false := by
            have h := evalCond_eq_const env7 m "act" 3 2
              (by simp [env7, env6, env5, Env.update])
            simpa using h
          have hcond3T : evalCond env7 m
              (.cmp .eq (.var "act" .u64) (.const (.int 3) .u64)) = .ok true := by
            have h := evalCond_eq_const env7 m "act" 3 3
              (by simp [env7, env6, env5, Env.update])
            simpa using h
          have hdriveK : drive cap [.docValue] (tapeKinds (toks.take k)) = some (s :: tl) :=
            hdrive.mp hstatus0
          have hstkSafe : SafeStk (s :: tl) := SafeStk_drive hdriveK
          have hsp2 : 2 ≤ sp := by
            have hnot : ¬ (sp < 2) := by
              intro hcon
              have hsp1' : sp = 1 := by omega
              have hlen1 : (s :: tl).length = 1 := by rw [hstklen]; exact hsp1'
              obtain rfl : tl = [] := by
                cases tl with
                | nil => rfl
                | cons a as => simp at hlen1
              exact SafeStk_singleton_no_pop hstkSafe hstep
            omega
          have htl : tl.length = sp - 1 := by
            have := hstklen
            simp [List.length_cons] at this
            omega
          have houtn_le_k : outn ≤ k := by
            have h1 : (structTokens (toks.take k)).length ≤ (toks.take k).length :=
              List.length_filter_le _ _
            have h2 : (toks.take k).length ≤ k := by
              rw [List.length_take]
              omega
            rw [houtnEq]
            omega
          have houtn_lt_n : outn < n := by
            have hkl'' : k < toks.length := by omega
            omega
          have houtn_lt : outn < 2 ^ 64 := by omega
          have hspDec : evalExpr env7 m
              (.arith .sub (.var "sp" .u64) (.const (.int 1) .u64) .u64)
              = .ok (.int ((sp - 1 : Nat) : Int)) :=
            eval_u64_sub_one env7 m "sp" sp hsp7 hsp1 hsp64
          let envD : Env := env7.update "sp" (.int ((sp - 1 : Nat) : Int))
          have hdispatch : Steps ⟨env7, m, grammarDispatch, .seq r8 grammarLoopK⟩
              ⟨envD, m, r8, grammarLoopK⟩ :=
            Steps.step (Step.iteFalse hcond1F)
              (Steps.step (Step.iteFalse hcond2F)
                (Steps.step (Step.iteTrue hcond3T)
                  (Steps.step (Step.assignLocal hspDec (Resume.seq _ _ _ _))
                    (Steps.refl _))))
          have hstatusD : envD "status" = some (.int (0 : Int)) := by
            simp [envD, Env.update, hstatus7]
          have htagD : envD "tag" = some (.int (kindTag tk.kind : Int)) := by
            simp [envD, Env.update, htag7]
          have houtD : envD "out" = some (.ptr bo oo) := by
            simp [envD, Env.update, hout7]
          have hcondEmitT : evalCond envD m
              (.andThen (.cmp .eq (.var "status" .u64) (.const (.int 0) .u64))
                (.cmp .lt (.var "tag" .u64) (.const (.int 6) .u64))) = .ok true := by
            have h := evalCond_emit_zero envD m (kindTag tk.kind) hstatusD htagD
              (by have h := kindTag_lt tk.kind; omega)
            rw [decide_eq_true_eq.mpr hlt6] at h
            simpa using h
          have heRec : evalExpr envD m (.var "rec" .u64)
              = .ok (.int (encodeRecord tk.kind tk.start tk.stop)) := by
            simp [evalExpr, envD, env7, env6, env5, env4, env3, env2, env1, Env.update]
          have hstoreOut : storeLValue envD m
              (.index (.var "out" (.ptr .u64)) (.var "outn" .u64) .u64)
              (.int (encodeRecord tk.kind tk.start tk.stop)) =
              .ok (storedU64 m blkOut bo (oo + outn * 8)
                (encodeRecord tk.kind tk.start tk.stop : Int)) :=
            store_ptr_cell envD m blkOut bo oo "out" (.var "outn" .u64) outn
              (encodeRecord tk.kind tk.start tk.stop)
              houtD
              (by simp [evalExpr, envD, env7, env6, env5, env4, env3, env2, env1, Env.update,
                houtn])
              (by simpa [Expr.ty] using interpret_u64_of_lt houtn_lt)
              hblkOut
              (off_k8_bound hblkOutSize (by omega : outn + 1 ≤ n))
              (by rw [mod8_off, halOo])
              (off_k8_canWrite hblkOutWr (by omega : outn + 1 ≤ n))
          let m3 : Mem := storedU64 m blkOut bo (oo + outn * 8)
            (encodeRecord tk.kind tk.start tk.stop : Int)
          let env9 : Env := envD.update "outn" (.int ((outn + 1 : Nat) : Int))
          have houtnInc : evalExpr envD m3
              (.arith .add (.var "outn" .u64) (.const (.int 1) .u64) .u64)
              = .ok (.int ((outn + 1 : Nat) : Int)) := by
            have h := eval_u64_add envD m3 (.var "outn" .u64) (.const (.int 1) .u64)
              (outn : Int) 1
              (by simp [evalExpr, envD, env7, env6, env5, env4, env3, env2, env1, Env.update,
                houtn])
              (by simp [evalExpr]) (by omega) (by exact_mod_cast houtn_lt) (by omega) (by decide)
            have h' : ((outn : Int) + 1) % 2 ^ 64 = ((outn + 1 : Nat) : Int) := by
              rw [show ((outn : Int) + 1) = ((outn + 1 : Nat) : Int) by omega]
              exact Int.emod_eq_of_lt (by omega)
                (by exact_mod_cast (by omega : outn + 1 < 2 ^ 64))
            rw [h'] at h
            exact h
          have hemit : Steps ⟨envD, m, r8, grammarLoopK⟩ ⟨env9, m3, sK, grammarLoopK⟩ :=
            Steps.step Step.seq
              (Steps.step (Step.iteTrue hcondEmitT)
                (Steps.step Step.seq
                  (Steps.step (Step.assignHeap heRec hstoreOut (Resume.seq _ _ _ _))
                    (Steps.step (Step.assignLocal houtnInc (Resume.seq _ _ _ _))
                      (Steps.refl _)))))
          have houtnSucc : (outn + 1) = (structTokens (toks.take (k + 1))).length := by
            rw [structTokens_take_succ_lt hgetk hlt6, List.length_append, List.length_singleton,
              houtnEq]
          have hfoot3 : grammarFootprint bt ot bs os bo oo cap n toks m₀ m3 :=
            footprint_store_out hfootKeep hblkOut (oo + outn * 8)
              (encodeRecord tk.kind tk.start tk.stop : Int)
          have hdriveSucc : drive cap [.docValue] (tapeKinds (toks.take (k + 1))) = some tl := by
            rw [tapeKinds_take_succ hgetk, drive_append, hdriveK]
            simp only [Option.bind_some]
            rw [drive_singleton]
            simp [stepStk, hstep, applyAction]
          have hcells' : ∀ (j : Nat) (sj : GState), j < sp - 1 →
              tl.get? j = some sj →
              m3.load .u64 bs (os + 8 * (sp - 1 - 1 - j)) = .ok (.int (stateCode sj)) := by
            intro j sj hj hget
            dsimp only [m3]
            rw [storedU64_load_other .u64 hne3]
            have hgetold : (s :: tl).get? (j + 1) = some sj := by
              rw [get?_tail s tl (by omega)]
              rwa [show j + 1 - 1 = j by omega]
            have hold := hcells (j + 1) sj (by omega) hgetold
            rw [show sp - 1 - 1 - j = sp - 1 - (j + 1) by omega]
            exact hold
          have hout' : ∀ (j : Nat) (tkj : Json.Token), j < outn + 1 →
              (structTokens (toks.take (k + 1))).get? j = some tkj →
              m3.load .u64 bo (oo + 8 * j)
                = .ok (.int (encodeRecord tkj.kind tkj.start tkj.stop)) := by
            intro j tkj hj hgetj
            dsimp only [m3]
            rw [structTokens_take_succ_lt hgetk hlt6] at hgetj
            by_cases hjlt : j < outn
            · have hgetold : (structTokens (toks.take k)).get? j = some tkj := by
                have hjlen : j < (structTokens (toks.take k)).length := by
                  rw [← houtnEq]
                  exact hjlt
                rw [get?_append_singleton_left _ _ hjlen] at hgetj
                exact hgetj
              have hold := hout j tkj hjlt hgetold
              rw [storedU64_load_disjoint (m := m) (blk := blkOut) (b := bo)
                (o := oo + outn * 8) (w := (encodeRecord tk.kind tk.start tk.stop : Int))
                (c := .u64) (o' := oo + 8 * j) hblkOut
                (Or.inl (by
                  rw [Nat.add_assoc]
                  apply Nat.add_le_add_left
                  calc 8 * j + 8 = 8 * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]
                    _ ≤ 8 * outn := Nat.mul_le_mul_left 8 (by omega)
                    _ = outn * 8 := by rw [Nat.mul_comm]))]
              exact hold
            · have hjeq : j = outn := by omega
              rw [hjeq] at hgetj ⊢
              have hlast := get?_append_singleton_length (structTokens (toks.take k)) tk
              rw [houtnEq] at hgetj
              have htk : tkj = tk := by
                have : some tkj = some tk := by rw [← hgetj]; exact hlast
                exact Option.some.inj this
              rw [htk]
              have hb : oo + outn * 8 + 8 ≤ blkOut.size :=
                off_k8_bound hblkOutSize (by omega : outn + 1 ≤ n)
              have hal : (oo + outn * 8) % 8 = 0 := by rw [mod8_off, halOo]
              have henc := encodeRecord_lt tk.kind hstart hstop
              have hload := storedU64_load (m := m) (blk := blkOut) (b := bo)
                (o := oo + outn * 8) (w := (encodeRecord tk.kind tk.start tk.stop : Int))
                hblkOut hb hal (by exact_mod_cast Nat.zero_le _) (by exact_mod_cast henc)
              rw [show oo + 8 * outn = oo + outn * 8 by rw [Nat.mul_comm]]
              exact hload
          let envE : Env := env9.update "k" (.int ((k + 1 : Nat) : Int))
          have hkm9 : env9 "k" = some (.int (k : Int)) := by
            simp [env9, envD, env7, env6, env5, env4, env3, env2, env1, Env.update, hk]
          have hnm9 : env9 "n" = some (.int (n : Int)) := by
            simp [env9, envD, env7, env6, env5, env4, env3, env2, env1, Env.update, hn]
          have hstatusE : envE "status" = some (.int (0 : Int)) := by
            simp [envE, env9, envD, env7, env6, env5, env4, env3, env2, env1, Env.update,
              hstatusEnv, hstatus0]
          have h1 : envE "k" = some (.int ((k + 1 : Nat) : Int)) := by
            simp [envE, Env.update]
          have h2 : envE "n" = some (.int (n : Int)) := by
            simp [envE, env9, envD, env7, env6, env5, env4, env3, env2, env1, Env.update, hn]
          have h3 : envE "sp" = some (.int ((sp - 1 : Nat) : Int)) := by
            simp [envE, env9, envD, Env.update]
          have h4 : envE "cap" = some (.int (cap : Int)) := by
            simp [envE, env9, envD, env7, env6, env5, env4, env3, env2, env1, Env.update,
              hcapenv]
          have h5 : envE "outn" = some (.int ((outn + 1 : Nat) : Int)) := by
            simp [envE, env9, Env.update]
          have h6 : envE "status" = some (.int (0 : Int)) := hstatusE
          have h7 : envE "tok" = some (.ptr bt ot) := by
            simp [envE, env9, envD, env7, env6, env5, env4, env3, env2, env1, Env.update, htok]
          have h8 : envE "stack" = some (.ptr bs os) := by
            simp [envE, env9, envD, env7, env6, env5, env4, env3, env2, env1, Env.update, hstack]
          have h9 : envE "out" = some (.ptr bo oo) := by
            simp [envE, env9, envD, env7, env6, env5, env4, env3, env2, env1, Env.update, houtPtr]
          have h10 : k + 1 ≤ n := by omega
          have h12 : tl.length = sp - 1 := htl
          have h15 : (0 : Nat) = 0 ↔
              drive cap [.docValue] (tapeKinds (toks.take (k + 1))) = some tl :=
            ⟨fun _ => hdriveSucc, fun _ => rfl⟩
          have hI : grammarInv bt ot bs os bo oo cap n toks m₀ envE m3 :=
            grammarInv_mk hfoot3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (by omega) h12 (by omega)
              (Or.inl rfl) h15 (fun h => absurd rfl h) houtnSucc hcells' hout'
          have hsteps : Steps ⟨env, m, grammarLoopBody, grammarLoopK⟩
              ⟨env9, m3, sK, grammarLoopK⟩ :=
            Steps_trans hsteps7 (Steps_trans hstepSeq7 (Steps_trans hdispatch hemit))
          exact grammar_pass_live bt ot bs os bo oo cap n toks m₀ hsteps hkn hk64 hn64 hk hn
            hkm9 hnm9 hstatusE hI


/-! ## Total correctness at the contract -/

def grammarPre (args : List Val) (m : Mem) : Prop :=
  ∃ (bt bs bo : Block) (ot os oo : Offset) (n cap : Nat) (toks : List Json.Token),
    args = [.ptr bt ot, .int (n : Int), .ptr bs os, .int (cap : Int), .ptr bo oo] ∧
    toks.length = n ∧ n < 2 ^ 30 ∧ 1 ≤ cap ∧ cap < 2 ^ 64 ∧
    bt ≠ bs ∧ bt ≠ bo ∧ bs ≠ bo ∧
    m.inBounds bt ot (8 * n) = true ∧ m.inBounds bs os (8 * cap) = true ∧
    m.inBounds bo oo (8 * n) = true ∧
    m.writable bs os (8 * cap) = true ∧ m.writable bo oo (8 * n) = true ∧
    ot % 8 = 0 ∧ os % 8 = 0 ∧ oo % 8 = 0 ∧
    (∀ j, j < n → ∃ tk : Json.Token,
      toks.get? j = some tk ∧ tk.start < 2 ^ 30 ∧ tk.stop < 2 ^ 30 ∧
      m.load .u64 bt (ot + 8 * j) = .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)))

def grammarPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (bt bs bo : Block) (ot os oo : Offset) (n cap : Nat) (toks : List Json.Token),
    args = [.ptr bt ot, .int (n : Int), .ptr bs os, .int (cap : Int), .ptr bo oo] ∧
    toks.length = n ∧
    (∀ (j : Nat), j < n → ∃ tk : Json.Token,
      toks.get? j = some tk ∧ tk.start < 2 ^ 30 ∧ tk.stop < 2 ^ 30 ∧
      m.load .u64 bt (ot + 8 * j) = .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int))) ∧
    grammarOutcomePost bt ot bs os bo oo cap n toks m (.ret v m')

def grammarContract : Contract where pre := grammarPre; post := grammarPost

theorem grammar_totalCorrect : SatisfiesTotal grammarFunc grammarContract := by
  intro args m hpre
  rcases hpre with ⟨bt, bs, bo, ot, os, oo, n, cap, toks, hargs, hlen, hn30, hcap1, hcap64,
    hne1, hne2, hne3, hinT, hinS, hinO, hwrS, hwrO, halT, halS, halO, htape⟩
  obtain ⟨blk, hblk, hblksize⟩ : ∃ blk, m.blocks bs = some blk ∧ os + 8 * cap ≤ blk.size := by
    cases hb : m.blocks bs with
    | none => simp [Mem.inBounds, hb] at hinS
    | some blk =>
        exact ⟨blk, rfl, by simpa [Mem.inBounds, hb] using hinS⟩
  obtain ⟨blkOut, hblkOut, hblkOutSize⟩ :
      ∃ blkOut, m.blocks bo = some blkOut ∧ oo + 8 * n ≤ blkOut.size := by
    cases hb : m.blocks bo with
    | none => simp [Mem.inBounds, hb] at hinO
    | some blk =>
        exact ⟨blk, rfl, by simpa [Mem.inBounds, hb] using hinO⟩
  have hblkwr : blk.canWrite os (8 * cap) = true := by
    simpa [Mem.writable, hblk] using hwrS
  have hblkOutWr : blkOut.canWrite oo (8 * n) = true := by
    simpa [Mem.writable, hblkOut] using hwrO
  have hinit : grammarInv bt ot bs os bo oo cap n toks m
      (grammarSetupEnv bt bs bo ot os oo n cap)
      (storedU64 m blk bs os (stateCode .docValue)) :=
    grammar_inv_init bt ot bs os bo oo cap n toks hcap1 hcap64 hn30 hlen hne1 hne2 hne3 htape
      hblk hblksize halS halO hblkwr hblkOut hblkOutSize hblkOutWr
  have hstore0 : storeLValue (grammarSetupEnv bt bs bo ot os oo n cap) m
      (.index (.var "stack" (.ptr .u64)) (.const (.int 0) .u64) .u64) (.int 0)
      = .ok (storedU64 m blk bs os (stateCode .docValue : Int)) := by
    have h := store_ptr_cell (grammarSetupEnv bt bs bo ot os oo n cap) m blk bs os "stack"
      (.const (.int 0) .u64) 0 0
      (grammarSetupEnv_stack bt bs bo ot os oo n cap) (by simp [evalExpr])
      (by simpa [Expr.ty] using interpret_u64_of_lt (by decide : 0 < 2 ^ 64))
      hblk
      (by
        show os + 0 * 8 + 8 ≤ blk.size
        have h8c : 8 ≤ 8 * cap := by
          calc 8 = 8 * 1 := by rw [Nat.mul_one]
            _ ≤ 8 * cap := Nat.mul_le_mul_left 8 hcap1
        have hmul : os + 8 ≤ os + 8 * cap := Nat.add_le_add_left h8c os
        simpa using Nat.le_trans hmul hblksize)
      (by simpa using halS)
      (by
        have h8c : 8 ≤ 8 * cap := by
          calc 8 = 8 * 1 := by rw [Nat.mul_one]
            _ ≤ 8 * cap := Nat.mul_le_mul_left 8 hcap1
        have h8le : os + 8 ≤ os + 8 * cap := Nat.add_le_add_left h8c os
        have hc := Alloc.canWrite_mono (o' := os) (len' := 8) hblkwr (Nat.le_refl os)
          (by simpa using h8le)
        simpa using hc)
    simpa [stateCode] using h
  let A : Stmt := .assign (.local "k") (.const (.int 0) .u64)
  let B : Stmt := .assign (.local "sp") (.const (.int 1) .u64)
  let C : Stmt := .assign (.local "outn") (.const (.int 0) .u64)
  let D : Stmt := .assign (.local "status") (.const (.int 0) .u64)
  let E : Stmt := .assign
    (.index (.var "stack" (.ptr .u64)) (.const (.int 0) .u64) .u64) (.const (.int 0) .u64)
  let rest0 : Stmt := .seq (.while grammarLoopCond grammarLoopBody) grammarExitStmt
  let env0 : Env := bindArgs grammarFunc.params args
  let env1 : Env := env0.update "k" (.int 0)
  let env2 : Env := env1.update "sp" (.int 1)
  let env3 : Env := env2.update "outn" (.int 0)
  let env4 : Env := env3.update "status" (.int 0)
  let m1 : Mem := storedU64 m blk bs os (stateCode .docValue)
  have he4 : env4 = grammarSetupEnv bt bs bo ot os oo n cap := by
    dsimp only [env4, env3, env2, env1, env0]
    rw [hargs]
    rfl
  have hm1 : m1 = storedU64 m blk bs os (stateCode .docValue) := rfl
  have hstore0e : storeLValue env4 m
      (.index (.var "stack" (.ptr .u64)) (.const (.int 0) .u64) .u64) (.int 0)
      = .ok (storedU64 m blk bs os (stateCode .docValue : Int)) := by
    rw [he4]
    exact hstore0
  have h1 : Steps ⟨env0, m, grammarFunc.body, .stop⟩
      ⟨env0, m, grammarSetup, .seq rest0 .stop⟩ :=
    Steps.step Step.seq (Steps.refl _)
  have h2 : Steps ⟨env0, m, grammarSetup, .seq rest0 .stop⟩
      ⟨env0, m, A, .seq (.seq B (.seq C (.seq D E))) (.seq rest0 .stop)⟩ :=
    Steps.step Step.seq (Steps.refl _)
  have h3 : Steps ⟨env0, m, A, .seq (.seq B (.seq C (.seq D E))) (.seq rest0 .stop)⟩
      ⟨env1, m, .seq B (.seq C (.seq D E)), .seq rest0 .stop⟩ :=
    Steps.step (Step.assignLocal (by simp [evalExpr]) (Resume.seq _ _ _ _)) (Steps.refl _)
  have h4 : Steps ⟨env1, m, .seq B (.seq C (.seq D E)), .seq rest0 .stop⟩
      ⟨env1, m, B, .seq (.seq C (.seq D E)) (.seq rest0 .stop)⟩ :=
    Steps.step Step.seq (Steps.refl _)
  have h5 : Steps ⟨env1, m, B, .seq (.seq C (.seq D E)) (.seq rest0 .stop)⟩
      ⟨env2, m, .seq C (.seq D E), .seq rest0 .stop⟩ :=
    Steps.step (Step.assignLocal (by simp [evalExpr]) (Resume.seq _ _ _ _)) (Steps.refl _)
  have h6 : Steps ⟨env2, m, .seq C (.seq D E), .seq rest0 .stop⟩
      ⟨env2, m, C, .seq (.seq D E) (.seq rest0 .stop)⟩ :=
    Steps.step Step.seq (Steps.refl _)
  have h7 : Steps ⟨env2, m, C, .seq (.seq D E) (.seq rest0 .stop)⟩
      ⟨env3, m, .seq D E, .seq rest0 .stop⟩ :=
    Steps.step (Step.assignLocal (by simp [evalExpr]) (Resume.seq _ _ _ _)) (Steps.refl _)
  have h8 : Steps ⟨env3, m, .seq D E, .seq rest0 .stop⟩
      ⟨env3, m, D, .seq E (.seq rest0 .stop)⟩ :=
    Steps.step Step.seq (Steps.refl _)
  have h9 : Steps ⟨env3, m, D, .seq E (.seq rest0 .stop)⟩
      ⟨env4, m, E, .seq rest0 .stop⟩ :=
    Steps.step (Step.assignLocal (by simp [evalExpr]) (Resume.seq _ _ _ _)) (Steps.refl _)
  have h10 : Steps ⟨env4, m, E, .seq rest0 .stop⟩ ⟨env4, m1, rest0, .stop⟩ :=
    Steps.step (Step.assignHeap (by simp [evalExpr]) hstore0e (Resume.seq _ _ _ _))
      (Steps.refl _)
  have h11 : Steps ⟨env4, m1, rest0, .stop⟩
      ⟨grammarSetupEnv bt bs bo ot os oo n cap, storedU64 m blk bs os (stateCode .docValue),
        .while grammarLoopCond grammarLoopBody, grammarK⟩ := by
    rw [← he4, ← hm1]
    exact Steps.step Step.seq (Steps.refl _)
  have hsetup : Steps ⟨bindArgs grammarFunc.params args, m, grammarFunc.body, .stop⟩
      ⟨grammarSetupEnv bt bs bo ot os oo n cap,
        storedU64 m blk bs os (stateCode .docValue),
        .while grammarLoopCond grammarLoopBody, grammarK⟩ :=
    Steps_trans h1 (Steps_trans h2 (Steps_trans h3 (Steps_trans h4
      (Steps_trans h5 (Steps_trans h6 (Steps_trans h7 (Steps_trans h8
        (Steps_trans h9 (Steps_trans h10 h11)))))))))
  obtain ⟨o, hP, hHalt⟩ := @while_rule grammarLoopCond grammarLoopBody grammarK
    (grammarInv bt ot bs os bo oo cap n toks m) grammarVariant
    (grammarOutcomePost bt ot bs os bo oo cap n toks m)
    (grammarSetupEnv bt bs bo ot os oo n cap)
    (storedU64 m blk bs os (stateCode .docValue))
    hinit
    (fun env mem hI hc => grammar_pass bt ot bs os bo oo cap n toks m env mem hI hc)
    (fun env mem hI hc => grammar_exit bt ot bs os bo oo cap n toks m env mem hI hc)
    (fun env mem f hI hc => grammar_faultless bt ot bs os bo oo cap n toks m env mem f hI hc)
  rcases hP with ⟨v, m', ho, hrest⟩
  subst ho
  refine ⟨v, m', ?_, ?_⟩
  · exact Steps.sound hsetup hHalt
  · exact ⟨bt, bs, bo, ot, os, oo, n, cap, toks, hargs, hlen, htape, ⟨v, m', rfl, hrest⟩⟩

/-! ## Accept/refuse agreement at the call boundary -/

theorem grammar_agreement (args : List Val) (m : Mem) (h : grammarPre args m) :
  ∃ (bt bs bo : Block) (ot os oo : Offset) (n cap : Nat) (toks : List Json.Token)
    (v : Val) (m' : Mem),
    args = [.ptr bt ot, .int (n : Int), .ptr bs os, .int (cap : Int), .ptr bo oo] ∧
    toks.length = n ∧
    (∀ (j : Nat), j < n → ∃ tk : Json.Token,
      toks.get? j = some tk ∧ tk.start < 2 ^ 30 ∧ tk.stop < 2 ^ 30 ∧
      m.load .u64 bt (ot + 8 * j) = .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int))) ∧
    HaltsTo (initState grammarFunc args m) (.ret v m') ∧
    (v = .int ((structTokens toks).length : Int) ↔
      StructValid (tapeKinds toks) ∧ depth (tapeKinds toks) < cap) ∧
    (v = .int ((2 ^ 64 - 1 : Nat) : Int) ↔
      ¬ (StructValid (tapeKinds toks) ∧ depth (tapeKinds toks) < cap)) ∧
    (StructValid (tapeKinds toks) ∧ depth (tapeKinds toks) < cap →
      ∀ (j : Nat) (tk : Json.Token), j < (structTokens toks).length →
        (structTokens toks).get? j = some tk →
        m'.load .u64 bo (oo + 8 * j) =
          .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int))) := by
  obtain ⟨v, m', hhalt, hpost⟩ := grammar_totalCorrect args m h
  obtain ⟨bt, bs, bo, ot, os, oo, n, cap, toks, hargs, hlen, htape, hout⟩ := hpost
  obtain ⟨v₀, m₀, ho, hbranch, hframe⟩ := hout
  injection ho with hv hm
  subst hv
  subst hm
  obtain ⟨bt₀, bs₀, bo₀, ot₀, os₀, oo₀, n₀, cap₀, toks₀, hargs₀, hlen₀, hn₀, hcap1₀,
    hcap64₀, hne1₀, hne2₀, hne3₀, hinT₀, hinS₀, hinO₀, hwrS₀, hwrO₀, halT₀, halS₀,
    halO₀, htape₀⟩ := h
  have hn : n < 2 ^ 30 := by
    have hsome := congrArg (fun l : List Val => l[1]?) (hargs.symm.trans hargs₀)
    simp at hsome
    have hnEq : n = n₀ := Int.ofNat.inj hsome
    omega
  have hcount : (structTokens toks).length < 2 ^ 64 - 1 := by
    have hle : (structTokens toks).length ≤ toks.length := by
      apply List.length_filter_le
    omega
  have hcountEq : ∀ {a b : Nat}, v = .int (a : Int) → v = .int (b : Int) → a = b := by
    intro a b h1 h2
    exact Int.ofNat.inj (Val.int.inj (h1.symm.trans h2))
  refine ⟨bt, bs, bo, ot, os, oo, n, cap, toks, v, m', hargs, hlen, htape, hhalt, ?_, ?_, ?_⟩
  · rcases hbranch with ⟨hvalid, hdepth, hv, hloads⟩ | ⟨hnot, hv⟩
    · exact ⟨fun _ => ⟨hvalid, hdepth⟩, fun _ => hv⟩
    · exact ⟨fun hc => absurd (hcountEq hc hv) (by omega),
        fun hcon => absurd hcon hnot⟩
  · rcases hbranch with ⟨hvalid, hdepth, hv, hloads⟩ | ⟨hnot, hv⟩
    · exact ⟨fun hs => absurd (hcountEq hs hv) (by omega),
        fun hcon => absurd ⟨hvalid, hdepth⟩ hcon⟩
    · exact ⟨fun _ => hnot, fun _ => hv⟩
  · rcases hbranch with ⟨hvalid, hdepth, hv, hloads⟩ | ⟨hnot, hv⟩
    · intro _
      exact hloads
    · intro hcon
      exact absurd hcon hnot

/-! ## Tape uniqueness -/

/-- Two token lists that decode the same tape cells to `encodeRecord` words of
span-bounded tokens are equal: `encodeRecord` is injective on that domain. -/
theorem tape_decode_unique {bt : Block} {ot : Offset} {n : Nat} {m : Mem}
    {toks₁ toks₂ : List Json.Token}
    (hlen₁ : toks₁.length = n) (hlen₂ : toks₂.length = n)
    (h₁ : ∀ (j : Nat), j < n → ∃ tk : Json.Token,
      toks₁.get? j = some tk ∧ tk.start < 2 ^ 30 ∧ tk.stop < 2 ^ 30 ∧
      m.load .u64 bt (ot + 8 * j) = .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)))
    (h₂ : ∀ (j : Nat), j < n → ∃ tk : Json.Token,
      toks₂.get? j = some tk ∧ tk.start < 2 ^ 30 ∧ tk.stop < 2 ^ 30 ∧
      m.load .u64 bt (ot + 8 * j) = .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int))) :
    toks₁ = toks₂ := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n
  · obtain ⟨t₁, hg₁, hs₁, ht₁, hl₁⟩ := h₁ j hj
    obtain ⟨t₂, hg₂, hs₂, ht₂, hl₂⟩ := h₂ j hj
    have hw : encodeRecord t₁.kind t₁.start t₁.stop
        = encodeRecord t₂.kind t₂.start t₂.stop := by
      have h := hl₁.symm.trans hl₂
      injection h with h'
      injection h' with h''
      exact Int.ofNat.inj h''
    have ht : t₁ = t₂ := by
      have hd := congrArg decodeRecord hw
      rw [decodeRecord_encodeRecord t₁.kind hs₁ ht₁,
          decodeRecord_encodeRecord t₂.kind hs₂ ht₂] at hd
      exact Option.some.inj hd
    simp only [List.get?] at hg₁ hg₂ ⊢
    rw [hg₁, hg₂, ht]
  · rw [List.getElem?_eq_none_iff.2 (show toks₁.length ≤ j by omega),
        List.getElem?_eq_none_iff.2 (show toks₂.length ≤ j by omega)]

/-! ## Non-triviality witnesses -/

-- L1: the state-code round trip
example : stateOfCode? (stateCode .objAfter) = some .objAfter := by decide
example : stateCode .arrFirst = 2 := rfl
example : ¬ stateCode .docValue = stateCode .docDone := by decide

-- L2: table agreement
example : stepTag 2 0 = some (2, 4, 2) := by decide
example : stepTag 3 1 = none := by decide

-- L3: range and packing bounds
example : stepTag 5 10 = some (1, 7, 0) := by decide
example : packTrans 3 9 9 < 2 ^ 64 := by decide

-- L4: the packing round trip
example : packTrans 2 5 7 = 470 := by decide

-- L5: the kernel contract
example : grammarStepKernel.exec [.int 0, .int 6] Mem.empty = .ok (.int 5) Mem.empty := rfl
example : grammarStepKernel.exec [.int 1, .int 6] Mem.empty = .ok (.int 0) Mem.empty := rfl
example : grammarStepKernel.post [.int 0, .int 6] Mem.empty (.int 5) Mem.empty :=
  ⟨0, 6, rfl, rfl, rfl⟩

-- L6: drive algebra
example : drive 4 [.docValue] [.openBracket, .closeBracket] = some [.docDone] := by decide
example : drive 1 [.docValue] [.openBracket] = none := by decide

-- L7: the nesting bound
example : depth [.openBracket, .closeBracket] = 1 := by decide
example : depth [.openBracket, .openBrace, .closeBrace, .closeBracket] = 2 := by decide
example : ¬ depth [.openBracket] < 1 := by decide

-- L8: acceptance and refusal, and the structural relation's own witnesses
example : drive 2 [.docValue] [.openBracket, .closeBracket] = some [.docDone] := by decide
example : StructValid [.openBracket, .closeBracket] := V.emptyArr
example : StructValid [.openBracket, .number, .comma, .number, .closeBracket] :=
  V.arr (ArrBody.more (V.atom (by decide)) (ArrBody.last (V.atom (by decide))))
example : StructValid [.openBracket, .openBracket, .closeBracket, .closeBracket] :=
  V.arr (ArrBody.last (V.emptyArr (rest := [.closeBracket])))
example : ¬ StructValid [.comma] := by
  intro h
  have hrun := Run_run (Val_to_Run h .docDone []) .docValue rfl trivial
  have hne : driveInf [.docValue] [.comma] ≠ some [.docDone] := by decide
  exact hne hrun
example : ¬ StructValid [.openBracket, .number] := by
  intro h
  have hrun := Run_run (Val_to_Run h .docDone []) .docValue rfl trivial
  have hne : driveInf [.docValue] [.openBracket, .number] ≠ some [.docDone] := by decide
  exact hne hrun

/-! ### Total-correctness and agreement witnesses -/

/-- The witness tape: `[ o`, `number`, `]`, with small canonical spans. -/
def witToks : List Json.Token :=
  [{ kind := .openBracket, start := 0, stop := 1 },
   { kind := .number, start := 2, stop := 3 },
   { kind := .closeBracket, start := 4, stop := 5 }]

/-- The three record words of `witToks`, in tape order. -/
def witWord0 : Nat := encodeRecord .openBracket 0 1
def witWord1 : Nat := encodeRecord .number 2 3
def witWord2 : Nat := encodeRecord .closeBracket 4 5

/-- The heap before the tape is written: fresh, wholly writable blocks — a
24-byte tape at block 1, a 16-byte stack at block 2, a 24-byte out buffer at
block 3. -/
def witBase : Mem :=
  { blocks := fun x =>
      if x = 1 then some (Alloc.fresh 24)
      else if x = 2 then some (Alloc.fresh 16)
      else if x = 3 then some (Alloc.fresh 24)
      else none,
    next := 4 }

/-- The tape block supplied to each of the three word stores. -/
def witTapeBlk0 : Alloc := Alloc.fresh 24
def witTapeBlk1 : Alloc := witTapeBlk0.writeRange 0 (Chunk.encode .u64 (.int (witWord0 : Int)))
def witTapeBlk2 : Alloc := witTapeBlk1.writeRange 8 (Chunk.encode .u64 (.int (witWord1 : Int)))

/-- `witBase` with the three record words written into the tape block. -/
def witMem : Mem :=
  storedU64 (storedU64 (storedU64 witBase witTapeBlk0 1 0 (witWord0 : Int))
    witTapeBlk1 1 8 (witWord1 : Int)) witTapeBlk2 1 16 (witWord2 : Int)

/-- The accepted call: the witness tape at `cap = 2`, so its depth 1 fits. -/
def witArgsAccept : List Val := [.ptr 1 0, .int (3 : Int), .ptr 2 0, .int (2 : Int), .ptr 3 0]

/-- The refused call: the same valid tape at `cap = 1`, so the first push is
cap-full and the run refuses. -/
def witArgsRefuse : List Val := [.ptr 1 0, .int (3 : Int), .ptr 2 0, .int (1 : Int), .ptr 3 0]

theorem witMem_load0 : witMem.load .u64 1 0 = .ok (.int (witWord0 : Int)) := by
  have h0 : (0 : Int) ≤ (witWord0 : Int) := Int.natCast_nonneg _
  have h1 : (witWord0 : Int) < 2 ^ 64 := by
    have := encodeRecord_lt .openBracket (start := 0) (stop := 1) (by decide) (by decide)
    simp only [witWord0] at this ⊢
    exact_mod_cast this
  have hstrip16 :
      (storedU64 (storedU64 (storedU64 witBase witTapeBlk0 1 0 (witWord0 : Int))
        witTapeBlk1 1 8 (witWord1 : Int)) witTapeBlk2 1 16 (witWord2 : Int)).load .u64 1 0
        = (storedU64 (storedU64 witBase witTapeBlk0 1 0 (witWord0 : Int))
            witTapeBlk1 1 8 (witWord1 : Int)).load .u64 1 0 :=
    storedU64_load_disjoint
      (m := storedU64 (storedU64 witBase witTapeBlk0 1 0 (witWord0 : Int))
        witTapeBlk1 1 8 (witWord1 : Int))
      (blk := witTapeBlk2) (b := 1) (o := 16) (w := (witWord2 : Int)) (c := .u64) (o' := 0)
      (by simp [storedU64, witTapeBlk2]) (Or.inl (by decide))
  have hstrip8 :
      (storedU64 (storedU64 witBase witTapeBlk0 1 0 (witWord0 : Int))
        witTapeBlk1 1 8 (witWord1 : Int)).load .u64 1 0
        = (storedU64 witBase witTapeBlk0 1 0 (witWord0 : Int)).load .u64 1 0 :=
    storedU64_load_disjoint
      (m := storedU64 witBase witTapeBlk0 1 0 (witWord0 : Int))
      (blk := witTapeBlk1) (b := 1) (o := 8) (w := (witWord1 : Int)) (c := .u64) (o' := 0)
      (by simp [storedU64, witTapeBlk1]) (Or.inl (by decide))
  unfold witMem
  rw [hstrip16, hstrip8]
  exact storedU64_load (m := witBase) (blk := witTapeBlk0) (b := 1) (o := 0)
    (w := (witWord0 : Int)) (by simp [witBase, witTapeBlk0]) (by decide) (by decide) h0 h1

theorem witMem_load1 : witMem.load .u64 1 8 = .ok (.int (witWord1 : Int)) := by
  have h0 : (0 : Int) ≤ (witWord1 : Int) := Int.natCast_nonneg _
  have h1 : (witWord1 : Int) < 2 ^ 64 := by
    have := encodeRecord_lt .number (start := 2) (stop := 3) (by decide) (by decide)
    simp only [witWord1] at this ⊢
    exact_mod_cast this
  have hstrip16 :
      (storedU64 (storedU64 (storedU64 witBase witTapeBlk0 1 0 (witWord0 : Int))
        witTapeBlk1 1 8 (witWord1 : Int)) witTapeBlk2 1 16 (witWord2 : Int)).load .u64 1 8
        = (storedU64 (storedU64 witBase witTapeBlk0 1 0 (witWord0 : Int))
            witTapeBlk1 1 8 (witWord1 : Int)).load .u64 1 8 :=
    storedU64_load_disjoint
      (m := storedU64 (storedU64 witBase witTapeBlk0 1 0 (witWord0 : Int))
        witTapeBlk1 1 8 (witWord1 : Int))
      (blk := witTapeBlk2) (b := 1) (o := 16) (w := (witWord2 : Int)) (c := .u64) (o' := 8)
      (by simp [storedU64, witTapeBlk2]) (Or.inl (by decide))
  unfold witMem
  rw [hstrip16]
  exact storedU64_load (m := storedU64 witBase witTapeBlk0 1 0 (witWord0 : Int))
    (blk := witTapeBlk1) (b := 1) (o := 8) (w := (witWord1 : Int))
    (by simp [storedU64, witTapeBlk1]) (by decide) (by decide) h0 h1

theorem witMem_load2 : witMem.load .u64 1 16 = .ok (.int (witWord2 : Int)) := by
  have h0 : (0 : Int) ≤ (witWord2 : Int) := Int.natCast_nonneg _
  have h1 : (witWord2 : Int) < 2 ^ 64 := by
    have := encodeRecord_lt .closeBracket (start := 4) (stop := 5) (by decide) (by decide)
    simp only [witWord2] at this ⊢
    exact_mod_cast this
  unfold witMem
  exact storedU64_load
    (m := storedU64 (storedU64 witBase witTapeBlk0 1 0 (witWord0 : Int))
      witTapeBlk1 1 8 (witWord1 : Int))
    (blk := witTapeBlk2) (b := 1) (o := 16) (w := (witWord2 : Int))
    (by simp [storedU64, witTapeBlk2]) (by decide) (by decide) h0 h1

/-- The witness tape decodes the three cells of `witMem`. -/
theorem witMem_tape : ∀ (j : Nat), j < 3 → ∃ tk : Json.Token,
    witToks.get? j = some tk ∧ tk.start < 2 ^ 30 ∧ tk.stop < 2 ^ 30 ∧
    witMem.load .u64 1 (0 + 8 * j) = .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)) := by
  intro j hj
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl | rfl
  · exact ⟨{ kind := .openBracket, start := 0, stop := 1 },
      by decide, by decide, by decide, by simpa [witWord0] using witMem_load0⟩
  · exact ⟨{ kind := .number, start := 2, stop := 3 },
      by decide, by decide, by decide, by simpa [witWord1] using witMem_load1⟩
  · exact ⟨{ kind := .closeBracket, start := 4, stop := 5 },
      by decide, by decide, by decide, by simpa [witWord2] using witMem_load2⟩

theorem witPre_accept : grammarPre witArgsAccept witMem := by
  refine ⟨1, 2, 3, 0, 0, 0, 3, 2, witToks, rfl, rfl, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide,
    witMem_tape⟩
  · decide
  · decide
  · decide
  · decide
  · decide

theorem witPre_refuse : grammarPre witArgsRefuse witMem := by
  refine ⟨1, 2, 3, 0, 0, 0, 3, 1, witToks, rfl, rfl, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide,
    witMem_tape⟩
  · decide
  · decide
  · decide
  · decide
  · decide

-- L10: the contract's post is inhabited at an admitted call
example : ∃ (v : Val) (m' : Mem),
    HaltsTo (initState grammarFunc witArgsAccept witMem) (.ret v m') ∧
    grammarPost witArgsAccept witMem v m' :=
  grammar_totalCorrect _ _ witPre_accept

/-- L11, accepted instance: the call returns the structural count 2. -/
example : ∃ (v : Val) (m' : Mem),
    HaltsTo (initState grammarFunc witArgsAccept witMem) (.ret v m') ∧
    v = .int (2 : Int) := by
  obtain ⟨bt, bs, bo, ot, os, oo, n, cap, toks, v, m', hargs, hlen, htape, hhalt, hiff1,
    hiff2, hem⟩ := grammar_agreement witArgsAccept witMem witPre_accept
  have hargs' := hargs
  unfold witArgsAccept at hargs'
  injection hargs' with hp h2
  injection h2 with hn h3
  injection h3 with hs h4
  injection h4 with hc h5
  injection h5 with hb _
  have hbt : bt = 1 := (Val.ptr.inj hp).1.symm
  have hot : ot = 0 := (Val.ptr.inj hp).2.symm
  have hn3 : n = 3 := (Int.ofNat.inj (Val.int.inj hn)).symm
  have hcap2 : cap = 2 := (Int.ofNat.inj (Val.int.inj hc)).symm
  subst hbt
  subst hot
  subst hn3
  subst hcap2
  have htoks : toks = witToks :=
    tape_decode_unique hlen (by rfl) htape witMem_tape
  refine ⟨v, m', hhalt, ?_⟩
  have hvalid : StructValid (tapeKinds toks) := by
    rw [htoks]
    exact V.arr (ArrBody.last (V.atom (by decide)))
  have hdepth : depth (tapeKinds toks) < 2 := by
    rw [htoks]
    decide
  have hv : v = .int ((structTokens toks).length : Int) := hiff1.mpr ⟨hvalid, hdepth⟩
  rw [hv, htoks]
  decide

/-- L11, cap-full refused instance: a valid structure deeper than the cap
returns the sentinel, and the count claim is false. -/
example : ∃ (v : Val) (m' : Mem),
    HaltsTo (initState grammarFunc witArgsRefuse witMem) (.ret v m') ∧
    v = .int ((2 ^ 64 - 1 : Nat) : Int) ∧
    ¬ v = .int ((structTokens witToks).length : Int) := by
  obtain ⟨bt, bs, bo, ot, os, oo, n, cap, toks, v, m', hargs, hlen, htape, hhalt, hiff1,
    hiff2, hem⟩ := grammar_agreement witArgsRefuse witMem witPre_refuse
  have hargs' := hargs
  unfold witArgsRefuse at hargs'
  injection hargs' with hp h2
  injection h2 with hn h3
  injection h3 with hs h4
  injection h4 with hc h5
  injection h5 with hb _
  have hbt : bt = 1 := (Val.ptr.inj hp).1.symm
  have hot : ot = 0 := (Val.ptr.inj hp).2.symm
  have hn3 : n = 3 := (Int.ofNat.inj (Val.int.inj hn)).symm
  have hcap1 : cap = 1 := (Int.ofNat.inj (Val.int.inj hc)).symm
  subst hbt
  subst hot
  subst hn3
  subst hcap1
  have htoks : toks = witToks :=
    tape_decode_unique hlen (by rfl) htape witMem_tape
  have hnot : ¬ (StructValid (tapeKinds toks) ∧ depth (tapeKinds toks) < 1) := by
    rw [htoks]
    intro hcon
    have hlt : depth (tapeKinds witToks) < 1 := hcon.2
    have hd : depth (tapeKinds witToks) = 1 := by decide
    omega
  have hv : v = .int ((2 ^ 64 - 1 : Nat) : Int) := hiff2.mpr hnot
  refine ⟨v, m', hhalt, hv, ?_⟩
  rw [← htoks]
  intro hc
  exact hnot (hiff1.mp hc)

/-! ## Executable spot checks -/

#guard decide (stepTag 2 0 = some (2, 4, 2))
#guard decide (stepTag 3 1 = none)
#guard decide (packTrans 2 5 7 = 470)
#guard decide (packTrans 2 5 7 % 4 = 2 ∧ packTrans 2 5 7 / 4 % 16 = 5 ∧
  packTrans 2 5 7 / 64 = 7)
#guard decide (drive 2 [.docValue] [.openBracket, .closeBracket] = some [.docDone])
#guard decide (drive 1 [.docValue] [.openBracket] = none)

/-! ## Axiom report -/

#print axioms stateOfCode?_stateCode
#print axioms stepTag_stateCode
#print axioms packTriple_range
#print axioms packTrans_unpack
#print axioms grammarStepKernel_satisfies
#print axioms drive_append
#print axioms drive_stack_bound
#print axioms drive_depth_lt_cap
#print axioms drive_accept_iff
#print axioms grammar_inv_init
#print axioms grammar_pass
#print axioms grammar_exit
#print axioms grammar_faultless
#print axioms grammar_totalCorrect
#print axioms grammar_agreement
#print axioms tape_decode_unique

end Sealean.Examples
