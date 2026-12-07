/-
The full scalar JSON parser over the shipped C entry: the token recogniser, the
lexing loop, the explicit bounded nesting stack, and the reference observation
the entry returns.

The reference vocabulary in this module is the byte-level tokenizer of
`Sealean/Json/Walk.lean` and the structural machine of
`Sealean/Examples/Grammar.lean` at the pinned limits. The proved statement is
about the shipped `json_parse`: on every admitted call it terminates, does not
fault, writes only the tape region, and returns the reference status; when the
status is `ok` the tape decodes to the reference token list. No agreement with
Lean-LLVM is claimed here, and the refusal payload beyond the status word is out
of scope.
-/

import Sealean.Examples.ParserSlice
import Sealean.Examples.ParserScalars
import Sealean.Examples.Grammar
import Sealean.Examples.FullGrammar
import Sealean.Json.Abi
import Sealean.Json.Walk
import Sealean.Proofs.While

namespace Sealean.Examples

open Sealean Sealean.Contracts Sealean.Json Sealean.Proofs Sealean.Json.Walk

/-! ## Reference policy: token prefix, lexer budget and status -/

/-- The record capacity a call's `cap` grants: `cap` counts the two header words
and the records, so `cap < 2` grants no record and larger caps grant `cap - 2`. -/
def fullRefMaxTokens (cap : Nat) : Nat :=
  if 2 ≤ cap then cap - 2 else 0

/-- The canonical token prefix from `i`, fuelled by the remaining bytes. Each
token consumes at least one byte, so the `bs.length + 1` fuel of `refLex` reads
the whole input. -/
def refLexAux (bs : Json.Bytes) : Nat → Nat → List Json.Token
  | 0, _ => []
  | fuel + 1, i =>
      let j := skipWs bs i
      if j < bs.length then
        match tokenAt bs j with
        | none => []
        | some tk => tk :: refLexAux bs fuel tk.stop
      else []

/-- The canonical token prefix of the input. -/
def refLex (bs : Json.Bytes) : List Json.Token := refLexAux bs (bs.length + 1) 0

/-- The number of records the lexer writes: the prefix capped by the budget. -/
def refLexCount (bs : Json.Bytes) (cap : Nat) : Nat :=
  Nat.min (refLex bs).length (fullRefMaxTokens cap)

/-- The lexer's own status, with the capacity ahead of coverage. -/
def refLexStatus (bs : Json.Bytes) (cap : Nat) : Json.Status :=
  if fullRefMaxTokens cap < (refLex bs).length then .outOfCapacity
  else if Walk.tokenize bs = none then .invalid
  else .ok

/-- The machine's status over a token tape: `0` exactly at the end on
`[.docDone]`, `3` at a push the nine-frame stack refuses, and `1` otherwise. -/
def machineStatus (toks : List Json.Token) : Json.Status :=
  match consume 9 [.docValue] toks 0 with
  | (k, stk) =>
      if k = toks.length then
        (if stk = [.docDone] then .ok else .invalid)
      else
        match toks.get? k with
        | some tk =>
            match stepStkInf stk tk.kind with
            | some _ => .depthExceeded
            | none => .invalid
        | none => .invalid

/-- The lexer's return word: the record count in the high bits and the lexer
status in the low nibble. -/
def lexCode (st : Json.Status) (count : Nat) : Nat :=
  count * 16 + Json.Abi.statusCode st

/-- The status the shipped entry must return. -/
def refStatus (bs : Json.Bytes) (cap : Nat) : Json.Status :=
  if 2 ^ 30 ≤ bs.length then .inputTooLong
  else if fullRefMaxTokens cap < (refLex bs).length then .outOfCapacity
  else if Walk.tokenize bs = none then .invalid
  else machineStatus (refLex bs)

/-! ## Reference agreement -/

/-- On success the canonical prefix is the reference tokenizer's list. -/
theorem refLex_eq_of_tokenize {bs : Json.Bytes} {toks : List Json.Token}
    (h : Walk.tokenize bs = some toks) : refLex bs = toks := by
  have key : ∀ fuel i, bs.length + 1 ≤ fuel + i → ∀ toks,
      tokenizeFrom bs i = some toks → refLexAux bs fuel i = toks := by
    intro fuel
    induction fuel with
    | zero =>
        intro i hi toks ht
        have hge : bs.length ≤ i := by omega
        have ht0 : tokenizeFrom bs i = some [] := tokenizeFrom_end bs hge
        rw [ht0] at ht
        have hnil : ([] : List Json.Token) = toks := by simpa using ht
        simpa [refLexAux] using hnil
    | succ fuel ih =>
        intro i hi toks ht
        simp only [refLexAux]
        by_cases hj : skipWs bs i < bs.length
        · rw [if_pos hj]
          cases htk : tokenAt bs (skipWs bs i) with
          | none =>
              exfalso
              rw [tokenizeFrom.eq_1] at ht
              simp only [hj, if_pos] at ht
              rw [htk] at ht
              exact absurd ht (by simp)
          | some tk =>
              have hstep := tokenizeFrom_step (bs := bs) (i := i) (tk := tk) hj htk
              rw [hstep] at ht
              rw [Option.map_eq_some_iff] at ht
              obtain ⟨rest, hrest, hcons⟩ := ht
              have hb := tokenAt_stop_bounds htk
              have hile : i ≤ skipWs bs i := skipWs_ge bs i
              have hnext : bs.length + 1 ≤ fuel + tk.stop := by omega
              dsimp only
              rw [← hcons, ih tk.stop hnext rest hrest]
        · rw [if_neg hj]
          have hnot : ¬ skipWs bs i < bs.length := by omega
          have ht0 : tokenizeFrom bs i = some [] := by
            rw [tokenizeFrom.eq_1]
            simp [hnot]
          rw [ht0] at ht
          simpa using ht
  have h0 : tokenizeFrom bs 0 = some toks := by simpa [Walk.tokenize] using h
  have := key (bs.length + 1) 0 (by omega) toks h0
  simpa [refLex] using this

/-- The canonical prefix has at most one token per input byte. -/
theorem refLex_length_le (bs : Json.Bytes) :
    (refLex bs).length ≤ bs.length := by
  have key : ∀ fuel i, i ≤ bs.length →
      (refLexAux bs fuel i).length ≤ bs.length - i := by
    intro fuel
    induction fuel with
    | zero =>
        intro i hi
        simp [refLexAux]
    | succ fuel ih =>
        intro i hi
        simp only [refLexAux]
        by_cases hj : skipWs bs i < bs.length
        · rw [if_pos hj]
          cases htk : tokenAt bs (skipWs bs i) with
          | none => simp
          | some tk =>
              simp only [List.length_cons]
              have hb := tokenAt_stop_bounds htk
              have hile : i ≤ skipWs bs i := skipWs_ge bs i
              have hrec := ih tk.stop (by omega)
              omega
        · rw [if_neg hj]
          simp
  simpa [refLex] using key (bs.length + 1) 0 (by omega)

/-- A success status implies the lexer status is `ok`. -/
theorem refLexStatus_ok_of_refStatus_ok {bs : Json.Bytes} {cap : Nat}
    (h : refStatus bs cap = .ok) : refLexStatus bs cap = .ok := by
  unfold refStatus at h
  by_cases h30 : 2 ^ 30 ≤ bs.length
  · rw [if_pos h30] at h
    exact absurd h (by decide)
  · rw [if_neg h30] at h
    by_cases hc : fullRefMaxTokens cap < (refLex bs).length
    · rw [if_pos hc] at h
      exact absurd h (by decide)
    · rw [if_neg hc] at h
      by_cases ht : Walk.tokenize bs = none
      · rw [if_pos ht] at h
        exact absurd h (by decide)
      · unfold refLexStatus
        rw [if_neg hc, if_neg ht]

/-- The lexer's count never exceeds the prefix length. -/
theorem refLexCount_le_length (bs : Json.Bytes) (cap : Nat) :
    refLexCount bs cap ≤ (refLex bs).length := by
  unfold refLexCount
  exact Nat.min_le_left _ _

/-- On `ok` the lexer writes the whole prefix. -/
theorem refLexCount_eq_length {bs : Json.Bytes} {cap : Nat}
    (h : refLexStatus bs cap = .ok) :
    refLexCount bs cap = (refLex bs).length := by
  unfold refLexStatus at h
  by_cases hc : fullRefMaxTokens cap < (refLex bs).length
  · rw [if_pos hc] at h
    exact absurd h (by decide)
  · unfold refLexCount
    exact Nat.min_eq_left (Nat.le_of_not_lt hc)

/-- On `outOfCapacity` the lexer writes the whole budget. -/
theorem refLexCount_eq_maxTokens {bs : Json.Bytes} {cap : Nat}
    (h : refLexStatus bs cap = .outOfCapacity) :
    refLexCount bs cap = fullRefMaxTokens cap := by
  unfold refLexStatus at h
  by_cases hc : fullRefMaxTokens cap < (refLex bs).length
  · unfold refLexCount
    exact Nat.min_eq_right (Nat.le_of_lt hc)
  · rw [if_neg hc] at h
    by_cases ht : Walk.tokenize bs = none
    · rw [if_pos ht] at h
      exact absurd h (by decide)
    · rw [if_neg ht] at h
      exact absurd h (by decide)

/-- The nesting scan never exceeds the token count. -/
theorem depth_le_length (ks : List Json.Kind) : depth ks ≤ ks.length := by
  have key : ∀ (cur mx : Nat) (ks : List Json.Kind),
      cur ≤ mx → depthAux cur mx ks ≤ mx + ks.length := by
    intro cur mx ks
    induction ks generalizing cur mx with
    | nil => intro _; simp [depthAux]
    | cons k ks ih =>
        intro hcm
        cases ho : opens k with
        | true =>
            rw [depthAux_open cur mx k ks ho]
            have h1 : cur + 1 ≤ max mx (cur + 1) := Nat.le_max_right _ _
            have h2 : max mx (cur + 1) ≤ mx + 1 :=
              Nat.max_le.mpr ⟨by omega, by omega⟩
            refine Nat.le_trans (ih (cur + 1) (max mx (cur + 1)) h1) ?_
            simp only [List.length_cons]
            omega
        | false =>
            cases hc : closes k with
            | true =>
                rw [depthAux_close cur mx k ks ho hc]
                refine Nat.le_trans (ih (cur - 1) mx (by omega)) ?_
                simp only [List.length_cons]
                omega
            | false =>
                rw [depthAux_other cur mx k ks ho hc]
                refine Nat.le_trans (ih cur mx hcm) ?_
                simp only [List.length_cons]
                omega
  have h0 : depthAux 0 0 ks ≤ 0 + ks.length := key 0 0 ks (by omega)
  simpa [depth] using h0

/-! ## The machine status over a token tape -/

/-- `consume` never moves its index before the start. -/
theorem consume_fst_ge (cap : Nat) (stk : List GState) (toks : List Json.Token) (i : Nat) :
    i ≤ (consume cap stk toks i).1 := by
  induction toks generalizing stk i with
  | nil => simp [consume]
  | cons tk tks ih =>
      cases hs : stepStk cap stk tk.kind with
      | none => simp [consume, hs]
      | some stk1 =>
          simp only [consume, hs]
          exact Nat.le_trans (Nat.le_succ i) (ih stk1 (i + 1))

/-- The stack a `consume` run stops on is the stack of the prefix it consumed. -/
theorem consume_prefix (cap : Nat) (stk : List GState) (toks : List Json.Token) (i : Nat) :
    ∀ (k : Nat) (stk' : List GState), consume cap stk toks i = (i + k, stk') →
      k ≤ toks.length → consume cap stk (toks.take k) i = (i + k, stk') := by
  induction toks generalizing stk i with
  | nil =>
      intro k stk' h hk
      simp only [List.length_nil] at hk
      have hk0 : k = 0 := Nat.le_zero.mp hk
      rw [hk0] at h ⊢
      simpa [consume] using h
  | cons tk tks ih =>
      intro k stk' h hk
      cases hs : stepStk cap stk tk.kind with
      | none =>
          simp only [consume, hs, Prod.mk.injEq] at h
          obtain ⟨hk0, hstk⟩ := h
          have hkz : k = 0 := by omega
          subst hkz
          subst hstk
          simp [consume]
      | some stk1 =>
          simp only [consume, hs] at h
          have hkpos : 0 < k := by
            have hge := consume_fst_ge cap stk1 tks (i + 1)
            rw [h] at hge
            omega
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
          have hk' : k' ≤ tks.length := by simpa [List.length_cons] using hk
          have hlen : i + (k' + 1) = (i + 1) + k' := by omega
          rw [hlen] at h
          have hrec := ih stk1 (i + 1) k' stk' h hk'
          have htake : (tk :: tks).take (k' + 1) = tk :: tks.take k' := rfl
          rw [htake]
          simp only [consume, hs]
          rw [hrec]
          congr 1
          omega

/-- A capped step that fails while the cap-free step succeeds means the stack
was already at the cap. -/
theorem stepStk_none_inf_some_length {cap : Nat} {stk : List GState} {k : Json.Kind}
    (hnone : stepStk cap stk k = none) (hinf : (stepStkInf stk k).isSome) :
    cap ≤ stk.length := by
  match stk with
  | [] =>
      simp [stepStkInf] at hinf
  | s :: tl =>
      cases hst : stepState s k with
      | none => simp [stepStkInf, hst] at hinf
      | some act =>
          rw [stepStk, hst] at hnone
          simp only [Option.bind_some] at hnone
          cases act with
          | replace t => simp [applyAction] at hnone
          | push t c =>
              simp only [applyAction] at hnone
              split at hnone
              · simp at hnone
              · rename_i hge
                simp only [List.length_cons]
                omega
          | pop => simp [applyAction] at hnone

/-- A `consume` run that stops before the end stopped at a token whose capped
step is `none`. -/
theorem consume_stop_step_none (cap : Nat) (stk : List GState) (toks : List Json.Token)
    (i : Nat) (h : (consume cap stk toks i).1 < i + toks.length) :
    ∃ tk, toks.get? ((consume cap stk toks i).1 - i) = some tk ∧
      stepStk cap (consume cap stk toks i).2 tk.kind = none := by
  induction toks generalizing stk i with
  | nil => simp [consume] at h
  | cons tk tks ih =>
      cases hs : stepStk cap stk tk.kind with
      | none =>
          exact ⟨tk, by simp [consume, hs, List.get?], by simpa [consume, hs] using hs⟩
      | some stk1 =>
          simp only [consume, hs] at h ⊢
          have h' : (consume cap stk1 tks (i + 1)).1 < (i + 1) + tks.length := by
            rw [List.length_cons] at h
            omega
          obtain ⟨tk', hget, hstep⟩ := ih stk1 (i + 1) h'
          refine ⟨tk', ?_, hstep⟩
          have hge := consume_fst_ge cap stk1 tks (i + 1)
          have hidx : (consume cap stk1 tks (i + 1)).1 - i =
              ((consume cap stk1 tks (i + 1)).1 - (i + 1)) + 1 := by omega
          rw [hidx]
          simpa [List.get?] using hget

/-- The cap-free run composes over an appended kind list. -/
theorem driveInf_append (stk : List GState) (p q : List Json.Kind) :
    driveInf stk (p ++ q) = (driveInf stk p).bind (fun s => driveInf s q) := by
  induction p generalizing stk with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.cons_append, driveInf, Option.bind_eq_bind]
      cases h : stepStkInf stk k with
      | none => simp
      | some stk' =>
          simp only [Option.bind_some]
          exact ih stk'

/-- The status assigned to a stopped `consume` run. -/
def machineStatusStep (toks : List Json.Token) (k : Nat) (stk : List GState) : Json.Status :=
  if k = toks.length then
    (if stk = [.docDone] then .ok else .invalid)
  else
    match toks.get? k with
    | some tk =>
        match stepStkInf stk tk.kind with
        | some _ => .depthExceeded
        | none => .invalid
    | none => .invalid

/-- A stopped run's status is never one of the lexer's refusal statuses. -/
theorem machineStatusStep_ne_refusal (toks : List Json.Token) (k : Nat) (stk : List GState) :
    machineStatusStep toks k stk ≠ .inputTooLong ∧
      machineStatusStep toks k stk ≠ .outOfCapacity := by
  unfold machineStatusStep
  by_cases hk : k = toks.length
  · rw [if_pos hk]
    by_cases hd : stk = [.docDone] <;> simp [hd]
  · rw [if_neg hk]
    cases h : toks.get? k with
    | none => simp
    | some tk => cases hs : stepStkInf stk tk.kind <;> simp [hs]

/-- The machine status, read off the `consume` result. -/
theorem machineStatus_eq_of_consume (toks : List Json.Token) (k : Nat) (stk : List GState)
    (hcons : consume 9 [.docValue] toks 0 = (k, stk)) :
    machineStatus toks = machineStatusStep toks k stk := by
  unfold machineStatus machineStatusStep
  rw [hcons]

/-- The machine status is never `inputTooLong`. -/
theorem machineStatus_ne_inputTooLong (toks : List Json.Token) :
    machineStatus toks ≠ .inputTooLong := by
  obtain ⟨k, stk, hcons⟩ : ∃ k stk, consume 9 [.docValue] toks 0 = (k, stk) := ⟨_, _, rfl⟩
  rw [machineStatus_eq_of_consume toks k stk hcons]
  exact (machineStatusStep_ne_refusal toks k stk).1

/-- The machine status is never `outOfCapacity`. -/
theorem machineStatus_ne_outOfCapacity (toks : List Json.Token) :
    machineStatus toks ≠ .outOfCapacity := by
  obtain ⟨k, stk, hcons⟩ : ∃ k stk, consume 9 [.docValue] toks 0 = (k, stk) := ⟨_, _, rfl⟩
  rw [machineStatus_eq_of_consume toks k stk hcons]
  exact (machineStatusStep_ne_refusal toks k stk).2

/-- A token tape whose capped run stops before the end at a refused push reports
`depthExceeded`. -/
theorem machineStatus_depthExceeded_of_witness {toks : List Json.Token} {k : Nat}
    {stk : List GState} {tk : Json.Token} (hk : k < toks.length)
    (hget : toks.get? k = some tk)
    (hdrive : drive 9 [.docValue] (tapeKinds (toks.take k)) = some stk)
    (hnone : stepStk 9 stk tk.kind = none)
    (hinf : (stepStkInf stk tk.kind).isSome) :
    machineStatus toks = .depthExceeded := by
  have hcons := consume_eq_take_of_fail 9 [.docValue] toks k stk tk hget hdrive hnone
  rw [machineStatus_eq_of_consume toks k stk hcons]
  unfold machineStatusStep
  rw [if_neg (by omega)]
  cases hstep : stepStkInf stk tk.kind with
  | none => rw [hstep] at hinf; simp at hinf
  | some stk' => simp only [hget, hstep]

/-- `machineStatus` is `ok` exactly on capped acceptance. -/
theorem machineStatus_ok_iff (toks : List Json.Token) :
    machineStatus toks = .ok ↔
      drive 9 [.docValue] (tapeKinds toks) = some [.docDone] := by
  constructor
  · intro h
    obtain ⟨k, stk, hcons⟩ : ∃ k stk, consume 9 [.docValue] toks 0 = (k, stk) := ⟨_, _, rfl⟩
    rw [machineStatus_eq_of_consume toks k stk hcons] at h
    unfold machineStatusStep at h
    by_cases hk : k = toks.length
    · rw [if_pos hk] at h
      by_cases hd : stk = [.docDone]
      · rw [if_pos hd] at h
        have hc : consume 9 [.docValue] toks 0 = (0 + toks.length, [.docDone]) := by
          rw [hcons, hk, hd]
          simp
        simpa using drive_eq_of_consume 9 [.docValue] [.docDone] toks 0 hc
      · rw [if_neg hd] at h
        exact absurd h (by decide)
    · rw [if_neg hk] at h
      have hklt : k < toks.length := by
        have := consume_fst_le 9 [.docValue] toks 0
        rw [hcons] at this
        omega
      obtain ⟨tk, hget⟩ : ∃ tk, toks.get? k = some tk := by
        refine ⟨toks[k]'hklt, ?_⟩
        simpa [List.get?] using
          (List.getElem?_eq_some_getElem_iff (xs := toks) (i := k) hklt).mpr trivial
      cases hstep : stepStkInf stk tk.kind with
      | none =>
          simp only [hget, hstep] at h
          exact absurd h (by decide)
      | some stk2 =>
          simp only [hget, hstep] at h
          exact absurd h (by decide)
  · intro h
    have hcons := consume_eq_of_drive 9 [.docValue] toks 0 h
    rw [machineStatus_eq_of_consume toks (0 + toks.length) [.docDone] hcons]
    unfold machineStatusStep
    rw [if_pos (by simp)]
    rw [if_pos rfl]

/-- `machineStatus` is `invalid` exactly off capped acceptance and off a
refused push. -/
theorem machineStatus_invalid_iff (toks : List Json.Token) :
    machineStatus toks = .invalid ↔
      drive 9 [.docValue] (tapeKinds toks) ≠ some [.docDone] ∧
        ¬ ∃ (k : Nat) (stk : List GState) (tk : Json.Token),
            k < toks.length ∧ toks.get? k = some tk ∧
              drive 9 [.docValue] (tapeKinds (toks.take k)) = some stk ∧
                stepStk 9 stk tk.kind = none ∧ (stepStkInf stk tk.kind).isSome := by
  constructor
  · intro h
    obtain ⟨k, stk, hcons⟩ : ∃ k stk, consume 9 [.docValue] toks 0 = (k, stk) := ⟨_, _, rfl⟩
    rw [machineStatus_eq_of_consume toks k stk hcons] at h
    unfold machineStatusStep at h
    by_cases hk : k = toks.length
    · rw [if_pos hk] at h
      by_cases hd : stk = [.docDone]
      · rw [if_pos hd] at h
        exact absurd h (by decide)
      · rw [if_neg hd] at h
        refine ⟨?_, ?_⟩
        · intro hacc
          have hc : consume 9 [.docValue] toks 0 = (0 + toks.length, stk) := by
            rw [hcons, hk]
            simp
          have hdrive := drive_eq_of_consume 9 [.docValue] stk toks 0 hc
          rw [hdrive] at hacc
          injection hacc with hstk
          exact hd hstk
        · rintro ⟨k', stk', tk', hk', hget, hdrive, hnone, hinf⟩
          have hc := consume_eq_take_of_fail 9 [.docValue] toks k' stk' tk' hget hdrive hnone
          rw [hc] at hcons
          simp only [Prod.mk.injEq] at hcons
          omega
    · rw [if_neg hk] at h
      have hklt : k < toks.length := by
        have := consume_fst_le 9 [.docValue] toks 0
        rw [hcons] at this
        omega
      obtain ⟨tk, hget⟩ : ∃ tk, toks.get? k = some tk := by
        refine ⟨toks[k]'hklt, ?_⟩
        simpa [List.get?] using
          (List.getElem?_eq_some_getElem_iff (xs := toks) (i := k) hklt).mpr trivial
      simp only [hget] at h
      cases hstep : stepStkInf stk tk.kind with
      | some stk2 =>
          simp only [hget, hstep] at h
          exact absurd h (by decide)
      | none =>
          refine ⟨?_, ?_⟩
          · have hlt := drive_none_of_consume_lt 9 [.docValue] toks 0 (by
              rw [hcons]; simp only; omega)
            rw [hlt]
            simp
          · rintro ⟨k', stk', tk', hk', hget', hdrive, hnone, hinf⟩
            have hc := consume_eq_take_of_fail 9 [.docValue] toks k' stk' tk' hget' hdrive hnone
            rw [hc] at hcons
            simp only [Prod.mk.injEq] at hcons
            obtain ⟨rfl, rfl⟩ := hcons
            have htk : tk = tk' := by
              rw [hget] at hget'
              exact Option.some.inj hget'
            subst htk
            rw [hstep] at hinf
            simp at hinf
  · rintro ⟨hacc, hnoWit⟩
    obtain ⟨k, stk, hcons⟩ : ∃ k stk, consume 9 [.docValue] toks 0 = (k, stk) := ⟨_, _, rfl⟩
    rw [machineStatus_eq_of_consume toks k stk hcons]
    unfold machineStatusStep
    by_cases hk : k = toks.length
    · rw [if_pos hk]
      by_cases hd : stk = [.docDone]
      · exact absurd (by
          have hc : consume 9 [.docValue] toks 0 = (0 + toks.length, [.docDone]) := by
            rw [hcons, hk, hd]
            simp
          simpa using drive_eq_of_consume 9 [.docValue] [.docDone] toks 0 hc) hacc
      · rw [if_neg hd]
    · rw [if_neg hk]
      have hklt : k < toks.length := by
        have := consume_fst_le 9 [.docValue] toks 0
        rw [hcons] at this
        omega
      obtain ⟨tk, hget⟩ : ∃ tk, toks.get? k = some tk := by
        refine ⟨toks[k]'hklt, ?_⟩
        simpa [List.get?] using
          (List.getElem?_eq_some_getElem_iff (xs := toks) (i := k) hklt).mpr trivial
      obtain ⟨tk', hget', hnone⟩ := consume_stop_step_none 9 [.docValue] toks 0 (by
        rw [hcons]; simp only; omega)
      rw [hcons] at hget' hnone
      simp only [Nat.sub_zero] at hget'
      have htk : tk = tk' := by
        rw [hget] at hget'
        exact Option.some.inj hget'
      subst htk
      have hcons0 : consume 9 [.docValue] toks 0 = (0 + k, stk) := by
        rw [hcons]; simp
      have hdrive : drive 9 [.docValue] (tapeKinds (toks.take k)) = some stk := by
        have hprefix : consume 9 [.docValue] (toks.take k) 0 = (0 + k, stk) :=
          consume_prefix 9 [.docValue] toks 0 k stk hcons0 (by omega)
        exact drive_eq_of_consume 9 [.docValue] stk (toks.take k) 0 (by
          rw [hprefix]
          simp [tapeKinds, List.length_take]
          omega)
      cases hstepInf : stepStkInf stk tk.kind with
      | some stk2 =>
          exact absurd ⟨k, stk, tk, hklt, hget, hdrive, hnone,
            by rw [hstepInf]; rfl⟩ hnoWit
      | none => simp only [hget, hstepInf]

/-- The first failure of the capped run at a fired push is the only difference
from a cap-free accepting run. -/
theorem stepStkInf_some_of_driveInf (toks : List Json.Token) (k : Nat)
    (stk : List GState) (tk : Json.Token) (hget : toks.get? k = some tk)
    (hdrive : drive 9 [.docValue] (tapeKinds (toks.take k)) = some stk)
    (hnone : stepStk 9 stk tk.kind = none)
    (hinf : driveInf [.docValue] (tapeKinds toks) = some [.docDone]) :
    (stepStkInf stk tk.kind).isSome := by
  cases hstep : stepStkInf stk tk.kind with
  | some stk' => rfl
  | none =>
      exfalso
      have hspec := List.getElem?_eq_some_iff.mp hget
      obtain ⟨hlt, hval⟩ := hspec
      have hdrop : toks.drop k = tk :: toks.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        rw [hval]
      have hkinds : tapeKinds toks =
          tapeKinds (toks.take k) ++ (tk.kind :: tapeKinds (toks.drop (k + 1))) := by
        have h1 : tapeKinds toks = tapeKinds (toks.take k) ++ tapeKinds (toks.drop k) := by
          simp [tapeKinds]
        rw [h1, hdrop]
        simp [tapeKinds]
      have hdi : driveInf [.docValue] (tapeKinds (toks.take k)) = some stk :=
        drive_to_inf 9 [.docValue] (tapeKinds (toks.take k)) hdrive
      rw [hkinds, driveInf_append, hdi] at hinf
      simp only [Option.bind_some] at hinf
      dsimp only [driveInf] at hinf
      rw [hstep] at hinf
      simp at hinf

/-- `machineStatus` is `depthExceeded` exactly at a refused push. -/
theorem machineStatus_depthExceeded_iff (toks : List Json.Token) :
    machineStatus toks = .depthExceeded ↔
      ∃ (k : Nat) (stk : List GState) (tk : Json.Token),
        k < toks.length ∧ toks.get? k = some tk ∧
          drive 9 [.docValue] (tapeKinds (toks.take k)) = some stk ∧
            stepStk 9 stk tk.kind = none ∧ (stepStkInf stk tk.kind).isSome := by
  constructor
  · intro h
    obtain ⟨k, stk, hcons⟩ : ∃ k stk, consume 9 [.docValue] toks 0 = (k, stk) := ⟨_, _, rfl⟩
    rw [machineStatus_eq_of_consume toks k stk hcons] at h
    unfold machineStatusStep at h
    by_cases hk : k = toks.length
    · rw [if_pos hk] at h
      by_cases hd : stk = [.docDone]
      · rw [if_pos hd] at h
        exact absurd h (by decide)
      · rw [if_neg hd] at h
        exact absurd h (by decide)
    · rw [if_neg hk] at h
      have hklt : k < toks.length := by
        have := consume_fst_le 9 [.docValue] toks 0
        rw [hcons] at this
        omega
      obtain ⟨tk, hget⟩ : ∃ tk, toks.get? k = some tk := by
        refine ⟨toks[k]'hklt, ?_⟩
        simpa [List.get?] using
          (List.getElem?_eq_some_getElem_iff (xs := toks) (i := k) hklt).mpr trivial
      simp only [hget] at h
      cases hstep : stepStkInf stk tk.kind with
      | none =>
          simp only [hstep] at h
          exact absurd h (by decide)
      | some stk2 =>
          obtain ⟨tk', hget', hnone⟩ := consume_stop_step_none 9 [.docValue] toks 0 (by
            rw [hcons]; simp only; omega)
          rw [hcons] at hget' hnone
          simp only [Nat.sub_zero] at hget'
          have htk : tk = tk' := by
            rw [hget] at hget'
            exact Option.some.inj hget'
          subst htk
          have hcons0 : consume 9 [.docValue] toks 0 = (0 + k, stk) := by
            rw [hcons]; simp
          have hprefix : consume 9 [.docValue] (toks.take k) 0 = (0 + k, stk) :=
            consume_prefix 9 [.docValue] toks 0 k stk hcons0 (by omega)
          have hdrive : drive 9 [.docValue] (tapeKinds (toks.take k)) = some stk :=
            drive_eq_of_consume 9 [.docValue] stk (toks.take k) 0 (by
              rw [hprefix]
              simp [tapeKinds, List.length_take]
              omega)
          exact ⟨k, stk, tk, hklt, hget, hdrive, hnone, by rw [hstep]; rfl⟩
  · rintro ⟨k, stk, tk, hk, hget, hdrive, hnone, hinf⟩
    exact machineStatus_depthExceeded_of_witness hk hget hdrive hnone hinf

/-- `consume` depends on the token kinds only. -/
theorem consume_eq_of_tapeKinds (cap : Nat) :
    ∀ (toks toks' : List Json.Token) (stk : List GState) (i : Nat),
      tapeKinds toks = tapeKinds toks' →
      consume cap stk toks i = consume cap stk toks' i := by
  intro toks
  induction toks with
  | nil =>
      intro toks' stk i hk
      cases toks' with
      | nil => rfl
      | cons tk' tks' =>
          have hnil : ([] : List Json.Kind) = tk'.kind :: tapeKinds tks' := hk
          exact absurd hnil (by simp)
  | cons tk tks ih =>
      intro toks' stk i hk
      cases toks' with
      | nil =>
          have hnil : tk.kind :: tapeKinds tks = ([] : List Json.Kind) := hk
          exact absurd hnil (by simp)
      | cons tk' tks' =>
          simp only [tapeKinds, List.map_cons, List.cons.injEq] at hk
          obtain ⟨hhd, htl⟩ := hk
          cases hs : stepStk cap stk tk.kind with
          | none =>
              have hs' : stepStk cap stk tk'.kind = none := by rw [← hhd]; exact hs
              simp [consume, hs, hs']
          | some stk1 =>
              have hs' : stepStk cap stk tk'.kind = some stk1 := by rw [← hhd]; exact hs
              simp only [consume, hs, hs']
              exact ih tks' stk1 (i + 1) htl

/-- The token-kind list's entry at an index is the token's kind there. -/
theorem tapeKinds_get? (toks : List Json.Token) (k : Nat) :
    (tapeKinds toks).get? k = (toks.get? k).map (fun tk => tk.kind) := by
  induction toks generalizing k with
  | nil => cases k <;> rfl
  | cons tk tks ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih k

/-- The machine status depends on the token kinds and the token count only. -/
theorem machineStatus_eq_of_tapeKinds {toks toks' : List Json.Token}
    (hk : tapeKinds toks = tapeKinds toks') (hlen : toks.length = toks'.length) :
    machineStatus toks = machineStatus toks' := by
  have hcons := consume_eq_of_tapeKinds 9 toks toks' [.docValue] 0 hk
  obtain ⟨k, stk, hc⟩ : ∃ k stk, consume 9 [.docValue] toks 0 = (k, stk) := ⟨_, _, rfl⟩
  have hc' : consume 9 [.docValue] toks' 0 = (k, stk) := by
    rw [← hcons]; exact hc
  rw [machineStatus_eq_of_consume toks k stk hc, machineStatus_eq_of_consume toks' k stk hc']
  unfold machineStatusStep
  by_cases hklen : k = toks.length
  · have hklen' : k = toks'.length := by omega
    rw [if_pos hklen, if_pos hklen']
  · have hklen' : ¬ k = toks'.length := by omega
    rw [if_neg hklen, if_neg hklen']
    have hlenlt : k < toks.length := by
      have := consume_fst_le 9 [.docValue] toks 0
      rw [hc] at this
      omega
    obtain ⟨tk, hget⟩ : ∃ tk, toks.get? k = some tk := by
      refine ⟨toks[k]'hlenlt, ?_⟩
      simpa [List.get?] using
        (List.getElem?_eq_some_getElem_iff (xs := toks) (i := k) hlenlt).mpr trivial
    have hopt : (tapeKinds toks).get? k = (tapeKinds toks').get? k :=
      congrArg (fun l => l.get? k) hk
    rw [tapeKinds_get?, tapeKinds_get?, hget] at hopt
    have hopt' : Option.map (fun tk => tk.kind) (toks'.get? k) = some tk.kind := hopt.symm
    obtain ⟨tk', hget', hkind⟩ := Option.map_eq_some_iff.mp hopt'
    simp [hget, hget', hkind]

/-- The reference status is `outOfCapacity` exactly on a token prefix over the
lexer's budget within the 30-bit representability bound. -/
theorem refStatus_outOfCapacity_iff (bs : Json.Bytes) (cap : Nat) :
    refStatus bs cap = .outOfCapacity ↔
      2 ^ 30 > bs.length ∧ fullRefMaxTokens cap < (refLex bs).length := by
  unfold refStatus
  constructor
  · intro h
    by_cases h30 : 2 ^ 30 ≤ bs.length
    · rw [if_pos h30] at h; exact absurd h (by decide)
    · rw [if_neg h30] at h
      refine ⟨by omega, ?_⟩
      by_cases hcap : fullRefMaxTokens cap < (refLex bs).length
      · exact hcap
      · rw [if_neg hcap] at h
        by_cases hlex : Walk.tokenize bs = none
        · rw [if_pos hlex] at h; exact absurd h (by decide)
        · rw [if_neg hlex] at h
          exact absurd h (machineStatus_ne_outOfCapacity (refLex bs))
  · rintro ⟨h30, hcap⟩
    rw [if_neg (by omega), if_pos hcap]

/-- Within the 30-bit bound and off the capacity and tokenizer refusals, the
reference status is the machine's. -/
theorem refStatus_eq_machineStatus {bs : Json.Bytes} {cap : Nat}
    (h30 : bs.length < 2 ^ 30)
    (hcap : ¬ fullRefMaxTokens cap < (refLex bs).length)
    (hlex : Walk.tokenize bs ≠ none) :
    refStatus bs cap = machineStatus (refLex bs) := by
  unfold refStatus
  rw [if_neg (by omega), if_neg hcap, if_neg hlex]

/-- The reference status is `depthExceeded` exactly on a token prefix within
the bound and budget whose machine status is a refused push. -/
theorem refStatus_depthExceeded_iff (bs : Json.Bytes) (cap : Nat) :
    refStatus bs cap = .depthExceeded ↔
      2 ^ 30 > bs.length ∧ ¬ fullRefMaxTokens cap < (refLex bs).length ∧
        Walk.tokenize bs ≠ none ∧ machineStatus (refLex bs) = .depthExceeded := by
  constructor
  · intro h
    unfold refStatus at h
    by_cases h30 : 2 ^ 30 ≤ bs.length
    · rw [if_pos h30] at h; exact absurd h (by decide)
    · rw [if_neg h30] at h
      by_cases hcap : fullRefMaxTokens cap < (refLex bs).length
      · rw [if_pos hcap] at h; exact absurd h (by decide)
      · rw [if_neg hcap] at h
        by_cases hlex : Walk.tokenize bs = none
        · rw [if_pos hlex] at h; exact absurd h (by decide)
        · rw [if_neg hlex] at h
          exact ⟨by omega, hcap, hlex, h⟩
  · rintro ⟨h30, hcap, hlex, hms⟩
    rw [refStatus_eq_machineStatus (by omega) hcap hlex]
    exact hms

/-- Eight input bytes cannot exceed the eight-frame stack, so the reference
never reports `depthExceeded`. -/
theorem refStatus_ne_depthExceeded_of_short (bs : Json.Bytes) (cap : Nat)
    (h8 : bs.length ≤ 8) :
    refStatus bs cap ≠ .depthExceeded := by
  intro h
  obtain ⟨h30, hcap, hlex, hms⟩ := (refStatus_depthExceeded_iff bs cap).1 h
  obtain ⟨k, stk, tk, hk, hget, hdrive, hnone, hinf⟩ :=
    (machineStatus_depthExceeded_iff (refLex bs)).1 hms
  have hcapLen : 9 ≤ stk.length := stepStk_none_inf_some_length hnone hinf
  have hbnd := drive_stack_bound 9 [.docValue] stk (tapeKinds ((refLex bs).take k)) hdrive
  have hlen : (tapeKinds ((refLex bs).take k)).length = ((refLex bs).take k).length := by
    simp [tapeKinds]
  have hdepth := depth_le_length (tapeKinds ((refLex bs).take k))
  have hklen : ((refLex bs).take k).length ≤ k := by
    rw [List.length_take]; omega
  have htoklen : (refLex bs).length ≤ bs.length := refLex_length_le bs
  simp only [List.length_cons, List.length_nil] at hbnd
  omega

/-- The reference status is the observation's status, and its tokens agree on
success, on every tokenized, structurally valid input shorter than the 30-bit
record bound.

The hypotheses are exactly where the two agree: `hlex` keeps the tokenizer's
refusal out of the comparison, and `hsp` keeps the machine's `depthExceeded`
(the first refused push) from being reported by `observe` (which requires a
whole-tape structural failure) as anything but its own limit. -/
theorem refStatus_refObservation_general (bs : Json.Bytes) (cap : Nat)
    (h30 : bs.length < 2 ^ 30) (hlex : Walk.tokenize bs ≠ none)
    (hsp : StructValid (tapeKinds (refLex bs))) :
    refStatus bs cap =
        (observe ⟨bs.length, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩).status ∧
      (refStatus bs cap = .ok →
        (observe ⟨bs.length, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩).tokens =
          refLex bs) := by
  have hinf : driveInf [.docValue] (tapeKinds (refLex bs)) = some [.docDone] :=
    (driveInf_accept_iff _).2 hsp
  have h1 : ¬ (⟨bs.length, 8, fullRefMaxTokens cap⟩ : Limits).maxInput <
      (⟨bs, refLex bs⟩ : Doc).bytes.length := Nat.lt_irrefl _
  by_cases hcap : fullRefMaxTokens cap < (refLex bs).length
  · have href : refStatus bs cap = .outOfCapacity := by
      unfold refStatus
      rw [if_neg (by omega), if_pos hcap]
    refine ⟨?_, ?_⟩
    · rw [href]
      rw [observe_eq_outOfCapacity (l := ⟨bs.length, 8, fullRefMaxTokens cap⟩)
        (d := ⟨bs, refLex bs⟩) h1 hcap]
    · intro h
      rw [href] at h
      exact absurd h (by decide)
  · have href : refStatus bs cap = machineStatus (refLex bs) :=
      refStatus_eq_machineStatus (by omega) hcap hlex
    cases hms : machineStatus (refLex bs) with
    | inputTooLong => exact absurd hms (machineStatus_ne_inputTooLong (refLex bs))
    | outOfCapacity => exact absurd hms (machineStatus_ne_outOfCapacity (refLex bs))
    | ok =>
        have hdrive := (machineStatus_ok_iff (refLex bs)).1 hms
        have hcons := consume_eq_of_drive 9 [.docValue] (refLex bs) 0 hdrive
        have h3 : (docRun ⟨bs.length, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩).1 =
            (⟨bs, refLex bs⟩ : Doc).toks.length := by
          simp only [docRun, Doc.toks]
          rw [hcons]
          simp
        have h4 : (docRun ⟨bs.length, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩).2 =
            [.docDone] := by
          simp only [docRun]
          rw [hcons]
        refine ⟨?_, ?_⟩
        · rw [href, hms]
          rw [observe_eq_ok (l := ⟨bs.length, 8, fullRefMaxTokens cap⟩)
            (d := ⟨bs, refLex bs⟩) h1 (by simpa using hcap) h3 h4]
        · intro _
          rw [observe_eq_ok (l := ⟨bs.length, 8, fullRefMaxTokens cap⟩)
            (d := ⟨bs, refLex bs⟩) h1 (by simpa using hcap) h3 h4]
    | invalid =>
        have hne := (machineStatus_invalid_iff (refLex bs)).1 hms
        obtain ⟨hdrive_ne, hnoWit⟩ := hne
        obtain ⟨k, stk, hcons⟩ : ∃ k stk, consume 9 [.docValue] (refLex bs) 0 = (k, stk) :=
          ⟨_, _, rfl⟩
        by_cases hk : k = (refLex bs).length
        · -- every token consumed, on a non-`docDone` stack
          have hc : consume 9 [.docValue] (refLex bs) 0 = (0 + (refLex bs).length, stk) := by
            rw [hcons, hk]
            simp
          have hdrive := drive_eq_of_consume 9 [.docValue] stk (refLex bs) 0 hc
          have hstk : ¬ stk = [.docDone] := by
            intro hs
            exact hdrive_ne (by rw [hdrive, hs])
          have h3 : (docRun ⟨bs.length, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩).1 =
              (⟨bs, refLex bs⟩ : Doc).toks.length := by
            simp only [docRun, Doc.toks]
            rw [hcons, hk]
          have h4 : ¬ (docRun ⟨bs.length, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩).2 =
              [.docDone] := by
            intro h
            simp only [docRun] at h
            rw [hcons] at h
            exact hstk h
          refine ⟨?_, ?_⟩
          · rw [href, hms]
            rw [observe_eq_invalid_done (l := ⟨bs.length, 8, fullRefMaxTokens cap⟩)
              (d := ⟨bs, refLex bs⟩) h1 (by simpa using hcap) h3 h4]
          · intro h
            rw [href, hms] at h
            exact absurd h (by decide)
        · -- the run stopped at a non-push failure
          have hklt : k < (refLex bs).length := by
            have := consume_fst_le 9 [.docValue] (refLex bs) 0
            rw [hcons] at this
            omega
          obtain ⟨tk, hget, hnone⟩ := consume_stop_step_none 9 [.docValue] (refLex bs) 0 (by
            rw [hcons]; simp only; omega)
          rw [hcons] at hget hnone
          simp only [Nat.sub_zero] at hget
          have hcons0 : consume 9 [.docValue] (refLex bs) 0 = (0 + k, stk) := by
            rw [hcons]; simp
          have hprefix : consume 9 [.docValue] ((refLex bs).take k) 0 = (0 + k, stk) :=
            consume_prefix 9 [.docValue] (refLex bs) 0 k stk hcons0 (by omega)
          have hdrive : drive 9 [.docValue] (tapeKinds ((refLex bs).take k)) = some stk :=
            drive_eq_of_consume 9 [.docValue] stk ((refLex bs).take k) 0 (by
              rw [hprefix]
              simp [tapeKinds, List.length_take]
              omega)
          have hinfSome : (stepStkInf stk tk.kind).isSome :=
            stepStkInf_some_of_driveInf (refLex bs) k stk tk hget hdrive hnone hinf
          exact absurd ⟨k, stk, tk, hklt, hget, hdrive, hnone, hinfSome⟩ hnoWit
    | depthExceeded =>
        have hwit := (machineStatus_depthExceeded_iff (refLex bs)).1 hms
        obtain ⟨k, stk, tk, hk, hget, hdrive, hnone, hinfSome⟩ := hwit
        have hcons := consume_eq_take_of_fail 9 [.docValue] (refLex bs) k stk tk hget hdrive hnone
        have h3 : ¬ (docRun ⟨bs.length, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩).1 =
            (⟨bs, refLex bs⟩ : Doc).toks.length := by
          intro h
          simp only [docRun, Doc.toks] at h
          rw [hcons] at h
          simp at h
          omega
        refine ⟨?_, ?_⟩
        · rw [href, hms]
          rw [observe_eq_depthExceeded (l := ⟨bs.length, 8, fullRefMaxTokens cap⟩)
            (d := ⟨bs, refLex bs⟩) h1 (by simpa using hcap) h3 hinf]
        · intro h
          rw [href, hms] at h
          exact absurd h (by decide)

/-- On inputs of at most eight bytes the historical agreement holds at the
pinned `⟨8, 8, cap - 2⟩` limits.

The hypothesis `hlex` is essential: `observe` is defined on a token prefix, so it
cannot see bytes the reference tokenizer refuses. On `[1]x` the prefix is the
three accepted tokens and `observe` reports `ok`, while the shipped lexer and
`refStatus` both refuse the unlexable trailing byte with `invalid`. Restricting
the claim to inputs the reference tokenizer observes keeps the two statuses in
agreement. -/
theorem refStatus_refObservation (bs : Json.Bytes) (cap : Nat)
    (h8 : bs.length ≤ 8) (hlex : Walk.tokenize bs ≠ none) :
    refStatus bs cap =
        (observe ⟨8, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩).status ∧
      (refStatus bs cap = .ok →
        (observe ⟨8, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩).tokens = refLex bs) := by
  have h30 : bs.length < 2 ^ 30 := by omega
  have hlt : ¬ 8 < bs.length := by omega
  have hobs : observe ⟨bs.length, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩ =
      observe ⟨8, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩ := by
    have hL : ¬ bs.length < bs.length := Nat.lt_irrefl _
    unfold observe docRun
    rw [if_neg hL, if_neg hlt]
  have h1 : ¬ (⟨8, 8, fullRefMaxTokens cap⟩ : Limits).maxInput <
      (⟨bs, refLex bs⟩ : Doc).bytes.length := by simpa using hlt
  by_cases hcap : fullRefMaxTokens cap < (refLex bs).length
  · have href : refStatus bs cap = .outOfCapacity := by
      unfold refStatus
      rw [if_neg (by omega), if_pos hcap]
    refine ⟨?_, ?_⟩
    · rw [href]
      rw [observe_eq_outOfCapacity (l := ⟨8, 8, fullRefMaxTokens cap⟩)
        (d := ⟨bs, refLex bs⟩) h1 hcap]
    · intro h
      rw [href] at h
      exact absurd h (by decide)
  · have href : refStatus bs cap = machineStatus (refLex bs) :=
      refStatus_eq_machineStatus (by omega) hcap hlex
    cases hms : machineStatus (refLex bs) with
    | inputTooLong => exact absurd hms (machineStatus_ne_inputTooLong (refLex bs))
    | outOfCapacity => exact absurd hms (machineStatus_ne_outOfCapacity (refLex bs))
    | ok =>
        have hdrive := (machineStatus_ok_iff (refLex bs)).1 hms
        have hcons := consume_eq_of_drive 9 [.docValue] (refLex bs) 0 hdrive
        have h3 : (docRun ⟨8, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩).1 =
            (⟨bs, refLex bs⟩ : Doc).toks.length := by
          simp only [docRun, Doc.toks]
          rw [hcons]
          simp
        have h4 : (docRun ⟨8, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩).2 = [.docDone] := by
          simp only [docRun]
          rw [hcons]
        refine ⟨?_, ?_⟩
        · rw [href, hms]
          rw [observe_eq_ok (l := ⟨8, 8, fullRefMaxTokens cap⟩)
            (d := ⟨bs, refLex bs⟩) h1 (by simpa using hcap) h3 h4]
        · intro _
          rw [observe_eq_ok (l := ⟨8, 8, fullRefMaxTokens cap⟩)
            (d := ⟨bs, refLex bs⟩) h1 (by simpa using hcap) h3 h4]
    | invalid =>
        have hne := (machineStatus_invalid_iff (refLex bs)).1 hms
        obtain ⟨hdrive_ne, hnoWit⟩ := hne
        obtain ⟨k, stk, hcons⟩ : ∃ k stk, consume 9 [.docValue] (refLex bs) 0 = (k, stk) :=
          ⟨_, _, rfl⟩
        by_cases hk : k = (refLex bs).length
        · have hc : consume 9 [.docValue] (refLex bs) 0 = (0 + (refLex bs).length, stk) := by
            rw [hcons, hk]
            simp
          have hdrive := drive_eq_of_consume 9 [.docValue] stk (refLex bs) 0 hc
          have hstk : ¬ stk = [.docDone] := by
            intro hs
            exact hdrive_ne (by rw [hdrive, hs])
          have h3 : (docRun ⟨8, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩).1 =
              (⟨bs, refLex bs⟩ : Doc).toks.length := by
            simp only [docRun, Doc.toks]
            rw [hcons, hk]
          have h4 : ¬ (docRun ⟨8, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩).2 = [.docDone] := by
            intro h
            simp only [docRun] at h
            rw [hcons] at h
            exact hstk h
          refine ⟨?_, ?_⟩
          · rw [href, hms]
            rw [observe_eq_invalid_done (l := ⟨8, 8, fullRefMaxTokens cap⟩)
              (d := ⟨bs, refLex bs⟩) h1 (by simpa using hcap) h3 h4]
          · intro h
            rw [href, hms] at h
            exact absurd h (by decide)
        · have hklt : k < (refLex bs).length := by
            have := consume_fst_le 9 [.docValue] (refLex bs) 0
            rw [hcons] at this
            omega
          obtain ⟨tk, hget, hnone⟩ := consume_stop_step_none 9 [.docValue] (refLex bs) 0 (by
            rw [hcons]; simp only; omega)
          rw [hcons] at hget hnone
          simp only [Nat.sub_zero] at hget
          have hcons0 : consume 9 [.docValue] (refLex bs) 0 = (0 + k, stk) := by
            rw [hcons]; simp
          have hprefix : consume 9 [.docValue] ((refLex bs).take k) 0 = (0 + k, stk) :=
            consume_prefix 9 [.docValue] (refLex bs) 0 k stk hcons0 (by omega)
          have hdrive : drive 9 [.docValue] (tapeKinds ((refLex bs).take k)) = some stk :=
            drive_eq_of_consume 9 [.docValue] stk ((refLex bs).take k) 0 (by
              rw [hprefix]
              simp [tapeKinds, List.length_take]
              omega)
          have h5 : ¬ driveInf [.docValue] (tapeKinds (refLex bs)) = some [.docDone] := by
            intro hinfAcc
            have hinfSome := stepStkInf_some_of_driveInf (refLex bs) k stk tk hget hdrive hnone
              hinfAcc
            exact hnoWit ⟨k, stk, tk, hklt, hget, hdrive, hnone, hinfSome⟩
          have h3 : ¬ (docRun ⟨8, 8, fullRefMaxTokens cap⟩ ⟨bs, refLex bs⟩).1 =
              (⟨bs, refLex bs⟩ : Doc).toks.length := by
            intro h
            simp only [docRun, Doc.toks] at h
            rw [hcons] at h
            simp at h
            omega
          refine ⟨?_, ?_⟩
          · rw [href, hms]
            rw [observe_eq_invalid_short (l := ⟨8, 8, fullRefMaxTokens cap⟩)
              (d := ⟨bs, refLex bs⟩) h1 (by simpa using hcap) h3 h5]
          · intro h
            rw [href, hms] at h
            exact absurd h (by decide)
    | depthExceeded =>
        have hdepth : refStatus bs cap = .depthExceeded := by rw [href, hms]
        exact absurd hdepth (refStatus_ne_depthExceeded_of_short bs cap h8)
/-! ## Tape records and the record-word range -/

/-- The record words of a token list, at `base + 8 * k` in block `tb`. -/
def tapeRecords (m : Mem) (tb : Block) (base : Offset) (toks : List Json.Token) : Prop :=
  ∀ (k : Nat) (tk : Json.Token), toks.get? k = some tk →
    m.load .u64 tb (base + 8 * k) = .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int))

/-- Every tape word below the capacity is in bounds and writable. -/
def jsonTapeRecordsPre (m : Mem) (tb : Block) (to' : Offset) (cap : Nat) : Prop :=
  ∀ w, 2 ≤ w → w < cap →
    m.inBounds tb (to' + 8 * w) 8 = true ∧ m.writable tb (to' + 8 * w) 8 = true

/-- `arr[idx]` read as an unsigned byte. -/
def u8AtIndex (arr idx : Expr) : Expr :=
  .deref (.addrOf (.index arr idx .u8)) .u8

/-- `arr[idx]` read as an unsigned 64-bit word. -/
def u64AtIndex (arr idx : Expr) : Expr :=
  .deref (.addrOf (.index arr idx .u64)) .u64

/-! ## `scan_token` -/

/-- The recogniser's precondition: a live `n`-byte buffer with the cursor at or
before `n`. -/
def scanTokenPre (args : List Val) (m : Mem) : Prop :=
  ∃ (b : Block) (o : Offset) (i n : Nat) (bs : Json.Bytes),
    args = [.ptr b o, .int (i : Int), .int (n : Int)] ∧
      i ≤ n ∧ n = bs.length ∧ n < 2 ^ 30 ∧
      (Assertion.bytes b o bs).holds m

/-- The packed recogniser word: `stop * 16 + kindTag`, or `0` at no token. -/
def scanTokenWord (bs : Json.Bytes) (i : Nat) : Nat :=
  match tokenAt bs i with
  | some tk => tk.stop * 16 + kindTag tk.kind
  | none => 0

/-- The recogniser's postcondition: the packed word, heap unchanged. -/
def scanTokenPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (b : Block) (o : Offset) (i n : Nat) (bs : Json.Bytes),
    args = [.ptr b o, .int (i : Int), .int (n : Int)] ∧
      n = bs.length ∧ (Assertion.bytes b o bs).holds m ∧
      m' = m ∧ v = .int (scanTokenWord bs i : Int)

def scanTokenContract : Contract where
  pre := scanTokenPre
  post := scanTokenPost

/-- `uint64_t scan_token(const uint8_t *p, uint64_t i, uint64_t n)`: one token
at the cursor, packed as `end * 16 + tag`, or `0` when none starts there. -/
noncomputable def scanTokenFunc : Func where
  name := "scan_token"
  params := [{ name := "p", ty := .ptr .u8 }, { name := "i", ty := .u64 },
    { name := "n", ty := .u64 }]
  ret := .u64
  body :=
    let i : Expr := .var "i" .u64
    let n : Expr := .var "n" .u64
    let byte : Expr := u8AtIndex (.var "p" (.ptr .u8)) i
    let inB : Expr := .cmp .lt i n
    let one : Expr := .const (.int 1) .u64
    let zero : Expr := .const (.int 0) .u64
    let sixteen : Expr := .const (.int 16) .u64
    let isByte (b : Nat) : Expr := .cmp .eq byte (.const (.int (b : Int)) .u8)
    let bracket : Expr := .arith .mul (.arith .add i one .u64) sixteen .u64
    let bracketTag (b extra : Nat) : Expr :=
      .arith .add (.arith .mul (.arith .add i one .u64) sixteen .u64)
        (.const (.int (extra : Int)) .u64) .u64
    let r : Expr := .var "r" .u64
    let scaled (extra : Nat) : Expr :=
      .arith .add (.arith .mul r sixteen .u64) (.const (.int (extra : Int)) .u64) .u64
    let boundary : Expr :=
      .orElse (.cmp .eq r n)
        (([34, 44, 58, 91, 93, 123, 125, 32, 9, 10, 13] : List Int).foldr
          (fun c acc => .orElse
            (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) r) (.const (.int c) .u8)) acc)
          (.const (.int 0) .bool))
    List.foldr Stmt.seq (.ret (some r))
      [ .assign (.local "r") zero,
        List.foldr (fun (cb : Expr × Stmt) acc => .ite cb.1 cb.2 acc) .skip
          [ (.andThen inB (isByte 91), .assign (.local "r") bracket),
            (.andThen inB (isByte 93), .assign (.local "r") (bracketTag 93 1)),
            (.andThen inB (isByte 123), .assign (.local "r") (bracketTag 123 2)),
            (.andThen inB (isByte 125), .assign (.local "r") (bracketTag 125 3)),
            (.andThen inB (isByte 44), .assign (.local "r") (bracketTag 44 4)),
            (.andThen inB (isByte 58), .assign (.local "r") (bracketTag 58 5)),
            (.andThen inB (isByte 34),
              .seq (.extern stringKernel
                  [.var "p" (.ptr .u8), i, n] (some "r"))
                (.ite (.cmp .ne r zero) (.assign (.local "r") (scaled 10)) .skip)),
            (.andThen inB
                (.orElse (.orElse (isByte 110) (isByte 116)) (isByte 102)),
              .seq (.extern literalKernel
                  [.var "p" (.ptr .u8), i, n] (some "r"))
                (.ite (.andThen (.cmp .ne r zero) boundary)
                  (.assign (.local "r") (.arith .add (scaled 6)
                    (.arith .mul
                      (.cmp .ne byte (.const (.int 110) .u8))
                      (.arith .add one (isByte 102) .u64) .u64) .u64))
                  (.assign (.local "r") zero))),
            (.andThen inB
                (.orElse (isByte 45)
                  (.andThen (.cmp .le (.const (.int 48) .u8) byte)
                    (.cmp .le byte (.const (.int 57) .u8)))),
              .seq (.extern rfcNumberKernel
                  [.var "p" (.ptr .u8), i, n] (some "r"))
                (.ite (.cmp .ne r zero) (.assign (.local "r") (scaled 9)) .skip)) ] ]
/-! ## `scan_token`: proof helpers -/

/-- The locals of a `scan_token` call. -/
def scanTokenAux_env (b : Block) (o : Offset) (i n : Nat) : Env :=
  fun x => if x = "p" then some (.ptr b o)
    else if x = "i" then some (.int (i : Int))
    else if x = "n" then some (.int (n : Int)) else none

theorem scanTokenAux_env_upd_p (b o i n j : Nat) :
    (scanTokenAux_env b o i n).update "r" (.int (j : Int)) "p" = some (.ptr b o) := by
  simp [Env.update, scanTokenAux_env]

theorem scanTokenAux_env_upd_i (b o i n j : Nat) :
    (scanTokenAux_env b o i n).update "r" (.int (j : Int)) "i" = some (.int (i : Int)) := by
  simp [Env.update, scanTokenAux_env]

theorem scanTokenAux_env_upd_n (b o i n j : Nat) :
    (scanTokenAux_env b o i n).update "r" (.int (j : Int)) "n" = some (.int (n : Int)) := by
  simp [Env.update, scanTokenAux_env]

theorem scanTokenAux_env_upd_r (b o i n j : Nat) :
    (scanTokenAux_env b o i n).update "r" (.int (j : Int)) "r" = some (.int (j : Int)) := by
  simp [Env.update]

theorem scanTokenAux_env_upd_upd_r (b o i n j : Nat) (v : Val) :
    ((scanTokenAux_env b o i n).update "r" v).update "r" (.int (j : Int)) =
      (scanTokenAux_env b o i n).update "r" (.int (j : Int)) := by
  funext x
  by_cases hx : x = "r" <;> simp [Env.update, hx]

theorem scanTokenAux_env_upd_zero_p (b o i n : Nat) :
    (scanTokenAux_env b o i n).update "r" (.int 0) "p" = some (.ptr b o) := by
  simp [Env.update, scanTokenAux_env]

theorem scanTokenAux_env_upd_zero_i (b o i n : Nat) :
    (scanTokenAux_env b o i n).update "r" (.int 0) "i" = some (.int (i : Int)) := by
  simp [Env.update, scanTokenAux_env]

theorem scanTokenAux_env_upd_zero_n (b o i n : Nat) :
    (scanTokenAux_env b o i n).update "r" (.int 0) "n" = some (.int (n : Int)) := by
  simp [Env.update, scanTokenAux_env]

theorem scanTokenAux_bindArgs (b o i n : Nat) :
    bindArgs scanTokenFunc.params [.ptr b o, .int (i : Int), .int (n : Int)] =
      scanTokenAux_env b o i n := by
  funext x
  by_cases h1 : x = "p" <;> by_cases h2 : x = "i" <;> by_cases h3 : x = "n" <;>
    simp [bindArgs, scanTokenFunc, scanTokenAux_env, h1, h2, h3]

/-- The body, split into the initial store, the recogniser chain, and the
return. -/
noncomputable def scanTokenAux_body : Stmt := scanTokenFunc.body
noncomputable def scanTokenAux_head : Stmt :=
  match scanTokenAux_body with | .seq a _ => a | _ => .skip
noncomputable def scanTokenAux_rest : Stmt :=
  match scanTokenAux_body with | .seq _ b => b | _ => .skip
noncomputable def scanTokenAux_ites : Stmt :=
  match scanTokenAux_rest with | .seq a _ => a | _ => .skip
noncomputable def scanTokenAux_retStmt : Stmt :=
  match scanTokenAux_rest with | .seq _ b => b | _ => .skip
noncomputable def scanTokenAux_cnd : Stmt → Expr
  | .ite c _ _ => c
  | _ => .const (.int 0) .bool
noncomputable def scanTokenAux_els : Stmt → Stmt
  | .ite _ _ e => e
  | _ => .skip
noncomputable def scanTokenAux_i1 : Stmt := scanTokenAux_els scanTokenAux_ites
noncomputable def scanTokenAux_i2 : Stmt := scanTokenAux_els scanTokenAux_i1
noncomputable def scanTokenAux_i3 : Stmt := scanTokenAux_els scanTokenAux_i2
noncomputable def scanTokenAux_i4 : Stmt := scanTokenAux_els scanTokenAux_i3
noncomputable def scanTokenAux_i5 : Stmt := scanTokenAux_els scanTokenAux_i4
noncomputable def scanTokenAux_i6 : Stmt := scanTokenAux_els scanTokenAux_i5
noncomputable def scanTokenAux_i7 : Stmt := scanTokenAux_els scanTokenAux_i6
noncomputable def scanTokenAux_i8 : Stmt := scanTokenAux_els scanTokenAux_i7
noncomputable def scanTokenAux_i9 : Stmt := scanTokenAux_els scanTokenAux_i8

theorem scanTokenAux_body_eq : scanTokenAux_body = .seq scanTokenAux_head scanTokenAux_rest := rfl

theorem scanTokenAux_head_eq : scanTokenAux_head = .assign (.local "r") (.const (.int 0) .u64) := rfl

theorem scanTokenAux_rest_eq : scanTokenAux_rest = .seq scanTokenAux_ites scanTokenAux_retStmt := rfl

theorem scanTokenAux_retStmt_eq : scanTokenAux_retStmt = .ret (some (.var "r" .u64)) := rfl

theorem scanTokenAux_i9_eq : scanTokenAux_i9 = .skip := rfl

/-- The call's head assignment and the step into the recogniser chain. -/
theorem scanTokenAux_entry (b o i n : Nat) (m : Mem) :
    Steps ⟨scanTokenAux_env b o i n, m, scanTokenAux_body, .stop⟩
      ⟨(scanTokenAux_env b o i n).update "r" (.int 0), m, scanTokenAux_rest, .stop⟩ := by
  have h1 : Step ⟨scanTokenAux_env b o i n, m, scanTokenAux_body, .stop⟩
      (.step ⟨scanTokenAux_env b o i n, m, scanTokenAux_head, .seq scanTokenAux_rest .stop⟩) := by
    rw [scanTokenAux_body_eq]
    exact Step.seq
  have h2 : Step ⟨scanTokenAux_env b o i n, m, scanTokenAux_head, .seq scanTokenAux_rest .stop⟩
      (.step ⟨(scanTokenAux_env b o i n).update "r" (.int 0), m, scanTokenAux_rest, .stop⟩) := by
    rw [scanTokenAux_head_eq]
    exact Step.assignLocal (by simp [evalExpr])
      (Resume.seq ((scanTokenAux_env b o i n).update "r" (.int 0)) m scanTokenAux_rest .stop)
  exact Steps.step h1 (Steps.step h2 (Steps.refl _))

theorem scanTokenAux_steps_entry (b o i n : Nat) (m : Mem) :
    Steps (initState scanTokenFunc [.ptr b o, .int (i : Int), .int (n : Int)] m)
      ⟨(scanTokenAux_env b o i n).update "r" (.int 0), m, scanTokenAux_ites,
        .seq scanTokenAux_retStmt .stop⟩ := by
  have he : initState scanTokenFunc [.ptr b o, .int (i : Int), .int (n : Int)] m =
      ⟨scanTokenAux_env b o i n, m, scanTokenAux_body, .stop⟩ := by
    simp [initState, scanTokenAux_bindArgs, scanTokenAux_body]
  rw [he]
  refine Steps_trans (scanTokenAux_entry b o i n m) ?_
  have h3 : Step ⟨(scanTokenAux_env b o i n).update "r" (.int 0), m, scanTokenAux_rest, .stop⟩
      (.step ⟨(scanTokenAux_env b o i n).update "r" (.int 0), m, scanTokenAux_ites,
        .seq scanTokenAux_retStmt .stop⟩) := by
    rw [scanTokenAux_rest_eq]
    exact Step.seq
  exact Steps.step h3 (Steps.refl _)

theorem scanTokenAux_step_i0 (env : Env) (m : Mem) (k : Cont)
    (h : evalCond env m (scanTokenAux_cnd scanTokenAux_ites) = .ok false) :
    Step ⟨env, m, scanTokenAux_ites, k⟩ (.step ⟨env, m, scanTokenAux_i1, k⟩) := Step.iteFalse h

theorem scanTokenAux_step_i1 (env : Env) (m : Mem) (k : Cont)
    (h : evalCond env m (scanTokenAux_cnd scanTokenAux_i1) = .ok false) :
    Step ⟨env, m, scanTokenAux_i1, k⟩ (.step ⟨env, m, scanTokenAux_i2, k⟩) := Step.iteFalse h

theorem scanTokenAux_step_i2 (env : Env) (m : Mem) (k : Cont)
    (h : evalCond env m (scanTokenAux_cnd scanTokenAux_i2) = .ok false) :
    Step ⟨env, m, scanTokenAux_i2, k⟩ (.step ⟨env, m, scanTokenAux_i3, k⟩) := Step.iteFalse h

theorem scanTokenAux_step_i3 (env : Env) (m : Mem) (k : Cont)
    (h : evalCond env m (scanTokenAux_cnd scanTokenAux_i3) = .ok false) :
    Step ⟨env, m, scanTokenAux_i3, k⟩ (.step ⟨env, m, scanTokenAux_i4, k⟩) := Step.iteFalse h

theorem scanTokenAux_step_i4 (env : Env) (m : Mem) (k : Cont)
    (h : evalCond env m (scanTokenAux_cnd scanTokenAux_i4) = .ok false) :
    Step ⟨env, m, scanTokenAux_i4, k⟩ (.step ⟨env, m, scanTokenAux_i5, k⟩) := Step.iteFalse h

theorem scanTokenAux_step_i5 (env : Env) (m : Mem) (k : Cont)
    (h : evalCond env m (scanTokenAux_cnd scanTokenAux_i5) = .ok false) :
    Step ⟨env, m, scanTokenAux_i5, k⟩ (.step ⟨env, m, scanTokenAux_i6, k⟩) := Step.iteFalse h

theorem scanTokenAux_step_i6 (env : Env) (m : Mem) (k : Cont)
    (h : evalCond env m (scanTokenAux_cnd scanTokenAux_i6) = .ok false) :
    Step ⟨env, m, scanTokenAux_i6, k⟩ (.step ⟨env, m, scanTokenAux_i7, k⟩) := Step.iteFalse h

theorem scanTokenAux_step_i7 (env : Env) (m : Mem) (k : Cont)
    (h : evalCond env m (scanTokenAux_cnd scanTokenAux_i7) = .ok false) :
    Step ⟨env, m, scanTokenAux_i7, k⟩ (.step ⟨env, m, scanTokenAux_i8, k⟩) := Step.iteFalse h

theorem scanTokenAux_step_i8 (env : Env) (m : Mem) (k : Cont)
    (h : evalCond env m (scanTokenAux_cnd scanTokenAux_i8) = .ok false) :
    Step ⟨env, m, scanTokenAux_i8, k⟩ (.step ⟨env, m, scanTokenAux_i9, k⟩) := Step.iteFalse h

theorem scanTokenAux_skip1 (env : Env) (m : Mem) (k : Cont)
    (h0 : evalCond env m (scanTokenAux_cnd scanTokenAux_ites) = .ok false) :
    Steps ⟨env, m, scanTokenAux_ites, k⟩ ⟨env, m, scanTokenAux_i1, k⟩ :=
  Steps.step (scanTokenAux_step_i0 env m k h0) (Steps.refl _)

theorem scanTokenAux_skip2 (env : Env) (m : Mem) (k : Cont)
    (h0 : evalCond env m (scanTokenAux_cnd scanTokenAux_ites) = .ok false)
    (h1 : evalCond env m (scanTokenAux_cnd scanTokenAux_i1) = .ok false) :
    Steps ⟨env, m, scanTokenAux_ites, k⟩ ⟨env, m, scanTokenAux_i2, k⟩ :=
  Steps_trans (scanTokenAux_skip1 env m k h0) (Steps.step (scanTokenAux_step_i1 env m k h1) (Steps.refl _))

theorem scanTokenAux_skip3 (env : Env) (m : Mem) (k : Cont)
    (h0 : evalCond env m (scanTokenAux_cnd scanTokenAux_ites) = .ok false)
    (h1 : evalCond env m (scanTokenAux_cnd scanTokenAux_i1) = .ok false)
    (h2 : evalCond env m (scanTokenAux_cnd scanTokenAux_i2) = .ok false) :
    Steps ⟨env, m, scanTokenAux_ites, k⟩ ⟨env, m, scanTokenAux_i3, k⟩ :=
  Steps_trans (scanTokenAux_skip2 env m k h0 h1) (Steps.step (scanTokenAux_step_i2 env m k h2) (Steps.refl _))

theorem scanTokenAux_skip4 (env : Env) (m : Mem) (k : Cont)
    (h0 : evalCond env m (scanTokenAux_cnd scanTokenAux_ites) = .ok false)
    (h1 : evalCond env m (scanTokenAux_cnd scanTokenAux_i1) = .ok false)
    (h2 : evalCond env m (scanTokenAux_cnd scanTokenAux_i2) = .ok false)
    (h3 : evalCond env m (scanTokenAux_cnd scanTokenAux_i3) = .ok false) :
    Steps ⟨env, m, scanTokenAux_ites, k⟩ ⟨env, m, scanTokenAux_i4, k⟩ :=
  Steps_trans (scanTokenAux_skip3 env m k h0 h1 h2)
    (Steps.step (scanTokenAux_step_i3 env m k h3) (Steps.refl _))

theorem scanTokenAux_skip5 (env : Env) (m : Mem) (k : Cont)
    (h0 : evalCond env m (scanTokenAux_cnd scanTokenAux_ites) = .ok false)
    (h1 : evalCond env m (scanTokenAux_cnd scanTokenAux_i1) = .ok false)
    (h2 : evalCond env m (scanTokenAux_cnd scanTokenAux_i2) = .ok false)
    (h3 : evalCond env m (scanTokenAux_cnd scanTokenAux_i3) = .ok false)
    (h4 : evalCond env m (scanTokenAux_cnd scanTokenAux_i4) = .ok false) :
    Steps ⟨env, m, scanTokenAux_ites, k⟩ ⟨env, m, scanTokenAux_i5, k⟩ :=
  Steps_trans (scanTokenAux_skip4 env m k h0 h1 h2 h3)
    (Steps.step (scanTokenAux_step_i4 env m k h4) (Steps.refl _))

theorem scanTokenAux_skip6 (env : Env) (m : Mem) (k : Cont)
    (h0 : evalCond env m (scanTokenAux_cnd scanTokenAux_ites) = .ok false)
    (h1 : evalCond env m (scanTokenAux_cnd scanTokenAux_i1) = .ok false)
    (h2 : evalCond env m (scanTokenAux_cnd scanTokenAux_i2) = .ok false)
    (h3 : evalCond env m (scanTokenAux_cnd scanTokenAux_i3) = .ok false)
    (h4 : evalCond env m (scanTokenAux_cnd scanTokenAux_i4) = .ok false)
    (h5 : evalCond env m (scanTokenAux_cnd scanTokenAux_i5) = .ok false) :
    Steps ⟨env, m, scanTokenAux_ites, k⟩ ⟨env, m, scanTokenAux_i6, k⟩ :=
  Steps_trans (scanTokenAux_skip5 env m k h0 h1 h2 h3 h4)
    (Steps.step (scanTokenAux_step_i5 env m k h5) (Steps.refl _))

theorem scanTokenAux_skip7 (env : Env) (m : Mem) (k : Cont)
    (h0 : evalCond env m (scanTokenAux_cnd scanTokenAux_ites) = .ok false)
    (h1 : evalCond env m (scanTokenAux_cnd scanTokenAux_i1) = .ok false)
    (h2 : evalCond env m (scanTokenAux_cnd scanTokenAux_i2) = .ok false)
    (h3 : evalCond env m (scanTokenAux_cnd scanTokenAux_i3) = .ok false)
    (h4 : evalCond env m (scanTokenAux_cnd scanTokenAux_i4) = .ok false)
    (h5 : evalCond env m (scanTokenAux_cnd scanTokenAux_i5) = .ok false)
    (h6 : evalCond env m (scanTokenAux_cnd scanTokenAux_i6) = .ok false) :
    Steps ⟨env, m, scanTokenAux_ites, k⟩ ⟨env, m, scanTokenAux_i7, k⟩ :=
  Steps_trans (scanTokenAux_skip6 env m k h0 h1 h2 h3 h4 h5)
    (Steps.step (scanTokenAux_step_i6 env m k h6) (Steps.refl _))

theorem scanTokenAux_skip8 (env : Env) (m : Mem) (k : Cont)
    (h0 : evalCond env m (scanTokenAux_cnd scanTokenAux_ites) = .ok false)
    (h1 : evalCond env m (scanTokenAux_cnd scanTokenAux_i1) = .ok false)
    (h2 : evalCond env m (scanTokenAux_cnd scanTokenAux_i2) = .ok false)
    (h3 : evalCond env m (scanTokenAux_cnd scanTokenAux_i3) = .ok false)
    (h4 : evalCond env m (scanTokenAux_cnd scanTokenAux_i4) = .ok false)
    (h5 : evalCond env m (scanTokenAux_cnd scanTokenAux_i5) = .ok false)
    (h6 : evalCond env m (scanTokenAux_cnd scanTokenAux_i6) = .ok false)
    (h7 : evalCond env m (scanTokenAux_cnd scanTokenAux_i7) = .ok false) :
    Steps ⟨env, m, scanTokenAux_ites, k⟩ ⟨env, m, scanTokenAux_i8, k⟩ :=
  Steps_trans (scanTokenAux_skip7 env m k h0 h1 h2 h3 h4 h5 h6)
    (Steps.step (scanTokenAux_step_i7 env m k h7) (Steps.refl _))

theorem scanTokenAux_skip9 (env : Env) (m : Mem) (k : Cont)
    (h0 : evalCond env m (scanTokenAux_cnd scanTokenAux_ites) = .ok false)
    (h1 : evalCond env m (scanTokenAux_cnd scanTokenAux_i1) = .ok false)
    (h2 : evalCond env m (scanTokenAux_cnd scanTokenAux_i2) = .ok false)
    (h3 : evalCond env m (scanTokenAux_cnd scanTokenAux_i3) = .ok false)
    (h4 : evalCond env m (scanTokenAux_cnd scanTokenAux_i4) = .ok false)
    (h5 : evalCond env m (scanTokenAux_cnd scanTokenAux_i5) = .ok false)
    (h6 : evalCond env m (scanTokenAux_cnd scanTokenAux_i6) = .ok false)
    (h7 : evalCond env m (scanTokenAux_cnd scanTokenAux_i7) = .ok false)
    (h8 : evalCond env m (scanTokenAux_cnd scanTokenAux_i8) = .ok false) :
    Steps ⟨env, m, scanTokenAux_ites, k⟩ ⟨env, m, scanTokenAux_i9, k⟩ :=
  Steps_trans (scanTokenAux_skip8 env m k h0 h1 h2 h3 h4 h5 h6 h7)
    (Steps.step (scanTokenAux_step_i8 env m k h8) (Steps.refl _))

theorem scanTokenAux_ret_halts (env : Env) (m : Mem) (w : Int)
    (h : env "r" = some (.int w)) :
    HaltsTo ⟨env, m, scanTokenAux_retStmt, .stop⟩ (.ret (.int w) m) := by
  apply HaltsTo.ret
  rw [scanTokenAux_retStmt_eq]
  exact Step.retSomeResume (by simp [evalExpr, h]) (ResumeRet.stop env m (.int w))

theorem scanTokenAux_skip_halts (env : Env) (m : Mem) (w : Int)
    (h : env "r" = some (.int w)) :
    HaltsTo ⟨env, m, .skip, .seq scanTokenAux_retStmt .stop⟩ (.ret (.int w) m) := by
  have hstep : Step ⟨env, m, .skip, .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨env, m, scanTokenAux_retStmt, .stop⟩) :=
    Step.skip (Resume.seq env m scanTokenAux_retStmt .stop)
  exact HaltsTo.step hstep (scanTokenAux_ret_halts env m w h)

theorem scanTokenAux_assign_halts (env : Env) (m : Mem) (e : Expr) (w : Int)
    (h : evalExpr env m e = .ok (.int w)) :
    HaltsTo ⟨env, m, .assign (.local "r") e, .seq scanTokenAux_retStmt .stop⟩
      (.ret (.int w) m) := by
  have hstep : Step ⟨env, m, .assign (.local "r") e, .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨env.update "r" (.int w), m, scanTokenAux_retStmt, .stop⟩) :=
    Step.assignLocal h (Resume.seq (env.update "r" (.int w)) m scanTokenAux_retStmt .stop)
  exact HaltsTo.step hstep
    (scanTokenAux_ret_halts (env.update "r" (.int w)) m w (by simp [Env.update]))

theorem scanTokenAux_assign_zero_halts (env : Env) (m : Mem) :
    HaltsTo ⟨env, m, .assign (.local "r") (.const (.int 0) .u64),
      .seq scanTokenAux_retStmt .stop⟩ (.ret (.int 0) m) :=
  scanTokenAux_assign_halts env m _ 0 (by simp [evalExpr])

/-! ### Expression evaluation -/

theorem scanTokenAux_eval_var {env : Env} {m : Mem} {x : VarName} {t : Ty} {v : Val}
    (h : env x = some v) : evalExpr env m (.var x t) = .ok v := by
  simp [evalExpr, h]

theorem scanTokenAux_val_add_nat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hs : a + b < 2 ^ 64) :
    Val.arith .u64 .add (.int (a : Int)) (.int (b : Int)) = .ok (.int ((a + b : Nat) : Int)) := by
  have ha64 : (a : Int) < 18446744073709551616 := Int.ofNat_lt.mpr ha
  have hb64 : (b : Int) < 18446744073709551616 := Int.ofNat_lt.mpr hb
  have hs64 : ((a + b : Nat) : Int) < 18446744073709551616 := Int.ofNat_lt.mpr hs
  have hra : (a : Int) % 18446744073709551616 = (a : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg a) ha64
  have hrb : (b : Int) % 18446744073709551616 = (b : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg b) hb64
  have hrs : ((a + b : Nat) : Int) % 18446744073709551616 = ((a + b : Nat) : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hs64
  have hcast : (a : Int) + (b : Int) = ((a + b : Nat) : Int) :=
    (Int.natCast_add a b).symm
  simp only [Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth, Ty.interpret, Val.normalize,
    Bool.false_eq_true, if_false]
  rw [show (2 : Int) ^ 64 = 18446744073709551616 by decide]
  rw [hra, hrb, hcast, hrs]

theorem scanTokenAux_val_mul_nat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hs : a * b < 2 ^ 64) :
    Val.arith .u64 .mul (.int (a : Int)) (.int (b : Int)) = .ok (.int ((a * b : Nat) : Int)) := by
  have ha64 : (a : Int) < 18446744073709551616 := Int.ofNat_lt.mpr ha
  have hb64 : (b : Int) < 18446744073709551616 := Int.ofNat_lt.mpr hb
  have hs64 : ((a * b : Nat) : Int) < 18446744073709551616 := Int.ofNat_lt.mpr hs
  have hra : (a : Int) % 18446744073709551616 = (a : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg a) ha64
  have hrb : (b : Int) % 18446744073709551616 = (b : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg b) hb64
  have hrs : ((a * b : Nat) : Int) % 18446744073709551616 = ((a * b : Nat) : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hs64
  have hcast : (a : Int) * (b : Int) = ((a * b : Nat) : Int) :=
    (Int.natCast_mul a b).symm
  simp only [Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth, Ty.interpret, Val.normalize,
    Bool.false_eq_true, if_false]
  rw [show (2 : Int) ^ 64 = 18446744073709551616 by decide]
  rw [hra, hrb, hcast, hrs]

theorem scanTokenAux_eval_add_u64 {env : Env} {m : Mem} {a b : Expr} {wa wb w : Int}
    (ha : evalExpr env m a = .ok (.int wa))
    (hb : evalExpr env m b = .ok (.int wb))
    (h : Val.arith .u64 .add (.int wa) (.int wb) = .ok (.int w)) :
    evalExpr env m (.arith .add a b .u64) = .ok (.int w) := by
  rw [show evalExpr env m (.arith .add a b .u64) = (match evalExpr env m a with
      | .error f => .error f
      | .ok va => match evalExpr env m b with
        | .error f => .error f
        | .ok vb => Val.arith .u64 .add va vb) from rfl]
  rw [ha, hb]
  exact h

theorem scanTokenAux_eval_mul_u64 {env : Env} {m : Mem} {a b : Expr} {wa wb w : Int}
    (ha : evalExpr env m a = .ok (.int wa))
    (hb : evalExpr env m b = .ok (.int wb))
    (h : Val.arith .u64 .mul (.int wa) (.int wb) = .ok (.int w)) :
    evalExpr env m (.arith .mul a b .u64) = .ok (.int w) := by
  rw [show evalExpr env m (.arith .mul a b .u64) = (match evalExpr env m a with
      | .error f => .error f
      | .ok va => match evalExpr env m b with
        | .error f => .error f
        | .ok vb => Val.arith .u64 .mul va vb) from rfl]
  rw [ha, hb]
  exact h

theorem scanTokenAux_eval_eq_byte {env : Env} {m : Mem} {e : Expr} {c : UInt8} {k : Nat}
    (he : evalExpr env m e = .ok (.int (c.toNat : Int))) :
    evalExpr env m (.cmp .eq e (.const (.int (k : Int)) .u8)) =
      .ok (.int (if c.toNat = k then 1 else 0)) := by
  rw [show evalExpr env m (.cmp .eq e (.const (.int (k : Int)) .u8)) =
      (match evalExpr env m e with
        | .error f => .error f
        | .ok va => match evalExpr env m (.const (.int (k : Int)) .u8) with
          | .error f => .error f
          | .ok vb => Val.compare e.ty .eq va vb) from rfl]
  rw [he]
  simp only [evalExpr, Val.compare]
  by_cases hk : c.toNat = k
  · have hk' : ((c.toNat : Int) = (k : Int)) := Int.ofNat_inj.mpr hk
    simp [hk, hk']
  · have hk' : ¬ ((c.toNat : Int) = (k : Int)) := fun h => hk (Int.ofNat_inj.mp h)
    simp [hk, hk']

theorem scanTokenAux_eval_ne_byte {env : Env} {m : Mem} {e : Expr} {c : UInt8} {k : Nat}
    (he : evalExpr env m e = .ok (.int (c.toNat : Int))) :
    evalExpr env m (.cmp .ne e (.const (.int (k : Int)) .u8)) =
      .ok (.int (if c.toNat = k then 0 else 1)) := by
  rw [show evalExpr env m (.cmp .ne e (.const (.int (k : Int)) .u8)) =
      (match evalExpr env m e with
        | .error f => .error f
        | .ok va => match evalExpr env m (.const (.int (k : Int)) .u8) with
          | .error f => .error f
          | .ok vb => Val.compare e.ty .ne va vb) from rfl]
  rw [he]
  simp only [evalExpr, Val.compare]
  by_cases hk : c.toNat = k
  · have hk' : ((c.toNat : Int) = (k : Int)) := Int.ofNat_inj.mpr hk
    simp [hk, hk']
  · have hk' : ¬ ((c.toNat : Int) = (k : Int)) := fun h => hk (Int.ofNat_inj.mp h)
    simp [hk, hk']

theorem scanTokenAux_eval_ne_u64 {env : Env} {m : Mem} {j : Nat}
    (hr : env "r" = some (.int (j : Int))) (hj : j ≠ 0) :
    evalExpr env m (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64)) = .ok (.int 1) := by
  simp [evalExpr, hr, Val.compare]
  exact hj

theorem scanTokenAux_eval_eq_u64_zero {env : Env} {m : Mem} {j : Nat}
    (hr : env "r" = some (.int (j : Int))) (hj : j = 0) :
    evalExpr env m (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64)) = .ok (.int 0) := by
  subst hj
  simp [evalExpr, hr, Val.compare]

theorem scanTokenAux_eval_andThen_one {env : Env} {m : Mem} {a b : Expr}
    (ha : evalExpr env m a = .ok (.int 1)) (hb : evalExpr env m b = .ok (.int 1)) :
    evalExpr env m (.andThen a b) = .ok (.int 1) := by
  simp [evalExpr, ha, hb, Val.truthy]

theorem scanTokenAux_eval_andThen_one_zero {env : Env} {m : Mem} {a b : Expr}
    (ha : evalExpr env m a = .ok (.int 1)) (hb : evalExpr env m b = .ok (.int 0)) :
    evalExpr env m (.andThen a b) = .ok (.int 0) := by
  simp [evalExpr, ha, hb, Val.truthy]

theorem scanTokenAux_eval_andThen_zero {env : Env} {m : Mem} {a b : Expr}
    (ha : evalExpr env m a = .ok (.int 0)) :
    evalExpr env m (.andThen a b) = .ok (.int 0) := by
  simp [evalExpr, ha, Val.truthy]

theorem scanTokenAux_eval_orElse_one {env : Env} {m : Mem} {a b : Expr}
    (ha : evalExpr env m a = .ok (.int 1)) :
    evalExpr env m (.orElse a b) = .ok (.int 1) := by
  simp [evalExpr, ha, Val.truthy]

theorem scanTokenAux_eval_orElse_zero_zero {env : Env} {m : Mem} {a b : Expr}
    (ha : evalExpr env m a = .ok (.int 0)) (hb : evalExpr env m b = .ok (.int 0)) :
    evalExpr env m (.orElse a b) = .ok (.int 0) := by
  simp [evalExpr, ha, hb, Val.truthy]

theorem scanTokenAux_eval_orElse_zero_one {env : Env} {m : Mem} {a b : Expr}
    (ha : evalExpr env m a = .ok (.int 0)) (hb : evalExpr env m b = .ok (.int 1)) :
    evalExpr env m (.orElse a b) = .ok (.int 1) := by
  simp [evalExpr, ha, hb, Val.truthy]

theorem scanTokenAux_evalCond_true_of_one {env : Env} {m : Mem} {e : Expr}
    (h : evalExpr env m e = .ok (.int 1)) : evalCond env m e = .ok true := by
  simp [evalCond, h, Val.truthy]

theorem scanTokenAux_evalCond_false_of_zero {env : Env} {m : Mem} {e : Expr}
    (h : evalExpr env m e = .ok (.int 0)) : evalCond env m e = .ok false := by
  simp [evalCond, h, Val.truthy]

/-! ### Byte and cell bridges -/

theorem scanTokenAux_cell_block {m : Mem} {b : Block} {o : Offset} {c : UInt8}
    (h : m.cell? b o = some (.byte c)) :
    ∃ blk : Alloc, m.blocks b = some blk ∧ o < blk.size := by
  cases hb : m.blocks b with
  | none => simp [Mem.cell?, hb] at h
  | some blk =>
      by_cases hlt : o < blk.size
      · exact ⟨blk, rfl, hlt⟩
      · simp [Mem.cell?, hb, hlt] at h

theorem scanTokenAux_getElem?_get {bs : Bytes} {i : Nat} (hi : i < bs.length) :
    bs.get? i = some (bs.get ⟨i, hi⟩) := by
  simp only [List.get?]
  rw [List.getElem?_eq_getElem hi]
  rfl

theorem scanTokenAux_byte_eval {env : Env} {m : Mem} {b : Block} {o : Offset} {i : Nat} {c : UInt8}
    (hp : env "p" = some (.ptr b o))
    (hi : env "i" = some (.int (i : Int)))
    (hi64 : i < 2 ^ 64)
    (hblk : ∃ blk : Alloc, m.blocks b = some blk ∧ o + i < blk.size)
    (hc : m.cell? b (o + i) = some (.byte c)) :
    evalExpr env m (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) =
      .ok (.int (c.toNat : Int)) := by
  obtain ⟨blk, hblk', hlt⟩ := hblk
  have h := eval_byte_at env m b blk o (.var "i" .u64) i c hp
    (scanTokenAux_eval_var hi) hi64 rfl hblk' hlt hc
  simpa [u8AtIndex, stringByteAt] using h

/-- The same byte load, when the loader is a general `r`-indexed `u8AtIndex`. -/
theorem scanTokenAux_byteR_eval {env : Env} {m : Mem} {b : Block} {o : Offset} {j : Nat} {c : UInt8}
    (hp : env "p" = some (.ptr b o))
    (hr : env "r" = some (.int (j : Int)))
    (hj64 : j < 2 ^ 64)
    (hblk : ∃ blk : Alloc, m.blocks b = some blk ∧ o + j < blk.size)
    (hc : m.cell? b (o + j) = some (.byte c)) :
    evalExpr env m (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) =
      .ok (.int (c.toNat : Int)) := by
  obtain ⟨blk, hblk', hlt⟩ := hblk
  have h := eval_byte_at env m b blk o (.var "r" .u64) j c hp
    (scanTokenAux_eval_var hr) hj64 rfl hblk' hlt hc
  simpa [u8AtIndex, stringByteAt] using h

/-! ### Recogniser word -/

theorem scanTokenAux_word_some {bs : Bytes} {i : Nat} {tk : Json.Token}
    (h : tokenAt bs i = some tk) :
    scanTokenWord bs i = tk.stop * 16 + kindTag tk.kind := by
  simp [scanTokenWord, h]

theorem scanTokenAux_word_none {bs : Bytes} {i : Nat} (h : tokenAt bs i = none) :
    scanTokenWord bs i = 0 := by
  simp [scanTokenWord, h]

/-! ### `tokenAt` at recognised byte classes -/

theorem scanTokenAux_tokenAt_openBracket {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs.get? i = some b) (hb : b = 0x5B) :
    tokenAt bs i = some ⟨.openBracket, i, i + 1⟩ := by
  subst hb
  unfold tokenAt
  rw [h]
  simp

theorem scanTokenAux_tokenAt_closeBracket {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs.get? i = some b) (hb : b = 0x5D) :
    tokenAt bs i = some ⟨.closeBracket, i, i + 1⟩ := by
  subst hb
  unfold tokenAt
  rw [h]
  simp

theorem scanTokenAux_tokenAt_openBrace {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs.get? i = some b) (hb : b = 0x7B) :
    tokenAt bs i = some ⟨.openBrace, i, i + 1⟩ := by
  subst hb
  unfold tokenAt
  rw [h]
  simp

theorem scanTokenAux_tokenAt_closeBrace {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs.get? i = some b) (hb : b = 0x7D) :
    tokenAt bs i = some ⟨.closeBrace, i, i + 1⟩ := by
  subst hb
  unfold tokenAt
  rw [h]
  simp

theorem scanTokenAux_tokenAt_comma {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs.get? i = some b) (hb : b = 0x2C) :
    tokenAt bs i = some ⟨.comma, i, i + 1⟩ := by
  subst hb
  unfold tokenAt
  rw [h]
  simp

theorem scanTokenAux_tokenAt_colon {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs.get? i = some b) (hb : b = 0x3A) :
    tokenAt bs i = some ⟨.colon, i, i + 1⟩ := by
  subst hb
  unfold tokenAt
  rw [h]
  simp

theorem scanTokenAux_tokenAt_string_some {bs : Bytes} {i L : Nat} {b : UInt8}
    (h : bs.get? i = some b) (hb : b = 0x22)
    (hs : scanAhead (bs.drop (i + 1)) = some L)
    (hL : i + 1 + L ≤ bs.length) :
    tokenAt bs i = some ⟨.string, i, i + 1 + L⟩ := by
  subst hb
  unfold tokenAt
  rw [h]
  simp [isQuoteB, Sealean.Json.Stage1.isQuote, hs, hL]

theorem scanTokenAux_tokenAt_string_none {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs.get? i = some b) (hb : b = 0x22)
    (hs : scanAhead (bs.drop (i + 1)) = none) :
    tokenAt bs i = none := by
  subst hb
  unfold tokenAt
  rw [h]
  simp [isQuoteB, Sealean.Json.Stage1.isQuote, hs]

theorem scanTokenAux_tokenAt_true {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs.get? i = some b) (hb : b = 0x74)
    (hr : runOf bs i = [0x74, 0x72, 0x75, 0x65]) :
    tokenAt bs i = some ⟨.boolTrue, i, scalarEnd bs i⟩ := by
  subst hb
  unfold tokenAt
  rw [h]
  simp [isQuoteB, Sealean.Json.Stage1.isQuote, hr]

theorem scanTokenAux_tokenAt_false {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs.get? i = some b) (hb : b = 0x66)
    (hr : runOf bs i = [0x66, 0x61, 0x6C, 0x73, 0x65]) :
    tokenAt bs i = some ⟨.boolFalse, i, scalarEnd bs i⟩ := by
  subst hb
  unfold tokenAt
  rw [h]
  simp [isQuoteB, Sealean.Json.Stage1.isQuote, hr]

theorem scanTokenAux_tokenAt_null {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs.get? i = some b) (hb : b = 0x6E)
    (hr : runOf bs i = [0x6E, 0x75, 0x6C, 0x6C]) :
    tokenAt bs i = some ⟨.null, i, scalarEnd bs i⟩ := by
  subst hb
  unfold tokenAt
  rw [h]
  simp [isQuoteB, Sealean.Json.Stage1.isQuote, hr]

theorem scanTokenAux_tokenAt_true_none {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs.get? i = some b) (hb : b = 0x74)
    (hr : runOf bs i ≠ [0x74, 0x72, 0x75, 0x65]) :
    tokenAt bs i = none := by
  subst hb
  unfold tokenAt
  rw [h]
  simp [isQuoteB, Sealean.Json.Stage1.isQuote, hr]

theorem scanTokenAux_tokenAt_false_none {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs.get? i = some b) (hb : b = 0x66)
    (hr : runOf bs i ≠ [0x66, 0x61, 0x6C, 0x73, 0x65]) :
    tokenAt bs i = none := by
  subst hb
  unfold tokenAt
  rw [h]
  simp [isQuoteB, Sealean.Json.Stage1.isQuote, hr]

theorem scanTokenAux_tokenAt_null_none {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs.get? i = some b) (hb : b = 0x6E)
    (hr : runOf bs i ≠ [0x6E, 0x75, 0x6C, 0x6C]) :
    tokenAt bs i = none := by
  subst hb
  unfold tokenAt
  rw [h]
  simp [isQuoteB, Sealean.Json.Stage1.isQuote, hr]

theorem scanTokenAux_tokenAt_number_none {bs : Bytes} {i : Nat} {c : UInt8}
    (h : bs.get? i = some c) (hd : isDigitByte c = true ∨ c = 0x2D)
    (hR : RfcNumber (runOf bs i) = false) :
    tokenAt bs i = none := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := number_branch_facts hd
  unfold tokenAt
  rw [h]
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hR]

theorem scanTokenAux_beq_false_of_ne {c : UInt8} {k : Nat} (h : c.toNat ≠ k) (hk : k < 256) :
    (c == UInt8.ofNat k) = false := by
  cases hh : (c == UInt8.ofNat k) with
  | false => rfl
  | true =>
      exfalso
      apply h
      have h1 : c = UInt8.ofNat k := beq_iff_eq.mp hh
      rw [h1]
      exact UInt8.toNat_ofNat_of_lt' hk

theorem scanTokenAux_tokenAt_none {bs : Bytes} {i : Nat} {c : UInt8}
    (h : bs.get? i = some c)
    (h91 : c.toNat ≠ 91) (h93 : c.toNat ≠ 93) (h123 : c.toNat ≠ 123)
    (h125 : c.toNat ≠ 125) (h44 : c.toNat ≠ 44) (h58 : c.toNat ≠ 58)
    (h34 : c.toNat ≠ 34) (h116 : c.toNat ≠ 116) (h102 : c.toNat ≠ 102)
    (h110 : c.toNat ≠ 110) (h45 : c.toNat ≠ 45)
    (hdig : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) :
    tokenAt bs i = none := by
  have h1 : (c == 0x5B) = false := scanTokenAux_beq_false_of_ne (k := 91) h91 (by decide)
  have h2 : (c == 0x5D) = false := scanTokenAux_beq_false_of_ne (k := 93) h93 (by decide)
  have h3 : (c == 0x7B) = false := scanTokenAux_beq_false_of_ne (k := 123) h123 (by decide)
  have h4 : (c == 0x7D) = false := scanTokenAux_beq_false_of_ne (k := 125) h125 (by decide)
  have h5 : (c == 0x2C) = false := scanTokenAux_beq_false_of_ne (k := 44) h44 (by decide)
  have h6 : (c == 0x3A) = false := scanTokenAux_beq_false_of_ne (k := 58) h58 (by decide)
  have h7 : isQuoteB c = false := by
    unfold isQuoteB Sealean.Json.Stage1.isQuote
    exact scanTokenAux_beq_false_of_ne (k := 34) h34 (by decide)
  have h8 : (c == 0x74) = false := scanTokenAux_beq_false_of_ne (k := 116) h116 (by decide)
  have h9 : (c == 0x66) = false := scanTokenAux_beq_false_of_ne (k := 102) h102 (by decide)
  have h10 : (c == 0x6E) = false := scanTokenAux_beq_false_of_ne (k := 110) h110 (by decide)
  have hdigB : isDigitByte c = false := by
    unfold isDigitByte
    rw [decide_eq_false_iff_not]
    intro hh
    exact hdig ⟨by simpa using hh.1, by simpa using hh.2⟩
  have h11 : (c == 0x2D || isDigitByte c) = false := by
    have h45' : (c == 0x2D) = false := scanTokenAux_beq_false_of_ne (k := 45) h45 (by decide)
    rw [h45', hdigB]
    rfl
  unfold tokenAt
  rw [h]
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-! ### The helper contracts as generic kernels -/

theorem scanTokenAux_scanString_generic : SatisfiesTotal scanStringFunc scanGenericContract := by
  intro args m hpre
  obtain ⟨bs, hpre'⟩ := hpre
  obtain ⟨v, m', hhalt, hpost⟩ := scanString_totalCorrect bs args m hpre'
  obtain ⟨b, o, start, n, hargs, hlen, hstart, hn64, hn66, hblk, hbytes, hq⟩ := hpre'
  exact ⟨v, m', hhalt, bs, b, o, start, n, hargs, hpost, hbytes⟩

theorem scanTokenAux_rfcNumber_generic : SatisfiesTotal rfcNumberFunc rfcNumberGenericContract := by
  intro args m hpre
  obtain ⟨bs, b, o, i, n, hargs, hlen, hi, hn30, hbytes, hstart⟩ := hpre
  obtain ⟨v, m', hhalt, hpost⟩ :=
    rfcNumber_totalCorrect bs args m ⟨b, o, i, n, hargs, hlen, hi, hn30, hbytes, hstart⟩
  exact ⟨v, m', hhalt, bs, b, o, i, n, hargs, hpost, hbytes⟩

theorem scanTokenAux_string_extern {env : Env} {m : Mem} {vs : List Val}
    (hargs : evalExprs env m [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] = .ok vs)
    (hpre : scanGenericPre vs m) {k : Cont} :
    ∃ v m', scanGenericPost vs m v m' ∧
      Step ⟨env, m,
        .extern stringKernel [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
          (some "r"), k⟩
        (finish (bindDest env (some "r") v) m' k) :=
  extern_step_ofContract (f := scanStringFunc) (c := scanGenericContract)
    (h := scanTokenAux_scanString_generic) hargs hpre

theorem scanTokenAux_literal_extern {env : Env} {m : Mem} {vs : List Val}
    (hargs : evalExprs env m [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] = .ok vs)
    (hpre : literalPre vs m) {k : Cont} :
    ∃ v m', literalPost vs m v m' ∧
      Step ⟨env, m,
        .extern literalKernel [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
          (some "r"), k⟩
        (finish (bindDest env (some "r") v) m' k) :=
  extern_step_ofContract (f := literalFunc) (c := literalContract)
    (h := literal_totalCorrect) hargs hpre

theorem scanTokenAux_rfc_extern {env : Env} {m : Mem} {vs : List Val}
    (hargs : evalExprs env m [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] = .ok vs)
    (hpre : rfcNumberGenericPre vs m) {k : Cont} :
    ∃ v m', rfcNumberGenericPost vs m v m' ∧
      Step ⟨env, m,
        .extern rfcNumberKernel [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
          (some "r"), k⟩
        (finish (bindDest env (some "r") v) m' k) :=
  extern_step_ofContract (f := rfcNumberFunc) (c := rfcNumberGenericContract)
    (h := scanTokenAux_rfcNumber_generic) hargs hpre

/-! ### Buffer and literal bridges -/

theorem scanTokenAux_scanAhead_le_length : (l : List UInt8) → (k : Nat) →
    scanAhead l = some k → k ≤ l.length
  | [], k, h => by simp [scanAhead] at h
  | c :: rest, k, h => by
      rw [scanAhead.eq_def] at h
      try dsimp only at h
      by_cases hq : isQuote c = true
      · rw [if_pos hq] at h
        simp only [Option.some.injEq] at h
        simp only [List.length_cons]; omega
      · rw [if_neg hq] at h
        by_cases hb : isBackslash c = true
        · rw [if_pos hb] at h
          cases rest with
          | nil => simp at h
          | cons e rest' =>
            try dsimp only at h
            by_cases hes : isSimpleEscape e = true
            · rw [if_pos hes] at h
              rw [Option.map_eq_some_iff] at h
              obtain ⟨k', hk', hk⟩ := h
              have ih := scanTokenAux_scanAhead_le_length rest' k' hk'
              simp only [List.length_cons] at ih ⊢
              omega
            · rw [if_neg hes] at h
              by_cases heu : isU e = true
              · rw [if_pos heu] at h
                cases rest' with
                | nil => simp at h
                | cons d1 rest1 =>
                  try dsimp only at h
                  cases rest1 with
                  | nil => simp at h
                  | cons d2 rest2 =>
                    try dsimp only at h
                    cases rest2 with
                    | nil => simp at h
                    | cons d3 rest3 =>
                      try dsimp only at h
                      cases rest3 with
                      | nil => simp at h
                      | cons d4 rest'' =>
                        try dsimp only at h
                        by_cases hx : (isHexDigit d1 && (isHexDigit d2 && (isHexDigit d3 && isHexDigit d4))) = true
                        · rw [if_pos hx] at h
                          rw [Option.map_eq_some_iff] at h
                          obtain ⟨k', hk', hk⟩ := h
                          have ih := scanTokenAux_scanAhead_le_length rest'' k' hk'
                          simp only [List.length_cons] at ih ⊢
                          omega
                        · rw [if_neg hx] at h
                          simp at h
              · rw [if_neg heu] at h
                simp at h
        · rw [if_neg hb] at h
          by_cases hctl : isControl c = true
          · rw [if_pos hctl] at h
            simp at h
          · rw [if_neg hctl] at h
            by_cases hasci : isAscii c = true
            · rw [if_pos hasci] at h
              rw [Option.map_eq_some_iff] at h
              obtain ⟨k', hk', hk⟩ := h
              have ih := scanTokenAux_scanAhead_le_length rest k' hk'
              simp only [List.length_cons] at ih ⊢
              omega
            · rw [if_neg hasci] at h
              by_cases hc2 : decide (c.toNat < 0xC2) = true
              · rw [if_pos hc2] at h; simp at h
              · rw [if_neg hc2] at h
                by_cases he0 : decide (c.toNat < 0xE0) = true
                · rw [if_pos he0] at h
                  cases rest with
                  | nil => simp at h
                  | cons b1 rest' =>
                    try dsimp only at h
                    by_cases hcont : isCont b1 = true
                    · rw [if_pos hcont] at h
                      rw [Option.map_eq_some_iff] at h
                      obtain ⟨k', hk', hk⟩ := h
                      have ih := scanTokenAux_scanAhead_le_length rest' k' hk'
                      simp only [List.length_cons] at ih ⊢
                      omega
                    · rw [if_neg hcont] at h; simp at h
                · rw [if_neg he0] at h
                  by_cases hf0 : decide (c.toNat < 0xF0) = true
                  · rw [if_pos hf0] at h
                    cases rest with
                    | nil => simp at h
                    | cons b1 rest1 =>
                      try dsimp only at h
                      cases rest1 with
                      | nil => simp at h
                      | cons b2 rest' =>
                        try dsimp only at h
                        by_cases hcont : (isCont b1 && (isCont b2 && second3Ok c b1)) = true
                        · rw [if_pos hcont] at h
                          rw [Option.map_eq_some_iff] at h
                          obtain ⟨k', hk', hk⟩ := h
                          have ih := scanTokenAux_scanAhead_le_length rest' k' hk'
                          simp only [List.length_cons] at ih ⊢
                          omega
                        · rw [if_neg hcont] at h; simp at h
                  · rw [if_neg hf0] at h
                    by_cases hf5 : decide (c.toNat < 0xF5) = true
                    · rw [if_pos hf5] at h
                      cases rest with
                      | nil => simp at h
                      | cons b1 rest1 =>
                        try dsimp only at h
                        cases rest1 with
                        | nil => simp at h
                        | cons b2 rest2 =>
                          try dsimp only at h
                          cases rest2 with
                          | nil => simp at h
                          | cons b3 rest' =>
                            try dsimp only at h
                            by_cases hcont : (isCont b1 && (isCont b2 && (isCont b3 && second4Ok c b1))) = true
                            · rw [if_pos hcont] at h
                              rw [Option.map_eq_some_iff] at h
                              obtain ⟨k', hk', hk⟩ := h
                              have ih := scanTokenAux_scanAhead_le_length rest' k' hk'
                              simp only [List.length_cons] at ih ⊢; omega
                            · rw [if_neg hcont] at h; simp at h
                    · rw [if_neg hf5] at h; simp at h

theorem scanTokenAux_bytes_block_bounds {m : Mem} {b : Block} {o : Offset} {bs : Json.Bytes}
    (hbytes : (Assertion.bytes b o bs).holds m) (hpos : 1 ≤ bs.length) :
    ∃ blk : Alloc, m.blocks b = some blk ∧ o + bs.length ≤ blk.size := by
  have hlt : bs.length - 1 < bs.length := by omega
  obtain ⟨blk, hblk, hsize⟩ := scanTokenAux_cell_block (hbytes (bs.length - 1) hlt)
  have h1 : o + (bs.length - 1) + 1 ≤ blk.size := Nat.succ_le_of_lt hsize
  have h2 : o + (bs.length - 1) + 1 = o + bs.length := by
    rw [Nat.add_assoc, Nat.sub_add_cancel hpos]
  refine ⟨blk, hblk, ?_⟩
  rw [← h2]
  exact h1

theorem scanTokenAux_bytes_inBounds {m : Mem} {b : Block} {o : Offset} {bs : Json.Bytes}
    (hbytes : (Assertion.bytes b o bs).holds m) (hpos : 1 ≤ bs.length) :
    m.inBounds b o bs.length = true := by
  obtain ⟨blk, hblk, hle⟩ := scanTokenAux_bytes_block_bounds hbytes hpos
  unfold Mem.inBounds
  rw [hblk]
  exact decide_eq_true hle

theorem scanTokenAux_take_drop_eq {bs : Json.Bytes} {i : Nat} (v : Json.Bytes)
    (hlen : i + v.length ≤ bs.length)
    (hcells : ∀ k, k < v.length → bs.get? (i + k) = v.get? k) :
    (bs.drop i).take v.length = v := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop]
    omega
  · intro m hm1 hm2
    have hk : m < v.length := hm2
    have hget : bs.get? (i + m) = v.get? m := hcells m hk
    have hbl : i + m < bs.length := by omega
    simp only [List.get?] at hget
    rw [List.getElem?_eq_getElem hbl, List.getElem?_eq_getElem hk] at hget
    rw [List.getElem_take, List.getElem_drop]
    exact Option.some.inj hget

theorem scanTokenAux_slice_getElem {bs : Json.Bytes} {i : Nat} {v : Json.Bytes}
    (hslice : (bs.drop i).take v.length = v)
    (hspan : i + v.length ≤ bs.length) :
    ∀ k (hk : k < v.length) (hbl : i + k < bs.length),
      bs.get ⟨i + k, hbl⟩ = v.get ⟨k, hk⟩ := by
  intro k hk hbl
  have hkl : k < ((bs.drop i).take v.length).length := by
    rw [List.length_take, List.length_drop]
    omega
  have hkdrop : k < (bs.drop i).length := by
    have h := hkl
    rw [List.length_take] at h
    exact Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)
  have h1 : ((bs.drop i).take v.length)[k]? = some (v.get ⟨k, hk⟩) := by
    rw [hslice, List.getElem?_eq_getElem hk]
    rfl
  have h2 : ((bs.drop i).take v.length)[k]? = some (bs.get ⟨i + k, hbl⟩) := by
    rw [List.getElem?_take, if_pos hk, List.getElem?_drop, List.getElem?_eq_getElem hbl]
    rfl
  exact (Option.some.inj (h1.symm.trans h2)).symm

theorem scanTokenAux_slice_cells {m : Mem} {db : Block} {do' : Offset} {bs : Json.Bytes}
    {i : Nat} {v : Json.Bytes}
    (hbs : (Assertion.bytes db do' bs).holds m)
    (hslice : (bs.drop i).take v.length = v)
    (hspan : i + v.length ≤ bs.length) :
    ∀ k (hk : k < v.length), m.cell? db (do' + (i + k)) = some (.byte (v.get ⟨k, hk⟩)) := by
  intro k hk
  have hbl : i + k < bs.length := by omega
  have hb := hbs (i + k) hbl
  have hg := scanTokenAux_slice_getElem hslice hspan k hk hbl
  rw [hg] at hb
  simpa [Nat.add_assoc] using hb

theorem scanTokenAux_beq_memval_byte_false {a b : UInt8} (h : a ≠ b) :
    (MemVal.byte a == MemVal.byte b : Bool) = false := by
  have hb : (a == b) = false := Bool.eq_false_iff.mpr (fun hh => h (beq_iff_eq.mp hh))
  show (a == b) = false
  exact hb

theorem scanTokenAux_beq_byte_false {a b : UInt8} (h : a ≠ b) :
    (some (MemVal.byte a) == some (MemVal.byte b) : Bool) = false :=
  scanTokenAux_beq_memval_byte_false h

theorem scanTokenAux_cell_beq_true {x : Option MemVal} {c : UInt8}
    (h : x = some (.byte c)) : (x == some (.byte c)) = true := by
  rw [h]
  show (c == c) = true
  exact beq_iff_eq.mpr rfl

theorem scanTokenAux_some_byte_beq {x : Option MemVal} {c : UInt8}
    (h : (x == some (.byte c)) = true) : x = some (.byte c) := by
  cases x with
  | none => cases h
  | some v =>
      cases v with
      | undef => cases h
      | frag v q i => cases h
      | byte c' =>
          have h1 : (c' == c) = true := h
          rw [beq_iff_eq.mp h1]

theorem scanTokenAux_literalReads_of_cells {m : Mem} {b : Block} {o : Offset} :
    ∀ (v : Json.Bytes),
      (∀ k (hk : k < v.length), m.cell? b (o + k) = some (.byte (v.get ⟨k, hk⟩))) →
      literalReads m b o v = true
  | [], _ => rfl
  | c :: cs, h => by
      simp only [literalReads, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · exact scanTokenAux_cell_beq_true (by simpa using h 0 (by simp))
      · refine scanTokenAux_literalReads_of_cells cs ?_
        intro k hk
        have hk1 := h (k + 1) (by simp; exact hk)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk1

theorem scanTokenAux_scalarEnd_eq_of_lit_boundary {bs : Json.Bytes} {i len : Nat}
    {lit : Json.Bytes}
    (hlen : len = lit.length)
    (hspan : i + len ≤ bs.length)
    (hget : ∀ k (hk : k < len), bs.get? (i + k) = lit.get? k)
    (hscalar : AllScalar lit)
    (hbnd : i + len = bs.length ∨
      ∃ d : UInt8, bs.get? (i + len) = some d ∧ isScalarByte d = false) :
    scalarEnd bs i = i + len := by
  have hge : len ≤ ((bs.drop i).takeWhile isScalarByte).length := by
    apply le_takeWhile_length
    · rw [List.length_drop]; omega
    · intro k c hk hg
      have hk' : k < len := hk
      have hlit := hget k hk'
      have hg' : bs.get? (i + k) = some c := by
        simp only [List.get?] at hg ⊢
        rw [List.getElem?_drop] at hg
        exact hg
      have hvc : lit.get? k = some c := by rw [← hlit]; exact hg'
      exact hscalar c (List.mem_of_getElem? (by simpa only [List.get?] using hvc))
  have hle : ((bs.drop i).takeWhile isScalarByte).length ≤ len := by
    rcases hbnd with hEq | ⟨d, hd, hdns⟩
    · have h := takeWhile_length_le isScalarByte (bs.drop i)
      rw [List.length_drop] at h
      omega
    · have hstop : (bs.drop i).get? len = some d := by
        simp only [List.get?] at hd ⊢
        rw [List.getElem?_drop]
        exact hd
      exact takeWhile_length_le_of_stop hstop hdns
  unfold scalarEnd
  omega

theorem scanTokenAux_literalReads_of_runOf {m : Mem} {b : Block} {o : Offset} {bs : Json.Bytes}
    {i : Nat} {lit : Json.Bytes}
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hi : i < bs.length)
    (hrun : runOf bs i = lit) :
    literalReads m b (o + i) lit = true := by
  have hlenlit : lit.length = scalarEnd bs i - i := by
    rw [← hrun]
    exact runOf_length bs i
  have hspan : i + lit.length ≤ bs.length := by
    rw [hlenlit]
    have h1 : i ≤ bs.length := by omega
    have h2 := scalarEnd_le_length (bs := bs) (i := i) h1
    unfold scalarEnd at h2 ⊢
    omega
  have htake : (bs.drop i).take lit.length = lit := by
    unfold runOf at hrun
    rw [← hlenlit] at hrun
    exact hrun
  have hcells := scanTokenAux_slice_cells (v := lit) hbytes htake hspan
  exact scanTokenAux_literalReads_of_cells lit (fun k hk => by
    simpa [Nat.add_assoc] using hcells k hk)

theorem scanTokenAux_literalResult_true_reads (m : Mem) (db : Block) (do' : Offset)
    (i n : Nat)
    (hcell : m.cell? db (do' + i) = some (.byte 0x74))
    (hres : literalResult m db do' i n = i + 4) :
    i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesTrue = true := by
  unfold literalResult at hres
  by_cases h1 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesNull = true
  · rw [if_pos h1] at hres
    exfalso
    have hnull := h1.2
    have hbeq : (some (MemVal.byte 0x74) == some (MemVal.byte 0x6E) : Bool) = false :=
      scanTokenAux_beq_byte_false (by decide)
    simp [literalBytesNull, literalReads, hcell, hbeq] at hnull
  · rw [if_neg h1] at hres
    by_cases h2 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesTrue = true
    · exact h2
    · rw [if_neg h2] at hres
      by_cases h3 : i + 5 ≤ n ∧ literalReads m db (do' + i) literalBytesFalse = true
      · rw [if_pos h3] at hres
        omega
      · rw [if_neg h3] at hres
        omega

theorem scanTokenAux_literalResult_false_reads (m : Mem) (db : Block) (do' : Offset)
    (i n : Nat)
    (hcell : m.cell? db (do' + i) = some (.byte 0x66))
    (hres : literalResult m db do' i n = i + 5) :
    i + 5 ≤ n ∧ literalReads m db (do' + i) literalBytesFalse = true := by
  unfold literalResult at hres
  by_cases h1 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesNull = true
  · rw [if_pos h1] at hres
    omega
  · rw [if_neg h1] at hres
    by_cases h2 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesTrue = true
    · rw [if_pos h2] at hres
      omega
    · rw [if_neg h2] at hres
      by_cases h3 : i + 5 ≤ n ∧ literalReads m db (do' + i) literalBytesFalse = true
      · exact h3
      · rw [if_neg h3] at hres
        omega

theorem scanTokenAux_literalResult_null_reads (m : Mem) (db : Block) (do' : Offset)
    (i n : Nat)
    (hres : literalResult m db do' i n = i + 4)
    (hcell : m.cell? db (do' + i) = some (.byte 0x6E)) :
    i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesNull = true := by
  unfold literalResult at hres
  by_cases h1 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesNull = true
  · exact h1
  · rw [if_neg h1] at hres
    by_cases h2 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesTrue = true
    · rw [if_pos h2] at hres
      exfalso
      have htr := h2.2
      have hbeq : (some (MemVal.byte 0x6E) == some (MemVal.byte 0x74) : Bool) = false :=
        scanTokenAux_beq_byte_false (by decide)
      simp [literalBytesTrue, literalReads, hcell, hbeq] at htr
    · rw [if_neg h2] at hres
      by_cases h3 : i + 5 ≤ n ∧ literalReads m db (do' + i) literalBytesFalse = true
      · rw [if_pos h3] at hres
        omega
      · rw [if_neg h3] at hres
        omega

theorem scanTokenAux_literalResult_null_zero (m : Mem) (db : Block) (do' : Offset)
    (i n : Nat) (hres : literalResult m db do' i n = 0) :
    ¬ (i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesNull = true) := by
  intro h
  unfold literalResult at hres
  rw [if_pos h] at hres
  omega

theorem scanTokenAux_literalResult_true_zero (m : Mem) (db : Block) (do' : Offset)
    (i n : Nat) (hcell : m.cell? db (do' + i) = some (.byte 0x74))
    (hres : literalResult m db do' i n = 0) :
    ¬ (i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesTrue = true) := by
  intro h
  unfold literalResult at hres
  have h1 : ¬ (i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesNull = true) := by
    intro h0
    have hnull := h0.2
    have hbeq : (some (MemVal.byte 0x74) == some (MemVal.byte 0x6E) : Bool) = false :=
      scanTokenAux_beq_byte_false (by decide)
    simp [literalBytesNull, literalReads, hcell, hbeq] at hnull
  rw [if_neg h1, if_pos h] at hres
  omega

theorem scanTokenAux_literalResult_false_zero (m : Mem) (db : Block) (do' : Offset)
    (i n : Nat) (hcell : m.cell? db (do' + i) = some (.byte 0x66))
    (hres : literalResult m db do' i n = 0) :
    ¬ (i + 5 ≤ n ∧ literalReads m db (do' + i) literalBytesFalse = true) := by
  intro h
  unfold literalResult at hres
  have h1 : ¬ (i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesNull = true) := by
    intro h0
    have hnull := h0.2
    have hbeq : (some (MemVal.byte 0x66) == some (MemVal.byte 0x6E) : Bool) = false :=
      scanTokenAux_beq_byte_false (by decide)
    simp [literalBytesNull, literalReads, hcell, hbeq] at hnull
  have h2 : ¬ (i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesTrue = true) := by
    intro h0
    have htr := h0.2
    have hbeq : (some (MemVal.byte 0x66) == some (MemVal.byte 0x74) : Bool) = false :=
      scanTokenAux_beq_byte_false (by decide)
    simp [literalBytesTrue, literalReads, hcell, hbeq] at htr
  rw [if_neg h1, if_neg h2, if_pos h] at hres
  omega

/-! ### The entry environment and the branch conditions -/

def scanTokenAux_env0 (b o i n : Nat) : Env := (scanTokenAux_env b o i n).update "r" (.int 0)

theorem scanTokenAux_env0_p (b o i n : Nat) :
    scanTokenAux_env0 b o i n "p" = some (.ptr b o) := scanTokenAux_env_upd_zero_p b o i n

theorem scanTokenAux_env0_i (b o i n : Nat) :
    scanTokenAux_env0 b o i n "i" = some (.int (i : Int)) := scanTokenAux_env_upd_zero_i b o i n

theorem scanTokenAux_env0_n (b o i n : Nat) :
    scanTokenAux_env0 b o i n "n" = some (.int (n : Int)) := scanTokenAux_env_upd_zero_n b o i n

theorem scanTokenAux_env0_r (b o i n : Nat) :
    scanTokenAux_env0 b o i n "r" = some (.int (0 : Int)) := scanTokenAux_env_upd_r b o i n 0

theorem scanTokenAux_eval_inB_true {env : Env} {m : Mem} {i n : Nat}
    (hiE : env "i" = some (.int (i : Int))) (hnE : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) (hin : i < n) :
    evalExpr env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (.int 1) := by
  have hi_mod : (i : Int) % 18446744073709551616 = (i : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hi64)
  have hn_mod : (n : Int) % 18446744073709551616 = (n : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hn64)
  simp [evalExpr, hiE, hnE, Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, Expr.ty, hi_mod, hn_mod, hin]

theorem scanTokenAux_eval_inB_false {env : Env} {m : Mem} {i n : Nat}
    (hiE : env "i" = some (.int (i : Int))) (hnE : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) (hin : ¬ i < n) :
    evalExpr env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (.int 0) := by
  have hi_mod : (i : Int) % 18446744073709551616 = (i : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hi64)
  have hn_mod : (n : Int) % 18446744073709551616 = (n : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hn64)
  simp [evalExpr, hiE, hnE, Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, Expr.ty, hi_mod, hn_mod, hin]

theorem scanTokenAux_eval_le_const {env : Env} {m : Mem} {i : Nat} {c : UInt8} {k : Nat}
    (hk : k < 256)
    (he : evalExpr env m (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) =
      .ok (.int (c.toNat : Int))) :
    evalExpr env m (.cmp .le (.const (.int (k : Int)) .u8)
      (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))) =
      .ok (.int (if k ≤ c.toNat then 1 else 0)) := by
  have hc8 : ((c.toNat : Int) % 256) = (c.toNat : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr c.toNat_lt)
  have hk8 : ((k : Int) % 256) = (k : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hk)
  rw [show evalExpr env m (.cmp .le (.const (.int (k : Int)) .u8)
        (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))) =
      (match evalExpr env m (.const (.int (k : Int)) .u8) with
        | .error f => .error f
        | .ok va => match evalExpr env m (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) with
          | .error f => .error f
          | .ok vb => Val.compare Ty.u8 .le va vb) from rfl]
  rw [he]
  simp only [evalExpr, u8AtIndex, Expr.ty, Val.compare, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, Bool.false_eq_true, if_false, hc8, hk8]
  by_cases h : k ≤ c.toNat
  · simpa [hk8, hc8, Int.ofNat_le] using h
  · simpa [hk8, hc8, Int.ofNat_lt] using (not_le.mp h : c.toNat < k)

theorem scanTokenAux_eval_le {env : Env} {m : Mem} {i : Nat} {c : UInt8} {k : Nat}
    (hk : k < 256)
    (he : evalExpr env m (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) =
      .ok (.int (c.toNat : Int))) :
    evalExpr env m (.cmp .le (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
      (.const (.int (k : Int)) .u8)) =
      .ok (.int (if c.toNat ≤ k then 1 else 0)) := by
  have hc8 : ((c.toNat : Int) % 256) = (c.toNat : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr c.toNat_lt)
  have hk8 : ((k : Int) % 256) = (k : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hk)
  rw [show evalExpr env m (.cmp .le (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
        (.const (.int (k : Int)) .u8)) =
      (match evalExpr env m (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) with
        | .error f => .error f
        | .ok va => match evalExpr env m (.const (.int (k : Int)) .u8) with
          | .error f => .error f
          | .ok vb => Val.compare (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)).ty .le va vb) from rfl]
  rw [he]
  simp only [evalExpr, u8AtIndex, Expr.ty, Val.compare, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, Bool.false_eq_true, if_false, hc8, hk8]
  by_cases h : c.toNat ≤ k
  · rw [show (2 : Int) ^ 8 = 256 by decide]
    rw [hc8, hk8]
    simp [h]
  · rw [show (2 : Int) ^ 8 = 256 by decide]
    rw [hc8, hk8]
    simp [h]

theorem scanTokenAux_eval_eq_u64 {env : Env} {m : Mem} {e nn : Nat}
    (hr : env "r" = some (.int (e : Int))) (hn : env "n" = some (.int (nn : Int))) :
    evalExpr env m (.cmp .eq (.var "r" .u64) (.var "n" .u64)) =
      .ok (.int (if e = nn then 1 else 0)) := by
  simp [evalExpr, hr, hn, Val.compare, Expr.ty]
  by_cases h : e = nn <;> simp [h, Int.ofNat_inj]

theorem scanTokenAux_eval_args {env : Env} {m : Mem} {b o i n : Nat}
    (hp : env "p" = some (.ptr b o)) (hiE : env "i" = some (.int (i : Int)))
    (hnE : env "n" = some (.int (n : Int))) :
    evalExprs env m [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] =
      .ok [.ptr b o, .int (i : Int), .int (n : Int)] := by
  simp [evalExprs, evalExpr, hp, hiE, hnE]

theorem scanTokenAux_bytes_get? {m : Mem} {b : Block} {o : Offset} {bs : Json.Bytes}
    {i : Nat} {c : UInt8}
    (hbytes : (Assertion.bytes b o bs).holds m) (hi : i < bs.length)
    (hget : bs.get? i = some c) :
    m.cell? b (o + i) = some (.byte c) := by
  have hb := hbytes i hi
  have hg : bs.get ⟨i, hi⟩ = c := by
    simpa [List.get?, List.getElem?_eq_getElem hi] using hget
  rw [hg] at hb
  exact hb

theorem scanTokenAux_eval_byte_of_get {b o i n : Nat} {bs : Json.Bytes} {m : Mem} {c : UInt8}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m) (hget : bs.get? i = some c) :
    evalExpr (scanTokenAux_env0 b o i n) m
      (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) = .ok (.int (c.toNat : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hcell : m.cell? b (o + i) = some (.byte c) :=
    scanTokenAux_bytes_get? hbytes (by omega) hget
  obtain ⟨blk, hblk, hlt⟩ := scanTokenAux_cell_block hcell
  exact scanTokenAux_byte_eval (scanTokenAux_env0_p b o i n) (scanTokenAux_env0_i b o i n) hi64
    ⟨blk, hblk, hlt⟩ hcell

/-! ### The non-scalar byte list and the literal boundary test -/

def scanTokenAux_nonScalar : List Nat := [34, 44, 58, 91, 93, 123, 125, 32, 9, 10, 13]

def scanTokenAux_boundary (p : Expr) : Expr :=
  .orElse (.cmp .eq (.var "r" .u64) (.var "n" .u64))
    (scanTokenAux_nonScalar.foldr
      (fun (k : Nat) acc => .orElse (.cmp .eq (u8AtIndex p (.var "r" .u64))
        (.const (.int (k : Int)) .u8)) acc)
      (.const (.int 0) .bool))

theorem scanTokenAux_eval_byte_or_list (env : Env) (m : Mem) (p : Expr) {c : UInt8}
    (hb : evalExpr env m (u8AtIndex p (.var "r" .u64)) = .ok (.int (c.toNat : Int))) :
    ∀ l : List Nat,
      evalExpr env m (l.foldr (fun (k : Nat) acc =>
        .orElse (.cmp .eq (u8AtIndex p (.var "r" .u64)) (.const (.int (k : Int)) .u8)) acc)
        (.const (.int 0) .bool)) =
        .ok (.int (if l.any (fun k => decide (c.toNat = k)) then 1 else 0))
  | [] => by simp [evalExpr]
  | k :: ks => by
      have ih := scanTokenAux_eval_byte_or_list env m p hb ks
      have heq : evalExpr env m
          (.cmp .eq (u8AtIndex p (.var "r" .u64)) (.const (.int (k : Int)) .u8)) =
          .ok (.int (if c.toNat = k then 1 else 0)) := scanTokenAux_eval_eq_byte hb
      rw [List.foldr_cons]
      by_cases hk : c.toNat = k
      · have h1 : evalExpr env m
            (.cmp .eq (u8AtIndex p (.var "r" .u64)) (.const (.int (k : Int)) .u8)) =
            .ok (.int 1) := by rw [heq, if_pos hk]
        rw [scanTokenAux_eval_orElse_one (b := ks.foldr (fun (k : Nat) acc =>
          .orElse (.cmp .eq (u8AtIndex p (.var "r" .u64)) (.const (.int (k : Int)) .u8)) acc)
          (.const (.int 0) .bool)) h1]
        simp [List.any_cons, hk]
      · have h0 : evalExpr env m
            (.cmp .eq (u8AtIndex p (.var "r" .u64)) (.const (.int (k : Int)) .u8)) =
            .ok (.int 0) := by rw [heq, if_neg hk]
        by_cases hany : ks.any (fun k => decide (c.toNat = k)) = true
        · have h1 : evalExpr env m (ks.foldr (fun (k : Nat) acc =>
              .orElse (.cmp .eq (u8AtIndex p (.var "r" .u64)) (.const (.int (k : Int)) .u8)) acc)
              (.const (.int 0) .bool)) = .ok (.int 1) := by
            rw [ih]; simp [hany]
          rw [scanTokenAux_eval_orElse_zero_one h0 h1]
          simp [List.any_cons, hk, hany]
        · have h0' : evalExpr env m (ks.foldr (fun (k : Nat) acc =>
              .orElse (.cmp .eq (u8AtIndex p (.var "r" .u64)) (.const (.int (k : Int)) .u8)) acc)
              (.const (.int 0) .bool)) = .ok (.int 0) := by
            rw [ih]; simp [hany]
          rw [scanTokenAux_eval_orElse_zero_zero h0 h0']
          simp [List.any_cons, hk, hany]

theorem scanTokenAux_eval_boundary {env : Env} {m : Mem} {b o e nn : Nat} {c : UInt8}
    (hp : env "p" = some (.ptr b o))
    (hr : env "r" = some (.int (e : Int)))
    (hn : env "n" = some (.int (nn : Int)))
    (hb : evalExpr env m (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) =
      .ok (.int (c.toNat : Int))) :
    evalExpr env m (scanTokenAux_boundary (.var "p" (.ptr .u8))) =
      .ok (.int (if (e = nn ∨ scanTokenAux_nonScalar.any (fun k => decide (c.toNat = k)) = true)
        then 1 else 0)) := by
  have heq := scanTokenAux_eval_eq_u64 (env := env) (m := m) hr hn
  have hlist := scanTokenAux_eval_byte_or_list env m (.var "p" (.ptr .u8)) hb scanTokenAux_nonScalar
  unfold scanTokenAux_boundary
  by_cases hen : e = nn
  · have h1 : evalExpr env m (.cmp .eq (.var "r" .u64) (.var "n" .u64)) =
        .ok (.int 1) := by rw [heq, if_pos hen]
    rw [scanTokenAux_eval_orElse_one h1]
    simp [hen]
  · have h0 : evalExpr env m (.cmp .eq (.var "r" .u64) (.var "n" .u64)) =
        .ok (.int 0) := by rw [heq, if_neg hen]
    by_cases hany : scanTokenAux_nonScalar.any (fun k => decide (c.toNat = k)) = true
    · have h2 : evalExpr env m (scanTokenAux_nonScalar.foldr
          (fun (k : Nat) acc => .orElse (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64))
            (.const (.int (k : Int)) .u8)) acc)
          (.const (.int 0) .bool)) = .ok (.int 1) := by rw [hlist]; simp [hany]
      rw [scanTokenAux_eval_orElse_zero_one h0 h2]
      simp [hen, hany]
    · have h2 : evalExpr env m (scanTokenAux_nonScalar.foldr
          (fun (k : Nat) acc => .orElse (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64))
            (.const (.int (k : Int)) .u8)) acc)
          (.const (.int 0) .bool)) = .ok (.int 0) := by rw [hlist]; simp [hany]
      rw [scanTokenAux_eval_orElse_zero_zero h0 h2]
      simp [hen, hany]

theorem scanTokenAux_scalar_false_of_eq (c : UInt8) {k : Nat}
    (hk : k = 34 ∨ k = 44 ∨ k = 58 ∨ k = 91 ∨ k = 93 ∨ k = 123 ∨ k = 125 ∨
      k = 32 ∨ k = 9 ∨ k = 10 ∨ k = 13) (h : c.toNat = k) :
    isScalarByte c = false := by
  have hk256 : k < 256 := by
    rcases hk with h | h | h | h | h | h | h | h | h | h | h <;> omega
  have hc : c = UInt8.ofNat k := by
    apply UInt8.toNat_inj.mp
    rw [h, UInt8.toNat_ofNat_of_lt' hk256]
  rw [hc]
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem scanTokenAux_scalar_true_of_ne (c : UInt8)
    (h34 : c.toNat ≠ 34) (h44 : c.toNat ≠ 44) (h58 : c.toNat ≠ 58)
    (h91 : c.toNat ≠ 91) (h93 : c.toNat ≠ 93) (h123 : c.toNat ≠ 123)
    (h125 : c.toNat ≠ 125) (h32 : c.toNat ≠ 32) (h9 : c.toNat ≠ 9)
    (h10 : c.toNat ≠ 10) (h13 : c.toNat ≠ 13) :
    isScalarByte c = true := by
  have h1 : (c == 0x22) = false := scanTokenAux_beq_false_of_ne (k := 34) h34 (by decide)
  have h2 : (c == 0x2C) = false := scanTokenAux_beq_false_of_ne (k := 44) h44 (by decide)
  have h3 : (c == 0x3A) = false := scanTokenAux_beq_false_of_ne (k := 58) h58 (by decide)
  have h4 : (c == 0x5B) = false := scanTokenAux_beq_false_of_ne (k := 91) h91 (by decide)
  have h5 : (c == 0x5D) = false := scanTokenAux_beq_false_of_ne (k := 93) h93 (by decide)
  have h6 : (c == 0x7B) = false := scanTokenAux_beq_false_of_ne (k := 123) h123 (by decide)
  have h7 : (c == 0x7D) = false := scanTokenAux_beq_false_of_ne (k := 125) h125 (by decide)
  have h8 : (c == 0x20) = false := scanTokenAux_beq_false_of_ne (k := 32) h32 (by decide)
  have h9' : (c == 0x09) = false := scanTokenAux_beq_false_of_ne (k := 9) h9 (by decide)
  have h10' : (c == 0x0A) = false := scanTokenAux_beq_false_of_ne (k := 10) h10 (by decide)
  have h11 : (c == 0x0D) = false := scanTokenAux_beq_false_of_ne (k := 13) h13 (by decide)
  unfold isScalarByte isQuoteB isDelimB isSpaceB
  simp only [Sealean.Json.Stage1.isQuote, Sealean.Json.Stage1.isDelim,
    Sealean.Json.Stage1.isSpace]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9', h10', h11]
  rfl

theorem scanTokenAux_any_nonScalar_false {c : UInt8}
    (h : scanTokenAux_nonScalar.any (fun k => decide (c.toNat = k)) = false) :
    isScalarByte c = true := by
  have hall : ∀ k, k ∈ scanTokenAux_nonScalar → (decide (c.toNat = k)) = false := by
    intro k hk
    have hh := List.any_eq_false.mp h k hk
    cases hd : decide (c.toNat = k) with
    | false => rfl
    | true => exact absurd hd hh
  have h34 : c.toNat ≠ 34 := of_decide_eq_false (hall 34 (by simp [scanTokenAux_nonScalar]))
  have h44 : c.toNat ≠ 44 := of_decide_eq_false (hall 44 (by simp [scanTokenAux_nonScalar]))
  have h58 : c.toNat ≠ 58 := of_decide_eq_false (hall 58 (by simp [scanTokenAux_nonScalar]))
  have h91 : c.toNat ≠ 91 := of_decide_eq_false (hall 91 (by simp [scanTokenAux_nonScalar]))
  have h93 : c.toNat ≠ 93 := of_decide_eq_false (hall 93 (by simp [scanTokenAux_nonScalar]))
  have h123 : c.toNat ≠ 123 := of_decide_eq_false (hall 123 (by simp [scanTokenAux_nonScalar]))
  have h125 : c.toNat ≠ 125 := of_decide_eq_false (hall 125 (by simp [scanTokenAux_nonScalar]))
  have h32 : c.toNat ≠ 32 := of_decide_eq_false (hall 32 (by simp [scanTokenAux_nonScalar]))
  have h9 : c.toNat ≠ 9 := of_decide_eq_false (hall 9 (by simp [scanTokenAux_nonScalar]))
  have h10 : c.toNat ≠ 10 := of_decide_eq_false (hall 10 (by simp [scanTokenAux_nonScalar]))
  have h13 : c.toNat ≠ 13 := of_decide_eq_false (hall 13 (by simp [scanTokenAux_nonScalar]))
  exact scanTokenAux_scalar_true_of_ne c h34 h44 h58 h91 h93 h123 h125 h32 h9 h10 h13

theorem scanTokenAux_scalar_false_of_any {c : UInt8}
    (h : scanTokenAux_nonScalar.any (fun k => decide (c.toNat = k)) = true) :
    isScalarByte c = false := by
  obtain ⟨k, hk, hd⟩ := List.any_eq_true.mp h
  have hkval : k = 34 ∨ k = 44 ∨ k = 58 ∨ k = 91 ∨ k = 93 ∨ k = 123 ∨ k = 125 ∨
      k = 32 ∨ k = 9 ∨ k = 10 ∨ k = 13 := by
    simpa [scanTokenAux_nonScalar] using hk
  exact scanTokenAux_scalar_false_of_eq c hkval (of_decide_eq_true hd)

theorem scanTokenAux_scalarEnd_gt_of_prefix {bs : Json.Bytes} {i e : Nat} {c : UInt8}
    (hget : bs.get? e = some c) (hsc : isScalarByte c = true) (hie : i ≤ e)
    (hpre : ∀ k, k < e - i →
      ∃ d : UInt8, bs.get? (i + k) = some d ∧ isScalarByte d = true) :
    e + 1 ≤ scalarEnd bs i := by
  have hlen : e < bs.length := get?_some_lt hget
  have hm : e + 1 - i ≤ (bs.drop i).length := by
    rw [List.length_drop]; omega
  have hstep : e + 1 - i ≤ ((bs.drop i).takeWhile isScalarByte).length := by
    apply le_takeWhile_length hm
    intro k d hk hd
    have hd' : bs.get? (i + k) = some d := by
      simp only [List.get?] at hd ⊢
      rw [List.getElem?_drop] at hd
      exact hd
    by_cases hlt : i + k < e
    · obtain ⟨d', hd'', hsc'⟩ := hpre k (by omega)
      rw [hd''] at hd'
      injection hd' with hdd
      rw [← hdd]; exact hsc'
    · have heq : i + k = e := by omega
      rw [heq] at hd'
      rw [hget] at hd'
      injection hd' with hdd
      rw [← hdd]; exact hsc
  unfold scalarEnd
  omega

theorem scanTokenAux_env0_update2_p (b o i n j : Nat) :
    ((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))) "p" = some (.ptr b o) := by
  unfold scanTokenAux_env0
  rw [scanTokenAux_env_upd_upd_r b o i n j (.int 0)]
  exact scanTokenAux_env_upd_p b o i n j

theorem scanTokenAux_env0_update2_i (b o i n j : Nat) :
    ((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))) "i" = some (.int (i : Int)) := by
  unfold scanTokenAux_env0
  rw [scanTokenAux_env_upd_upd_r b o i n j (.int 0)]
  exact scanTokenAux_env_upd_i b o i n j

theorem scanTokenAux_env0_update2_n (b o i n j : Nat) :
    ((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))) "n" = some (.int (n : Int)) := by
  unfold scanTokenAux_env0
  rw [scanTokenAux_env_upd_upd_r b o i n j (.int 0)]
  exact scanTokenAux_env_upd_n b o i n j

theorem scanTokenAux_env0_update2_r (b o i n j : Nat) :
    ((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))) "r" = some (.int (j : Int)) := by
  simp [Env.update]

theorem scanTokenAux_bytes_eq {m : Mem} {b : Block} {o : Offset} {bs bs' : Json.Bytes}
    (hb1 : (Assertion.bytes b o bs).holds m)
    (hb2 : (Assertion.bytes b o bs').holds m)
    (hl : bs.length = bs'.length) : bs = bs' := by
  apply List.ext_getElem
  · exact hl
  · intro k h1 h2
    have c1 := hb1 k h1
    have c2 := hb2 k h2
    rw [c1] at c2
    injection c2 with h
    injection h with hh

theorem scanTokenAux_args_eq {b o i n b' o' s' n' : Nat}
    (h : ([.ptr b' o', .int (s' : Int), .int (n' : Int)] : List Val) =
      [.ptr b o, .int (i : Int), .int (n : Int)]) :
    b' = b ∧ o' = o ∧ s' = i ∧ n' = n := by
  injection h with h1 htail
  injection htail with h2 htail2
  injection htail2 with h3 _
  injection h1 with hb ho
  injection h2 with h2'
  injection h3 with h3'
  exact ⟨hb, ho, Int.ofNat_inj.mp h2', Int.ofNat_inj.mp h3'⟩

theorem scanTokenAux_scanPost_drop {bs : Json.Bytes} {b o start n : Nat} {m : Mem}
    {v : Val} {m' : Mem}
    (h : scanPost bs [.ptr b o, .int (start : Int), .int (n : Int)] m v m') :
    bs.length = n ∧
      ((∃ k, scanAhead (bs.drop (start + 1)) = some k ∧
          v = .int ((start + 1 + k : Nat) : Int) ∧ m' = m) ∨
        (scanAhead (bs.drop (start + 1)) = none ∧ v = .int 0 ∧ m' = m)) := by
  unfold scanPost at h
  obtain ⟨b', o', s', n', hargs, hlen, hd⟩ := h
  obtain ⟨rfl, rfl, hst, hn⟩ := scanTokenAux_args_eq hargs
  subst hst
  subst hn
  exact ⟨hlen, hd⟩

theorem scanTokenAux_rfcPost_drop {bs : Json.Bytes} {b o i n : Nat} {m : Mem}
    {v : Val} {m' : Mem}
    (h : rfcNumberPost bs [.ptr b o, .int (i : Int), .int (n : Int)] m v m') :
    bs.length = n ∧ v = .int (rfcEnd bs i : Int) ∧ m' = m := by
  unfold rfcNumberPost at h
  obtain ⟨b', o', i', n', hargs, hlen, hm, hv⟩ := h
  obtain ⟨rfl, rfl, hii, hnn⟩ := scanTokenAux_args_eq hargs
  subst hii
  subst hnn
  exact ⟨hlen, hv, hm⟩

theorem scanTokenAux_literalPost_drop {m : Mem} {b o i n : Nat} {v : Val} {m' : Mem}
    (h : literalPost [.ptr b o, .int (i : Int), .int (n : Int)] m v m') :
    v = .int (literalResult m b o i n : Int) ∧ m' = m := by
  unfold literalPost at h
  obtain ⟨b', o', i', n', hargs, hi, hn, hv, hm⟩ := h
  obtain ⟨rfl, rfl, hii, hnn⟩ := scanTokenAux_args_eq hargs
  subst hii
  subst hnn
  exact ⟨hv, hm⟩

theorem scanTokenAux_scanAhead_bound {bs : Json.Bytes} {i L : Nat}
    (hi : i < bs.length) (hs : scanAhead (bs.drop (i + 1)) = some L) :
    i + 1 + L ≤ bs.length := by
  have hL := scanTokenAux_scanAhead_le_length (bs.drop (i + 1)) L hs
  rw [List.length_drop] at hL
  omega

theorem scanTokenAux_word_openBracket {bs : Json.Bytes} {i : Nat}
    (h : tokenAt bs i = some ⟨.openBracket, i, i + 1⟩) :
    scanTokenWord bs i = (i + 1) * 16 := by
  simp [scanTokenWord, h, kindTag]

theorem scanTokenAux_word_closeBracket {bs : Json.Bytes} {i : Nat}
    (h : tokenAt bs i = some ⟨.closeBracket, i, i + 1⟩) :
    scanTokenWord bs i = (i + 1) * 16 + 1 := by
  simp [scanTokenWord, h, kindTag]

theorem scanTokenAux_word_openBrace {bs : Json.Bytes} {i : Nat}
    (h : tokenAt bs i = some ⟨.openBrace, i, i + 1⟩) :
    scanTokenWord bs i = (i + 1) * 16 + 2 := by
  simp [scanTokenWord, h, kindTag]

theorem scanTokenAux_word_closeBrace {bs : Json.Bytes} {i : Nat}
    (h : tokenAt bs i = some ⟨.closeBrace, i, i + 1⟩) :
    scanTokenWord bs i = (i + 1) * 16 + 3 := by
  simp [scanTokenWord, h, kindTag]

theorem scanTokenAux_word_comma {bs : Json.Bytes} {i : Nat}
    (h : tokenAt bs i = some ⟨.comma, i, i + 1⟩) :
    scanTokenWord bs i = (i + 1) * 16 + 4 := by
  simp [scanTokenWord, h, kindTag]

theorem scanTokenAux_word_colon {bs : Json.Bytes} {i : Nat}
    (h : tokenAt bs i = some ⟨.colon, i, i + 1⟩) :
    scanTokenWord bs i = (i + 1) * 16 + 5 := by
  simp [scanTokenWord, h, kindTag]

/-! ### The structural byte arms -/

theorem scanTokenAux_arm_openBracket {b o i n : Nat} {bs : Json.Bytes} {m : Mem}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some 0x5B) :
    HaltsTo ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_ites, .seq scanTokenAux_retStmt .stop⟩
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hIn := scanTokenAux_eval_inB_true (m := m) (scanTokenAux_env0_i b o i n) (scanTokenAux_env0_n b o i n) hi64 hn64 hi
  have hbE := scanTokenAux_eval_byte_of_get hi hlen h8 hbytes hget
  have hq : evalExpr (scanTokenAux_env0 b o i n) m
      (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 91) .u8))) = .ok (.int 1) :=
    scanTokenAux_eval_andThen_one hIn (by
      simpa using (scanTokenAux_eval_eq_byte (k := 91) hbE))
  have hcond : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_ites) = .ok true :=
    scanTokenAux_evalCond_true_of_one hq
  have hstep : Step ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_ites, .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨scanTokenAux_env0 b o i n, m,
        .assign (.local "r") (.arith .mul
          (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)
          (.const (.int 16) .u64) .u64),
        .seq scanTokenAux_retStmt .stop⟩) := Step.iteTrue hcond
  have hval : evalExpr (scanTokenAux_env0 b o i n) m
      (.arith .mul (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)
        (.const (.int 16) .u64) .u64) = .ok (.int ((i + 1) * 16 : Nat)) := by
    refine scanTokenAux_eval_mul_u64 (wa := ((i + 1 : Nat) : Int)) (wb := 16) ?_ (by simp [evalExpr]) ?_
    · exact scanTokenAux_eval_add_u64 (scanTokenAux_eval_var (scanTokenAux_env0_i b o i n)) (by simp [evalExpr])
        (scanTokenAux_val_add_nat i 1 (by omega) (by decide) (by omega))
    · exact scanTokenAux_val_mul_nat (i + 1) 16 (by omega) (by decide) (by omega)
  have hword : scanTokenWord bs i = (i + 1) * 16 :=
    scanTokenAux_word_openBracket (scanTokenAux_tokenAt_openBracket hget rfl)
  simpa [hword] using
    (Steps.sound (Steps.refl _) (HaltsTo.step hstep (scanTokenAux_assign_halts _ _ _ _ hval)))

theorem scanTokenAux_arm_closeBracket {b o i n : Nat} {bs : Json.Bytes} {m : Mem}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some 0x5D) :
    HaltsTo ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_ites, .seq scanTokenAux_retStmt .stop⟩
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hIn := scanTokenAux_eval_inB_true (m := m) (scanTokenAux_env0_i b o i n) (scanTokenAux_env0_n b o i n) hi64 hn64 hi
  have hbE := scanTokenAux_eval_byte_of_get hi hlen h8 hbytes hget
  have hf0 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_ites) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 91) hbE)
  have hq : evalExpr (scanTokenAux_env0 b o i n) m
      (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 93) .u8))) = .ok (.int 1) :=
    scanTokenAux_eval_andThen_one hIn (by
      simpa using (scanTokenAux_eval_eq_byte (k := 93) hbE))
  have hcond : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i1) = .ok true :=
    scanTokenAux_evalCond_true_of_one hq
  have hstep : Step ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_i1, .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨scanTokenAux_env0 b o i n, m,
        .assign (.local "r") (.arith .add
          (.arith .mul (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)
            (.const (.int 16) .u64) .u64)
          (.const (.int 1) .u64) .u64),
        .seq scanTokenAux_retStmt .stop⟩) := Step.iteTrue hcond
  have hval : evalExpr (scanTokenAux_env0 b o i n) m
      (.arith .add (.arith .mul (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)
          (.const (.int 16) .u64) .u64) (.const (.int 1) .u64) .u64) =
      .ok (.int ((i + 1) * 16 + 1 : Nat)) := by
    refine scanTokenAux_eval_add_u64 (wa := (((i + 1) * 16 : Nat) : Int)) (wb := 1) ?_ (by simp [evalExpr]) ?_
    · refine scanTokenAux_eval_mul_u64 (wa := ((i + 1 : Nat) : Int)) (wb := 16) ?_ (by simp [evalExpr]) ?_
      · exact scanTokenAux_eval_add_u64 (scanTokenAux_eval_var (scanTokenAux_env0_i b o i n)) (by simp [evalExpr])
          (scanTokenAux_val_add_nat i 1 (by omega) (by decide) (by omega))
      · exact scanTokenAux_val_mul_nat (i + 1) 16 (by omega) (by decide) (by omega)
    · exact scanTokenAux_val_add_nat ((i + 1) * 16) 1 (by omega) (by decide) (by omega)
  have hword : scanTokenWord bs i = (i + 1) * 16 + 1 :=
    scanTokenAux_word_closeBracket (scanTokenAux_tokenAt_closeBracket hget rfl)
  simpa [hword] using
    (Steps.sound (scanTokenAux_skip1 _ _ _ hf0)
      (HaltsTo.step hstep (scanTokenAux_assign_halts _ _ _ _ hval)))

theorem scanTokenAux_arm_openBrace {b o i n : Nat} {bs : Json.Bytes} {m : Mem}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some 0x7B) :
    HaltsTo ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_ites, .seq scanTokenAux_retStmt .stop⟩
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hIn := scanTokenAux_eval_inB_true (m := m) (scanTokenAux_env0_i b o i n) (scanTokenAux_env0_n b o i n) hi64 hn64 hi
  have hbE := scanTokenAux_eval_byte_of_get hi hlen h8 hbytes hget
  have hf0 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_ites) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 91) hbE)
  have hf1 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i1) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 93) hbE)
  have hq : evalExpr (scanTokenAux_env0 b o i n) m
      (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 123) .u8))) = .ok (.int 1) :=
    scanTokenAux_eval_andThen_one hIn (by
      simpa using (scanTokenAux_eval_eq_byte (k := 123) hbE))
  have hcond : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i2) = .ok true :=
    scanTokenAux_evalCond_true_of_one hq
  have hstep : Step ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_i2, .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨scanTokenAux_env0 b o i n, m,
        .assign (.local "r") (.arith .add
          (.arith .mul (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)
            (.const (.int 16) .u64) .u64)
          (.const (.int 2) .u64) .u64),
        .seq scanTokenAux_retStmt .stop⟩) := Step.iteTrue hcond
  have hval : evalExpr (scanTokenAux_env0 b o i n) m
      (.arith .add (.arith .mul (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)
          (.const (.int 16) .u64) .u64) (.const (.int 2) .u64) .u64) =
      .ok (.int ((i + 1) * 16 + 2 : Nat)) := by
    refine scanTokenAux_eval_add_u64 (wa := (((i + 1) * 16 : Nat) : Int)) (wb := 2) ?_ (by simp [evalExpr]) ?_
    · refine scanTokenAux_eval_mul_u64 (wa := ((i + 1 : Nat) : Int)) (wb := 16) ?_ (by simp [evalExpr]) ?_
      · exact scanTokenAux_eval_add_u64 (scanTokenAux_eval_var (scanTokenAux_env0_i b o i n)) (by simp [evalExpr])
          (scanTokenAux_val_add_nat i 1 (by omega) (by decide) (by omega))
      · exact scanTokenAux_val_mul_nat (i + 1) 16 (by omega) (by decide) (by omega)
    · exact scanTokenAux_val_add_nat ((i + 1) * 16) 2 (by omega) (by decide) (by omega)
  have hword : scanTokenWord bs i = (i + 1) * 16 + 2 :=
    scanTokenAux_word_openBrace (scanTokenAux_tokenAt_openBrace hget rfl)
  simpa [hword] using
    (Steps.sound (scanTokenAux_skip2 _ _ _ hf0 hf1)
      (HaltsTo.step hstep (scanTokenAux_assign_halts _ _ _ _ hval)))

theorem scanTokenAux_arm_closeBrace {b o i n : Nat} {bs : Json.Bytes} {m : Mem}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some 0x7D) :
    HaltsTo ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_ites, .seq scanTokenAux_retStmt .stop⟩
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hIn := scanTokenAux_eval_inB_true (m := m) (scanTokenAux_env0_i b o i n) (scanTokenAux_env0_n b o i n) hi64 hn64 hi
  have hbE := scanTokenAux_eval_byte_of_get hi hlen h8 hbytes hget
  have hf0 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_ites) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 91) hbE)
  have hf1 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i1) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 93) hbE)
  have hf2 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i2) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 123) hbE)
  have hq : evalExpr (scanTokenAux_env0 b o i n) m
      (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 125) .u8))) = .ok (.int 1) :=
    scanTokenAux_eval_andThen_one hIn (by
      simpa using (scanTokenAux_eval_eq_byte (k := 125) hbE))
  have hcond : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i3) = .ok true :=
    scanTokenAux_evalCond_true_of_one hq
  have hstep : Step ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_i3, .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨scanTokenAux_env0 b o i n, m,
        .assign (.local "r") (.arith .add
          (.arith .mul (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)
            (.const (.int 16) .u64) .u64)
          (.const (.int 3) .u64) .u64),
        .seq scanTokenAux_retStmt .stop⟩) := Step.iteTrue hcond
  have hval : evalExpr (scanTokenAux_env0 b o i n) m
      (.arith .add (.arith .mul (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)
          (.const (.int 16) .u64) .u64) (.const (.int 3) .u64) .u64) =
      .ok (.int ((i + 1) * 16 + 3 : Nat)) := by
    refine scanTokenAux_eval_add_u64 (wa := (((i + 1) * 16 : Nat) : Int)) (wb := 3) ?_ (by simp [evalExpr]) ?_
    · refine scanTokenAux_eval_mul_u64 (wa := ((i + 1 : Nat) : Int)) (wb := 16) ?_ (by simp [evalExpr]) ?_
      · exact scanTokenAux_eval_add_u64 (scanTokenAux_eval_var (scanTokenAux_env0_i b o i n)) (by simp [evalExpr])
          (scanTokenAux_val_add_nat i 1 (by omega) (by decide) (by omega))
      · exact scanTokenAux_val_mul_nat (i + 1) 16 (by omega) (by decide) (by omega)
    · exact scanTokenAux_val_add_nat ((i + 1) * 16) 3 (by omega) (by decide) (by omega)
  have hword : scanTokenWord bs i = (i + 1) * 16 + 3 :=
    scanTokenAux_word_closeBrace (scanTokenAux_tokenAt_closeBrace hget rfl)
  simpa [hword] using
    (Steps.sound (scanTokenAux_skip3 _ _ _ hf0 hf1 hf2)
      (HaltsTo.step hstep (scanTokenAux_assign_halts _ _ _ _ hval)))

theorem scanTokenAux_arm_comma {b o i n : Nat} {bs : Json.Bytes} {m : Mem}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some 0x2C) :
    HaltsTo ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_ites, .seq scanTokenAux_retStmt .stop⟩
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hIn := scanTokenAux_eval_inB_true (m := m) (scanTokenAux_env0_i b o i n) (scanTokenAux_env0_n b o i n) hi64 hn64 hi
  have hbE := scanTokenAux_eval_byte_of_get hi hlen h8 hbytes hget
  have hf0 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_ites) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 91) hbE)
  have hf1 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i1) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 93) hbE)
  have hf2 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i2) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 123) hbE)
  have hf3 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i3) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 125) hbE)
  have hq : evalExpr (scanTokenAux_env0 b o i n) m
      (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 44) .u8))) = .ok (.int 1) :=
    scanTokenAux_eval_andThen_one hIn (by
      simpa using (scanTokenAux_eval_eq_byte (k := 44) hbE))
  have hcond : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i4) = .ok true :=
    scanTokenAux_evalCond_true_of_one hq
  have hstep : Step ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_i4, .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨scanTokenAux_env0 b o i n, m,
        .assign (.local "r") (.arith .add
          (.arith .mul (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)
            (.const (.int 16) .u64) .u64)
          (.const (.int 4) .u64) .u64),
        .seq scanTokenAux_retStmt .stop⟩) := Step.iteTrue hcond
  have hval : evalExpr (scanTokenAux_env0 b o i n) m
      (.arith .add (.arith .mul (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)
          (.const (.int 16) .u64) .u64) (.const (.int 4) .u64) .u64) =
      .ok (.int ((i + 1) * 16 + 4 : Nat)) := by
    refine scanTokenAux_eval_add_u64 (wa := (((i + 1) * 16 : Nat) : Int)) (wb := 4) ?_ (by simp [evalExpr]) ?_
    · refine scanTokenAux_eval_mul_u64 (wa := ((i + 1 : Nat) : Int)) (wb := 16) ?_ (by simp [evalExpr]) ?_
      · exact scanTokenAux_eval_add_u64 (scanTokenAux_eval_var (scanTokenAux_env0_i b o i n)) (by simp [evalExpr])
          (scanTokenAux_val_add_nat i 1 (by omega) (by decide) (by omega))
      · exact scanTokenAux_val_mul_nat (i + 1) 16 (by omega) (by decide) (by omega)
    · exact scanTokenAux_val_add_nat ((i + 1) * 16) 4 (by omega) (by decide) (by omega)
  have hword : scanTokenWord bs i = (i + 1) * 16 + 4 :=
    scanTokenAux_word_comma (scanTokenAux_tokenAt_comma hget rfl)
  simpa [hword] using
    (Steps.sound (scanTokenAux_skip4 _ _ _ hf0 hf1 hf2 hf3)
      (HaltsTo.step hstep (scanTokenAux_assign_halts _ _ _ _ hval)))

theorem scanTokenAux_arm_colon {b o i n : Nat} {bs : Json.Bytes} {m : Mem}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some 0x3A) :
    HaltsTo ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_ites, .seq scanTokenAux_retStmt .stop⟩
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hIn := scanTokenAux_eval_inB_true (m := m) (scanTokenAux_env0_i b o i n) (scanTokenAux_env0_n b o i n) hi64 hn64 hi
  have hbE := scanTokenAux_eval_byte_of_get hi hlen h8 hbytes hget
  have hf0 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_ites) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 91) hbE)
  have hf1 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i1) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 93) hbE)
  have hf2 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i2) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 123) hbE)
  have hf3 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i3) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 125) hbE)
  have hf4 : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i4) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    simpa using (scanTokenAux_eval_eq_byte (k := 44) hbE)
  have hq : evalExpr (scanTokenAux_env0 b o i n) m
      (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 58) .u8))) = .ok (.int 1) :=
    scanTokenAux_eval_andThen_one hIn (by
      simpa using (scanTokenAux_eval_eq_byte (k := 58) hbE))
  have hcond : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i5) = .ok true :=
    scanTokenAux_evalCond_true_of_one hq
  have hstep : Step ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_i5, .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨scanTokenAux_env0 b o i n, m,
        .assign (.local "r") (.arith .add
          (.arith .mul (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)
            (.const (.int 16) .u64) .u64)
          (.const (.int 5) .u64) .u64),
        .seq scanTokenAux_retStmt .stop⟩) := Step.iteTrue hcond
  have hval : evalExpr (scanTokenAux_env0 b o i n) m
      (.arith .add (.arith .mul (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)
          (.const (.int 16) .u64) .u64) (.const (.int 5) .u64) .u64) =
      .ok (.int ((i + 1) * 16 + 5 : Nat)) := by
    refine scanTokenAux_eval_add_u64 (wa := (((i + 1) * 16 : Nat) : Int)) (wb := 5) ?_ (by simp [evalExpr]) ?_
    · refine scanTokenAux_eval_mul_u64 (wa := ((i + 1 : Nat) : Int)) (wb := 16) ?_ (by simp [evalExpr]) ?_
      · exact scanTokenAux_eval_add_u64 (scanTokenAux_eval_var (scanTokenAux_env0_i b o i n)) (by simp [evalExpr])
          (scanTokenAux_val_add_nat i 1 (by omega) (by decide) (by omega))
      · exact scanTokenAux_val_mul_nat (i + 1) 16 (by omega) (by decide) (by omega)
    · exact scanTokenAux_val_add_nat ((i + 1) * 16) 5 (by omega) (by decide) (by omega)
  have hword : scanTokenWord bs i = (i + 1) * 16 + 5 :=
    scanTokenAux_word_colon (scanTokenAux_tokenAt_colon hget rfl)
  simpa [hword] using
    (Steps.sound (scanTokenAux_skip5 _ _ _ hf0 hf1 hf2 hf3 hf4)
      (HaltsTo.step hstep (scanTokenAux_assign_halts _ _ _ _ hval)))

theorem scanTokenAux_word_string {bs : Json.Bytes} {i L : Nat}
    (h : tokenAt bs i = some ⟨.string, i, i + 1 + L⟩) :
    scanTokenWord bs i = (i + 1 + L) * 16 + 10 := by
  simp [scanTokenWord, h, kindTag, Nat.add_assoc]

theorem scanTokenAux_word_null {bs : Json.Bytes} {i e : Nat}
    (h : tokenAt bs i = some ⟨.null, i, e⟩) :
    scanTokenWord bs i = e * 16 + 6 := by
  simp [scanTokenWord, h, kindTag]

theorem scanTokenAux_word_true {bs : Json.Bytes} {i e : Nat}
    (h : tokenAt bs i = some ⟨.boolTrue, i, e⟩) :
    scanTokenWord bs i = e * 16 + 7 := by
  simp [scanTokenWord, h, kindTag]

theorem scanTokenAux_word_false {bs : Json.Bytes} {i e : Nat}
    (h : tokenAt bs i = some ⟨.boolFalse, i, e⟩) :
    scanTokenWord bs i = e * 16 + 8 := by
  simp [scanTokenWord, h, kindTag]

theorem scanTokenAux_arm_quote {b o i n : Nat} {bs : Json.Bytes} {m : Mem}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some 0x22) :
    HaltsTo ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_ites, .seq scanTokenAux_retStmt .stop⟩
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hIn := scanTokenAux_eval_inB_true (m := m) (scanTokenAux_env0_i b o i n) (scanTokenAux_env0_n b o i n) hi64 hn64 hi
  have hbE := scanTokenAux_eval_byte_of_get hi hlen h8 hbytes hget
  have hf (bv : Nat) (hbv : (0x22 : UInt8).toNat ≠ bv) :
      evalCond (scanTokenAux_env0 b o i n) m
        (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int (bv : Int)) .u8))) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    have h := scanTokenAux_eval_eq_byte (k := bv) hbE
    rw [if_neg hbv] at h
    simpa using h
  have hq : evalExpr (scanTokenAux_env0 b o i n) m
      (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 34) .u8))) = .ok (.int 1) :=
    scanTokenAux_eval_andThen_one hIn (by
      simpa using (scanTokenAux_eval_eq_byte (k := 34) hbE))
  have hcond : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i6) = .ok true :=
    scanTokenAux_evalCond_true_of_one hq
  have hskip := scanTokenAux_skip6 (scanTokenAux_env0 b o i n) m (.seq scanTokenAux_retStmt .stop)
    (hf 91 (by decide)) (hf 93 (by decide)) (hf 123 (by decide))
    (hf 125 (by decide)) (hf 44 (by decide)) (hf 58 (by decide))
  let tail : Stmt :=
    .ite (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64))
      (.assign (.local "r")
        (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64)
          (.const (.int 10) .u64) .u64)) .skip
  have hite : Step ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_i6, .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨scanTokenAux_env0 b o i n, m,
        .seq (.extern stringKernel
          [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "r")) tail,
        .seq scanTokenAux_retStmt .stop⟩) := by
    change Step ⟨scanTokenAux_env0 b o i n, m,
        .ite (scanTokenAux_cnd scanTokenAux_i6)
          (.seq (.extern stringKernel
            [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "r")) tail) scanTokenAux_i7,
        .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨scanTokenAux_env0 b o i n, m,
        .seq (.extern stringKernel
          [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "r")) tail,
        .seq scanTokenAux_retStmt .stop⟩)
    exact Step.iteTrue hcond
  have hseq : Step ⟨scanTokenAux_env0 b o i n, m,
        .seq (.extern stringKernel
          [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "r")) tail,
        .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨scanTokenAux_env0 b o i n, m,
        .extern stringKernel [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "r"),
        .seq tail (.seq scanTokenAux_retStmt .stop)⟩) := Step.seq
  have hargs := scanTokenAux_eval_args (m := m) (scanTokenAux_env0_p b o i n) (scanTokenAux_env0_i b o i n)
    (scanTokenAux_env0_n b o i n)
  obtain ⟨blk, hblk, hblen⟩ := scanTokenAux_bytes_block_bounds hbytes (by omega)
  have hpre : scanGenericPre [.ptr b o, .int (i : Int), .int (n : Int)] m :=
    ⟨bs, b, o, i, n, rfl, hlen.symm, hi, by omega, by omega,
      ⟨blk, hblk, by simpa [hlen] using hblen⟩, hbytes, hget⟩
  obtain ⟨v, m', hpost, hstepExt⟩ :=
    scanTokenAux_string_extern (k := .seq tail (.seq scanTokenAux_retStmt .stop)) hargs hpre
  obtain ⟨bs', b', o', start', n', hargs', hscanPost, hbytes'⟩ := hpost
  obtain ⟨rfl, rfl, hst', hn'⟩ := scanTokenAux_args_eq hargs'
  subst hst'
  obtain ⟨hslen, hcases⟩ := scanTokenAux_scanPost_drop hscanPost
  have hbsEq : bs' = bs := scanTokenAux_bytes_eq hbytes' hbytes (by rw [hslen, hlen])
  subst bs'
  rcases hcases with ⟨kk, hscan, hv, hm'⟩ | ⟨hscan, hv, hm'⟩
  · subst hv
    subst m'
    have hspan := scanTokenAux_scanAhead_bound (by omega) hscan
    have hne : evalExpr ((scanTokenAux_env0 b o i n).update "r" (.int ((i + 1 + kk : Nat) : Int))) m
        (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64)) = .ok (.int 1) :=
      scanTokenAux_eval_ne_u64 (j := i + 1 + kk) (by simp [Env.update]) (by omega)
    have hcondTail : evalCond ((scanTokenAux_env0 b o i n).update "r" (.int ((i + 1 + kk : Nat) : Int))) m
        (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64)) = .ok true :=
      scanTokenAux_evalCond_true_of_one hne
    have hmul : evalExpr ((scanTokenAux_env0 b o i n).update "r" (.int ((i + 1 + kk : Nat) : Int))) m
        (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64) =
        .ok (.int (((i + 1 + kk) * 16 : Nat) : Int)) :=
      scanTokenAux_eval_mul_u64 (w := (((i + 1 + kk) * 16 : Nat) : Int))
        (scanTokenAux_eval_var (by simp [Env.update])) (by simp [evalExpr])
        (scanTokenAux_val_mul_nat (i + 1 + kk) 16 (by omega) (by omega) (by omega))
    have hval := scanTokenAux_eval_add_u64 (wa := (((i + 1 + kk) * 16 : Nat) : Int))
      (wb := 10) (w := (((i + 1 + kk) * 16 + 10 : Nat) : Int)) hmul
      (b := .const (.int 10) .u64) (by simp [evalExpr])
      (scanTokenAux_val_add_nat ((i + 1 + kk) * 16) 10 (by omega) (by omega) (by omega))
    have hiteTail : Step ⟨((scanTokenAux_env0 b o i n).update "r" (.int ((i + 1 + kk : Nat) : Int))), m, tail, .seq scanTokenAux_retStmt .stop⟩
        (.step ⟨((scanTokenAux_env0 b o i n).update "r" (.int ((i + 1 + kk : Nat) : Int))), m, .assign (.local "r") (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64) (.const (.int 10) .u64) .u64), .seq scanTokenAux_retStmt .stop⟩) := by
      simpa only [tail] using (Step.iteTrue (t := .assign (.local "r") (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64) (.const (.int 10) .u64) .u64)) (e := .skip) hcondTail)
    have hword : scanTokenWord bs i = (i + 1 + kk) * 16 + 10 :=
      scanTokenAux_word_string (scanTokenAux_tokenAt_string_some hget rfl hscan hspan)
    refine Steps.sound hskip (HaltsTo.step hite (HaltsTo.step hseq (HaltsTo.step hstepExt
      (HaltsTo.step hiteTail (scanTokenAux_assign_halts _ _ _ _ ?_)))))
    simpa [hword] using hval
  · subst hv
    subst m'
    have hne0 : evalExpr ((scanTokenAux_env0 b o i n).update "r" (.int 0)) m
        (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64)) = .ok (.int 0) :=
      scanTokenAux_eval_eq_u64_zero (by simp [Env.update]) rfl
    have hcondTail : evalCond ((scanTokenAux_env0 b o i n).update "r" (.int 0)) m
        (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64)) = .ok false := by
      apply scanTokenAux_evalCond_false_of_zero
      exact hne0
    have hiteTail : Step ⟨((scanTokenAux_env0 b o i n).update "r" (.int 0)), m, tail, .seq scanTokenAux_retStmt .stop⟩
        (.step ⟨((scanTokenAux_env0 b o i n).update "r" (.int 0)), m, .skip, .seq scanTokenAux_retStmt .stop⟩) := by
      simpa only [tail] using (Step.iteFalse (t := .assign (.local "r") (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64) (.const (.int 10) .u64) .u64)) (e := .skip) hcondTail)
    have hword : scanTokenWord bs i = 0 :=
      scanTokenAux_word_none (scanTokenAux_tokenAt_string_none hget rfl hscan)
    rw [hword]
    exact Steps.sound hskip (HaltsTo.step hite (HaltsTo.step hseq (HaltsTo.step hstepExt
      (HaltsTo.step hiteTail (scanTokenAux_skip_halts ((scanTokenAux_env0 b o i n).update "r" (.int 0)) m 0
        (by simp [Env.update]))))))

theorem scanTokenAux_arm_number {b o i n : Nat} {bs : Json.Bytes} {m : Mem}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m)
    {c : UInt8} (hget : bs.get? i = some c)
    (hd : isDigitByte c = true ∨ c = 0x2D) :
    HaltsTo ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_ites, .seq scanTokenAux_retStmt .stop⟩
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hIn := scanTokenAux_eval_inB_true (m := m) (scanTokenAux_env0_i b o i n) (scanTokenAux_env0_n b o i n) hi64 hn64 hi
  have hbE := scanTokenAux_eval_byte_of_get hi hlen h8 hbytes hget
  have hc45 : c.toNat = 45 ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
    rcases hd with hd | hm
    · right
      unfold isDigitByte at hd
      exact of_decide_eq_true hd
    · left
      rw [hm]
      decide
  have hf (bv : Nat) (hbv : c.toNat ≠ bv) :
      evalCond (scanTokenAux_env0 b o i n) m
        (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int (bv : Int)) .u8))) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    have h := scanTokenAux_eval_eq_byte (k := bv) hbE
    rw [if_neg hbv] at h
    simpa using h
  have hfN : evalCond (scanTokenAux_env0 b o i n) m
      (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.orElse (.orElse
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) (.const (.int 110) .u8))
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) (.const (.int 116) .u8)))
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 102) .u8)))) = .ok false := by
    have hb110 : evalExpr (scanTokenAux_env0 b o i n) m
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 110) .u8)) = .ok (.int 0) := by
      have hne : c.toNat ≠ 110 := by
        rcases hc45 with h | ⟨h1,h2⟩ <;> omega
      simpa [hne] using (scanTokenAux_eval_eq_byte (k := 110) hbE)
    have hb116 : evalExpr (scanTokenAux_env0 b o i n) m
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 116) .u8)) = .ok (.int 0) := by
      have hne : c.toNat ≠ 116 := by
        rcases hc45 with h | ⟨h1,h2⟩ <;> omega
      simpa [hne] using (scanTokenAux_eval_eq_byte (k := 116) hbE)
    have hb102 : evalExpr (scanTokenAux_env0 b o i n) m
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 102) .u8)) = .ok (.int 0) := by
      have hne : c.toNat ≠ 102 := by
        rcases hc45 with h | ⟨h1,h2⟩ <;> omega
      simpa [hne] using (scanTokenAux_eval_eq_byte (k := 102) hbE)
    have hinner : evalExpr (scanTokenAux_env0 b o i n) m
        (.orElse (.orElse
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) (.const (.int 110) .u8))
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) (.const (.int 116) .u8)))
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 102) .u8))) = .ok (.int 0) := by
      rw [scanTokenAux_eval_orElse_zero_zero
        (scanTokenAux_eval_orElse_zero_zero hb110 hb116) hb102]
    apply scanTokenAux_evalCond_false_of_zero
    exact scanTokenAux_eval_andThen_one_zero hIn hinner
  have hq : evalExpr (scanTokenAux_env0 b o i n) m
      (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.orElse (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 45) .u8))
          (.andThen
            (.cmp .le (.const (.int 48) .u8) (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)))
            (.cmp .le (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 57) .u8))))) = .ok (.int 1) := by
    have hle1 := scanTokenAux_eval_le_const (i := i) (k := 48) (by decide) hbE
    have hle2 := scanTokenAux_eval_le (i := i) (k := 57) (by decide) hbE
    have h45 : evalExpr (scanTokenAux_env0 b o i n) m
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 45) .u8)) = .ok (.int (if c.toNat = 45 then 1 else 0)) :=
      scanTokenAux_eval_eq_byte hbE
    have hinner : evalExpr (scanTokenAux_env0 b o i n) m
        (.orElse (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 45) .u8))
          (.andThen
            (.cmp .le (.const (.int 48) .u8) (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)))
            (.cmp .le (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 57) .u8)))) = .ok (.int 1) := by
      rcases hc45 with h | ⟨h1, h2⟩
      · have h1' : evalExpr (scanTokenAux_env0 b o i n) m
            (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 45) .u8)) = .ok (.int 1) := by rw [h45, if_pos h]
        exact scanTokenAux_eval_orElse_one h1'
      · have h0' : evalExpr (scanTokenAux_env0 b o i n) m
            (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 45) .u8)) = .ok (.int 0) := by rw [h45, if_neg (by omega)]
        have hl1 : evalExpr (scanTokenAux_env0 b o i n) m
            (.cmp .le (.const (.int 48) .u8) (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))) =
            .ok (.int 1) := by simpa [h1] using hle1
        have hl2 : evalExpr (scanTokenAux_env0 b o i n) m
            (.cmp .le (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 57) .u8)) = .ok (.int 1) := by simpa [h2] using hle2
        exact scanTokenAux_eval_orElse_zero_one h0' (scanTokenAux_eval_andThen_one hl1 hl2)
    exact scanTokenAux_eval_andThen_one hIn hinner
  have hcond : evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i8) = .ok true :=
    scanTokenAux_evalCond_true_of_one hq
  have hskip := scanTokenAux_skip8 (scanTokenAux_env0 b o i n) m (.seq scanTokenAux_retStmt .stop)
    (hf 91 (by rcases hc45 with h | ⟨h1,h2⟩ <;> omega))
    (hf 93 (by rcases hc45 with h | ⟨h1,h2⟩ <;> omega))
    (hf 123 (by rcases hc45 with h | ⟨h1,h2⟩ <;> omega))
    (hf 125 (by rcases hc45 with h | ⟨h1,h2⟩ <;> omega))
    (hf 44 (by rcases hc45 with h | ⟨h1,h2⟩ <;> omega))
    (hf 58 (by rcases hc45 with h | ⟨h1,h2⟩ <;> omega))
    (hf 34 (by rcases hc45 with h | ⟨h1,h2⟩ <;> omega)) hfN
  let tail : Stmt :=
    .ite (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64))
      (.assign (.local "r")
        (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64)
          (.const (.int 9) .u64) .u64)) .skip
  have hite : Step ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_i8, .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨scanTokenAux_env0 b o i n, m,
        .seq (.extern rfcNumberKernel
          [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "r")) tail,
        .seq scanTokenAux_retStmt .stop⟩) := Step.iteTrue hcond
  have hseq : Step ⟨scanTokenAux_env0 b o i n, m,
        .seq (.extern rfcNumberKernel
          [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "r")) tail,
        .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨scanTokenAux_env0 b o i n, m,
        .extern rfcNumberKernel [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "r"),
        .seq tail (.seq scanTokenAux_retStmt .stop)⟩) := Step.seq
  have hargs := scanTokenAux_eval_args (m := m) (scanTokenAux_env0_p b o i n) (scanTokenAux_env0_i b o i n)
    (scanTokenAux_env0_n b o i n)
  have hpre : rfcNumberGenericPre [.ptr b o, .int (i : Int), .int (n : Int)] m := by
    refine ⟨bs, b, o, i, n, rfl, hlen.symm, hi, by omega, hbytes, ?_⟩
    rcases hd with hd | hm
    · exact Or.inr ⟨c, hget, of_decide_eq_true hd⟩
    · exact Or.inl (by rw [← hm]; exact hget)
  obtain ⟨v, m', hpost, hstepExt⟩ :=
    scanTokenAux_rfc_extern (k := .seq tail (.seq scanTokenAux_retStmt .stop)) hargs hpre
  obtain ⟨bs', b', o', i', n', hargs', hpost', hbytes'⟩ := hpost
  obtain ⟨rfl, rfl, hii, hnn⟩ := scanTokenAux_args_eq hargs'
  subst hii
  subst hnn
  obtain ⟨hrlen, hv, hm'⟩ := scanTokenAux_rfcPost_drop hpost'
  have hbsEq : bs' = bs := scanTokenAux_bytes_eq hbytes' hbytes (by rw [hrlen, hlen])
  subst bs'
  subst hv
  subst m'
  let j : Nat := rfcEnd bs i
  have hjdef : j = rfcEnd bs i := rfl
  by_cases hj0 : j = 0
  · have hne0 : evalExpr ((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))) m
        (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64)) = .ok (.int 0) :=
      scanTokenAux_eval_eq_u64_zero (scanTokenAux_env0_update2_r b o i n j) hj0
    have hcondTail : evalCond ((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))) m
        (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64)) = .ok false := by
      apply scanTokenAux_evalCond_false_of_zero
      exact hne0
    have hRfalse : RfcNumber (runOf bs i) = false := by
      by_cases hR : RfcNumber (runOf bs i) = true
      · exfalso
        have hne : runOf bs i ≠ [] := by
          intro hnil; rw [hnil, RfcNumber_nil] at hR; exact Bool.noConfusion hR
        have hgt := scalarEnd_gt_of_runOf_ne_nil hne
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9', h10', h11⟩ := number_branch_facts hd
        have htk := tokenAt_number_aux hget h1 h2 h3 h4 h5 h6 h7 h8' h9' h10' h11 hR rfl
        have hrf : rfcEnd bs i = scalarEnd bs i := by
          unfold rfcEnd; rw [htk]; simp
        have hpos : 0 < j := by rw [hjdef, hrf]; omega
        omega
      · cases hb : RfcNumber (runOf bs i) with
        | false => rfl
        | true => exact absurd hb hR
    have hword : scanTokenWord bs i = 0 :=
      scanTokenAux_word_none (scanTokenAux_tokenAt_number_none hget hd hRfalse)
    rw [hword]
    have hiteTail : Step ⟨((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))), m, tail, .seq scanTokenAux_retStmt .stop⟩
        (.step ⟨((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))), m, .skip, .seq scanTokenAux_retStmt .stop⟩) := by
      simpa only [tail] using (Step.iteFalse (t := .assign (.local "r") (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64) (.const (.int 9) .u64) .u64)) (e := .skip) hcondTail)
    refine Steps.sound hskip (HaltsTo.step hite (HaltsTo.step hseq (HaltsTo.step hstepExt
      (HaltsTo.step hiteTail (scanTokenAux_skip_halts ((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))) m 0 ?_)))))
    rw [hj0]
    exact scanTokenAux_env0_update2_r b o i n 0
  · have hne1 : evalExpr ((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))) m
        (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64)) = .ok (.int 1) :=
      scanTokenAux_eval_ne_u64 (scanTokenAux_env0_update2_r b o i n j) hj0
    have hcondTail : evalCond ((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))) m
        (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64)) = .ok true :=
      scanTokenAux_evalCond_true_of_one hne1
    have htk : ∃ tk, tokenAt bs i = some tk ∧ tk.kind = .number ∧ tk.stop = j := by
      cases h : tokenAt bs i with
      | none =>
          exfalso
          exact hj0 (by rw [hjdef]; unfold rfcEnd; rw [h])
      | some tk =>
          by_cases hk : tk.kind = .number
          · exact ⟨tk, rfl, hk, by rw [hjdef]; unfold rfcEnd; rw [h]; simp [hk]⟩
          · exfalso
            exact hj0 (by rw [hjdef]; unfold rfcEnd; rw [h]; simp [hk])
    obtain ⟨tk, htok, hkind, hstop⟩ := htk
    have hword : scanTokenWord bs i = j * 16 + 9 := by
      have hw := scanTokenAux_word_some htok
      rw [hstop, hkind] at hw
      simpa [kindTag] using hw
    have hjle : j < 2 ^ 30 := by
      have hle := (tokenAt_stop_bounds htok).2
      rw [hstop] at hle
      omega
    have hmul : evalExpr ((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))) m
        (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64) =
        .ok (.int (j * 16 : Nat)) :=
      scanTokenAux_eval_mul_u64 (w := (j * 16 : Nat)) (scanTokenAux_eval_var (scanTokenAux_env0_update2_r b o i n j))
        (by simp [evalExpr]) (scanTokenAux_val_mul_nat j 16 (by omega) (by omega) (by omega))
    have hval := scanTokenAux_eval_add_u64 (wa := (j * 16 : Nat)) (wb := 9)
      (w := ((j * 16 + 9 : Nat) : Int)) hmul
      (b := .const (.int 9) .u64) (by simp [evalExpr])
      (scanTokenAux_val_add_nat (j * 16) 9 (by omega) (by omega) (by omega))
    have hiteTail : Step ⟨((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))), m, tail, .seq scanTokenAux_retStmt .stop⟩
        (.step ⟨((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))), m, .assign (.local "r") (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64) (.const (.int 9) .u64) .u64), .seq scanTokenAux_retStmt .stop⟩) := by
      simpa only [tail] using (Step.iteTrue (t := .assign (.local "r") (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64) (.const (.int 9) .u64) .u64)) (e := .skip) hcondTail)
    refine Steps.sound hskip (HaltsTo.step hite (HaltsTo.step hseq (HaltsTo.step hstepExt
      (HaltsTo.step hiteTail (scanTokenAux_assign_halts _ _ _ _ ?_)))))
    simpa [hword] using hval

theorem scanTokenAux_literalReads_cells {m : Mem} {b : Block} {o : Offset} :
    ∀ (v : Json.Bytes), literalReads m b o v = true →
      ∀ k (hk : k < v.length), m.cell? b (o + k) = some (.byte (v.get ⟨k, hk⟩))
  | [], _, k, hk => by simp at hk
  | c :: cs, h, k, hk => by
      simp only [literalReads, Bool.and_eq_true] at h
      obtain ⟨h0, hrest⟩ := h
      have h0' : m.cell? b o = some (.byte c) := scanTokenAux_some_byte_beq h0
      cases k with
      | zero => simpa using h0'
      | succ k =>
          have hk' : k < cs.length := by simpa using hk
          have hrec := scanTokenAux_literalReads_cells cs hrest k hk'
          have ho : o + Nat.succ k = (o + 1) + k := by ac_rfl
          rw [ho, hrec]
          rfl

theorem scanTokenAux_literal_get_of_reads {m : Mem} {b : Block} {o : Offset}
    {bs lit : Json.Bytes} {i : Nat}
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hreads : literalReads m b (o + i) lit = true)
    (hspan : i + lit.length ≤ bs.length) :
    ∀ k (hk : k < lit.length), bs.get? (i + k) = lit.get? k := by
  intro k hk
  have hc2 := scanTokenAux_literalReads_cells lit hreads k hk
  have hc1 := hbytes (i + k) (by omega)
  have hassoc : (o + i) + k = o + (i + k) := Nat.add_assoc o i k
  rw [hassoc] at hc2
  rw [hc1] at hc2
  injection hc2 with h
  injection h with hh
  rw [List.get?]
  rw [List.get?]
  rw [List.getElem?_eq_getElem (by omega)]
  rw [List.getElem?_eq_getElem hk]
  exact congrArg some (by simpa using hh)

theorem scanTokenAux_literalResult_null_val (m : Mem) (db : Block) (do' : Offset)
    (i n : Nat)
    (hcell : m.cell? db (do' + i) = some (.byte 0x6E))
    (hne : literalResult m db do' i n ≠ 0) :
    literalResult m db do' i n = i + 4 := by
  unfold literalResult at hne ⊢
  by_cases h1 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesNull = true
  · rw [if_pos h1]
  · by_cases h2 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesTrue = true
    · exfalso
      have htr := h2.2
      have hbeq : (some (MemVal.byte 0x6E) == some (MemVal.byte 0x74) : Bool) = false :=
        scanTokenAux_beq_byte_false (by decide)
      simp [literalBytesTrue, literalReads, hcell, hbeq] at htr
    · by_cases h3 : i + 5 ≤ n ∧ literalReads m db (do' + i) literalBytesFalse = true
      · exfalso
        have hf := h3.2
        have hbeq : (some (MemVal.byte 0x6E) == some (MemVal.byte 0x66) : Bool) = false :=
          scanTokenAux_beq_byte_false (by decide)
        simp [literalBytesFalse, literalReads, hcell, hbeq] at hf
      · exfalso
        exact hne (by rw [if_neg h1, if_neg h2, if_neg h3])

theorem scanTokenAux_literalResult_true_val (m : Mem) (db : Block) (do' : Offset)
    (i n : Nat)
    (hcell : m.cell? db (do' + i) = some (.byte 0x74))
    (hne : literalResult m db do' i n ≠ 0) :
    literalResult m db do' i n = i + 4 := by
  unfold literalResult at hne ⊢
  by_cases h1 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesNull = true
  · exfalso
    have hnull := h1.2
    have hbeq : (some (MemVal.byte 0x74) == some (MemVal.byte 0x6E) : Bool) = false :=
      scanTokenAux_beq_byte_false (by decide)
    simp [literalBytesNull, literalReads, hcell, hbeq] at hnull
  · by_cases h2 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesTrue = true
    · rw [if_neg h1, if_pos h2]
    · by_cases h3 : i + 5 ≤ n ∧ literalReads m db (do' + i) literalBytesFalse = true
      · exfalso
        have hf := h3.2
        have hbeq : (some (MemVal.byte 0x74) == some (MemVal.byte 0x66) : Bool) = false :=
          scanTokenAux_beq_byte_false (by decide)
        simp [literalBytesFalse, literalReads, hcell, hbeq] at hf
      · exfalso
        exact hne (by rw [if_neg h1, if_neg h2, if_neg h3])

theorem scanTokenAux_literalResult_false_val (m : Mem) (db : Block) (do' : Offset)
    (i n : Nat)
    (hcell : m.cell? db (do' + i) = some (.byte 0x66))
    (hne : literalResult m db do' i n ≠ 0) :
    literalResult m db do' i n = i + 5 := by
  unfold literalResult at hne ⊢
  by_cases h1 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesNull = true
  · exfalso
    have hnull := h1.2
    have hbeq : (some (MemVal.byte 0x66) == some (MemVal.byte 0x6E) : Bool) = false :=
      scanTokenAux_beq_byte_false (by decide)
    simp [literalBytesNull, literalReads, hcell, hbeq] at hnull
  · by_cases h2 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesTrue = true
    · exfalso
      have htr := h2.2
      have hbeq : (some (MemVal.byte 0x66) == some (MemVal.byte 0x74) : Bool) = false :=
        scanTokenAux_beq_byte_false (by decide)
      simp [literalBytesTrue, literalReads, hcell, hbeq] at htr
    · by_cases h3 : i + 5 ≤ n ∧ literalReads m db (do' + i) literalBytesFalse = true
      · rw [if_neg h1, if_neg h2, if_pos h3]
      · exfalso
        exact hne (by rw [if_neg h1, if_neg h2, if_neg h3])

theorem scanTokenAux_eval_boundary_end {env : Env} {m : Mem} {b o e nn : Nat}
    (hp : env "p" = some (.ptr b o))
    (hr : env "r" = some (.int (e : Int)))
    (hn : env "n" = some (.int (nn : Int))) (heq : e = nn) :
    evalExpr env m (scanTokenAux_boundary (.var "p" (.ptr .u8))) = .ok (.int 1) := by
  have heq' := scanTokenAux_eval_eq_u64 (env := env) (m := m) hr hn
  have h1 : evalExpr env m (.cmp .eq (.var "r" .u64) (.var "n" .u64)) =
      .ok (.int 1) := by rw [heq', if_pos heq]
  unfold scanTokenAux_boundary
  exact scanTokenAux_eval_orElse_one h1

theorem scanTokenAux_allScalar_null : AllScalar literalBytesNull := by
  intro c hc
  simp only [literalBytesNull, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> decide

theorem scanTokenAux_allScalar_true : AllScalar literalBytesTrue := by
  intro c hc
  simp only [literalBytesTrue, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> decide

theorem scanTokenAux_allScalar_false : AllScalar literalBytesFalse := by
  intro c hc
  simp only [literalBytesFalse, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

theorem scanTokenAux_val_mul_zero (y : Int) :
    Val.arith .u64 .mul (.int 0) (.int y) = .ok (.int 0) := by
  simp [Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth, Ty.interpret, Val.normalize]

/-- The cursor byte load, stated over the environment after `r` has been set. -/
theorem scanTokenAux_eval_byte_of_get_update {b o i n : Nat} {bs : Json.Bytes} {m : Mem}
    {c : UInt8} (j : Nat)
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m) (hget : bs.get? i = some c) :
    evalExpr ((scanTokenAux_env0 b o i n).update "r" (.int (j : Int))) m
      (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) = .ok (.int (c.toNat : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hcell : m.cell? b (o + i) = some (.byte c) :=
    scanTokenAux_bytes_get? hbytes (by omega) hget
  obtain ⟨blk, hblk, hlt⟩ := scanTokenAux_cell_block hcell
  exact scanTokenAux_byte_eval (scanTokenAux_env0_update2_p b o i n j)
    (scanTokenAux_env0_update2_i b o i n j) hi64 ⟨blk, hblk, hlt⟩ hcell

/-- The literal branch's own test `i < n && (p[i] == 'n' || p[i] == 't' || p[i] == 'f')`
holds exactly when the cursor's byte is one of the three keyword starts. -/
theorem scanTokenAux_literalCond {b o i n : Nat} {bs : Json.Bytes} {m : Mem} {c : UInt8}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some c)
    (hlit : c.toNat = 110 ∨ c.toNat = 116 ∨ c.toNat = 102) :
    evalCond (scanTokenAux_env0 b o i n) m (scanTokenAux_cnd scanTokenAux_i7) = .ok true := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hIn := scanTokenAux_eval_inB_true (m := m) (scanTokenAux_env0_i b o i n)
    (scanTokenAux_env0_n b o i n) hi64 hn64 hi
  have hbE := scanTokenAux_eval_byte_of_get hi hlen h8 hbytes hget
  have e110 := scanTokenAux_eval_eq_byte (env := scanTokenAux_env0 b o i n) (m := m) (k := 110) hbE
  have e116 := scanTokenAux_eval_eq_byte (env := scanTokenAux_env0 b o i n) (m := m) (k := 116) hbE
  have e102 := scanTokenAux_eval_eq_byte (env := scanTokenAux_env0 b o i n) (m := m) (k := 102) hbE
  have hinner : evalExpr (scanTokenAux_env0 b o i n) m
      (.orElse (.orElse
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) (.const (.int 110) .u8))
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) (.const (.int 116) .u8)))
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) (.const (.int 102) .u8)))
      = .ok (.int 1) := by
    rcases hlit with h | h | h
    · have h1 : evalExpr (scanTokenAux_env0 b o i n) m
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 110) .u8)) = .ok (.int 1) := by
        simpa [h] using e110
      exact scanTokenAux_eval_orElse_one (scanTokenAux_eval_orElse_one h1)
    · have h0 : evalExpr (scanTokenAux_env0 b o i n) m
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 110) .u8)) = .ok (.int 0) := by
        simpa [h] using e110
      have h1 : evalExpr (scanTokenAux_env0 b o i n) m
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 116) .u8)) = .ok (.int 1) := by
        simpa [h] using e116
      exact scanTokenAux_eval_orElse_one (scanTokenAux_eval_orElse_zero_one h0 h1)
    · have h0 : evalExpr (scanTokenAux_env0 b o i n) m
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 110) .u8)) = .ok (.int 0) := by
        simpa [h] using e110
      have h0' : evalExpr (scanTokenAux_env0 b o i n) m
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 116) .u8)) = .ok (.int 0) := by
        simpa [h] using e116
      have h1 : evalExpr (scanTokenAux_env0 b o i n) m
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 102) .u8)) = .ok (.int 1) := by
        simpa [h] using e102
      exact scanTokenAux_eval_orElse_zero_one (scanTokenAux_eval_orElse_zero_zero h0 h0') h1
  exact scanTokenAux_evalCond_true_of_one (scanTokenAux_eval_andThen_one hIn hinner)

/-- The value the literal arm's taken branch assigns: the keyword end shifted by
four, six plus the finish tag derived from the start byte. -/
theorem scanTokenAux_literalThenVal {env : Env} {m : Mem} {b o i e : Nat} {c : UInt8}
    (hr : env "r" = some (.int (e : Int)))
    (hbE : evalExpr env m (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) =
      .ok (.int (c.toNat : Int)))
    (hlit : c.toNat = 110 ∨ c.toNat = 116 ∨ c.toNat = 102)
    (he : e * 16 + 8 < 2 ^ 64) :
    evalExpr env m
      (.arith .add
        (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64)
          (.const (.int 6) .u64) .u64)
        (.arith .mul
          (.cmp .ne (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 110) .u8))
          (.arith .add (.const (.int 1) .u64)
            (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 102) .u8)) .u64) .u64) .u64) =
      .ok (.int ((e * 16 + 6 +
        (if c.toNat = 110 then 0 else if c.toNat = 102 then 2 else 1) : Nat) : Int)) := by
  have hmul16 : evalExpr env m (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64) =
      .ok (.int (e * 16 : Nat)) :=
    scanTokenAux_eval_mul_u64 (w := (e * 16 : Nat)) (scanTokenAux_eval_var hr)
      (by simp [evalExpr]) (scanTokenAux_val_mul_nat e 16 (by omega) (by decide) (by omega))
  have hadd6 : evalExpr env m
      (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64)
        (.const (.int 6) .u64) .u64) = .ok (.int (e * 16 + 6 : Nat)) :=
    scanTokenAux_eval_add_u64 (w := (e * 16 + 6 : Nat)) hmul16 (by simp [evalExpr])
      (scanTokenAux_val_add_nat (e * 16) 6 (by omega) (by decide) (by omega))
  have hne := scanTokenAux_eval_ne_byte (env := env) (m := m) (k := 110) hbE
  have heq := scanTokenAux_eval_eq_byte (env := env) (m := m) (k := 102) hbE
  rcases hlit with h | h | h
  · have hne0 : evalExpr env m
        (.cmp .ne (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 110) .u8)) = .ok (.int 0) := by
      simpa [h] using hne
    have heq0 : evalExpr env m
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 102) .u8)) = .ok (.int 0) := by
      simpa [h] using heq
    have h1 : evalExpr env m
        (.arith .add (.const (.int 1) .u64)
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 102) .u8)) .u64) = .ok (.int 1) := by
      simpa using (scanTokenAux_eval_add_u64 (w := (1 : Int)) (by simp [evalExpr]) heq0
        (scanTokenAux_val_add_nat 1 0 (by decide) (by decide) (by decide)))
    have hmul0 : evalExpr env m
        (.arith .mul
          (.cmp .ne (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 110) .u8))
          (.arith .add (.const (.int 1) .u64)
            (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 102) .u8)) .u64) .u64) = .ok (.int 0) :=
      scanTokenAux_eval_mul_u64 (w := (0 : Int)) hne0 h1 (scanTokenAux_val_mul_zero 1)
    have hfin := scanTokenAux_eval_add_u64 (w := (e * 16 + 6 + 0 : Nat)) hadd6 hmul0
      (scanTokenAux_val_add_nat (e * 16 + 6) 0 (by omega) (by decide) (by omega))
    simpa [h] using hfin
  · have hne1 : evalExpr env m
        (.cmp .ne (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 110) .u8)) = .ok (.int 1) := by
      simpa [h] using hne
    have heq0 : evalExpr env m
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 102) .u8)) = .ok (.int 0) := by
      simpa [h] using heq
    have h1 : evalExpr env m
        (.arith .add (.const (.int 1) .u64)
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 102) .u8)) .u64) = .ok (.int 1) := by
      simpa using (scanTokenAux_eval_add_u64 (w := (1 : Int)) (by simp [evalExpr]) heq0
        (scanTokenAux_val_add_nat 1 0 (by decide) (by decide) (by decide)))
    have hmul1 : evalExpr env m
        (.arith .mul
          (.cmp .ne (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 110) .u8))
          (.arith .add (.const (.int 1) .u64)
            (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 102) .u8)) .u64) .u64) = .ok (.int 1) :=
      scanTokenAux_eval_mul_u64 (w := (1 : Int)) hne1 h1
        (scanTokenAux_val_mul_nat 1 1 (by decide) (by decide) (by decide))
    have hfin := scanTokenAux_eval_add_u64 (w := (e * 16 + 6 + 1 : Nat)) hadd6 hmul1
      (scanTokenAux_val_add_nat (e * 16 + 6) 1 (by omega) (by decide) (by omega))
    simpa [h] using hfin
  · have hne1 : evalExpr env m
        (.cmp .ne (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 110) .u8)) = .ok (.int 1) := by
      simpa [h] using hne
    have heq1 : evalExpr env m
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 102) .u8)) = .ok (.int 1) := by
      simpa [h] using heq
    have h2 : evalExpr env m
        (.arith .add (.const (.int 1) .u64)
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 102) .u8)) .u64) = .ok (.int 2) := by
      simpa using (scanTokenAux_eval_add_u64 (w := (2 : Int)) (by simp [evalExpr]) heq1
        (scanTokenAux_val_add_nat 1 1 (by decide) (by decide) (by decide)))
    have hmul2 : evalExpr env m
        (.arith .mul
          (.cmp .ne (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 110) .u8))
          (.arith .add (.const (.int 1) .u64)
            (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 102) .u8)) .u64) .u64) = .ok (.int 2) :=
      scanTokenAux_eval_mul_u64 (w := (2 : Int)) hne1 h2
        (scanTokenAux_val_mul_nat 1 2 (by decide) (by decide) (by decide))
    have hfin := scanTokenAux_eval_add_u64 (w := (e * 16 + 6 + 2 : Nat)) hadd6 hmul2
      (scanTokenAux_val_add_nat (e * 16 + 6) 2 (by omega) (by decide) (by omega))
    simpa [h] using hfin

/-- The literal tail taken with a refused keyword returns zero. -/
theorem scanTokenAux_literal_zero_halts {b o i n : Nat} {bs : Json.Bytes} {m : Mem}
    (hword : scanTokenWord bs i = 0) :
    HaltsTo ⟨((scanTokenAux_env0 b o i n).update "r" (.int 0)), m,
        (.ite (.andThen (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64))
            (scanTokenAux_boundary (.var "p" (.ptr .u8))))
          (.assign (.local "r") (.arith .add
            (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64)
              (.const (.int 6) .u64) .u64)
            (.arith .mul
              (.cmp .ne (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
                (.const (.int 110) .u8))
              (.arith .add (.const (.int 1) .u64)
                (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
                  (.const (.int 102) .u8)) .u64) .u64) .u64))
          (.assign (.local "r") (.const (.int 0) .u64))), .seq scanTokenAux_retStmt .stop⟩
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  have hne0 : evalExpr ((scanTokenAux_env0 b o i n).update "r" (.int 0)) m
      (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64)) = .ok (.int 0) :=
    scanTokenAux_eval_eq_u64_zero (by simp [Env.update]) rfl
  have hcondTail : evalCond ((scanTokenAux_env0 b o i n).update "r" (.int 0)) m
      (.andThen (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64))
        (scanTokenAux_boundary (.var "p" (.ptr .u8)))) = .ok false :=
    scanTokenAux_evalCond_false_of_zero (scanTokenAux_eval_andThen_zero hne0)
  rw [hword]
  simpa using (HaltsTo.step (Step.iteFalse hcondTail)
    (scanTokenAux_assign_zero_halts ((scanTokenAux_env0 b o i n).update "r" (.int 0)) m))

/-- A literal keyword whose bounded end is nonzero: the tail takes the shifted
kind-tag branch and returns the packed word. -/
theorem scanTokenAux_literal_hit {b o i n : Nat} {bs : Json.Bytes} {m : Mem} {c : UInt8}
    {e : Nat} {lit : Json.Bytes}
    (hi : i < bs.length) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hget : bs.get? i = some c)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hscalar : AllScalar lit)
    (hres : e = i + lit.length) (hspan : i + lit.length ≤ n)
    (hreads : literalReads m b (o + i) lit = true)
    (hwordSome : runOf bs i = lit → scanTokenWord bs i = e * 16 + 6 +
        (if c.toNat = 110 then 0 else if c.toNat = 102 then 2 else 1))
    (hwordNone : runOf bs i ≠ lit → scanTokenWord bs i = 0)
    (hval : evalExpr ((scanTokenAux_env0 b o i n).update "r" (.int (e : Int))) m
      (.arith .add
        (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64)
          (.const (.int 6) .u64) .u64)
        (.arith .mul
          (.cmp .ne (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 110) .u8))
          (.arith .add (.const (.int 1) .u64)
            (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 102) .u8)) .u64) .u64) .u64) =
      .ok (.int ((e * 16 + 6 +
        (if c.toNat = 110 then 0 else if c.toNat = 102 then 2 else 1) : Nat) : Int)))
    (he0 : e ≠ 0) :
    HaltsTo ⟨((scanTokenAux_env0 b o i n).update "r" (.int (e : Int))), m,
        (.ite (.andThen (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64))
            (scanTokenAux_boundary (.var "p" (.ptr .u8))))
          (.assign (.local "r") (.arith .add
            (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64)
              (.const (.int 6) .u64) .u64)
            (.arith .mul
              (.cmp .ne (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
                (.const (.int 110) .u8))
              (.arith .add (.const (.int 1) .u64)
                (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
                  (.const (.int 102) .u8)) .u64) .u64) .u64))
          (.assign (.local "r") (.const (.int 0) .u64))), .seq scanTokenAux_retStmt .stop⟩
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  have hgetlit : ∀ k, k < lit.length → bs.get? (i + k) = lit.get? k :=
    scanTokenAux_literal_get_of_reads hbytes hreads (by omega)
  have htakeEq : (bs.drop i).take lit.length = lit :=
    scanTokenAux_take_drop_eq lit (by omega) hgetlit
  by_cases hen : e = n
  · have hbndE := scanTokenAux_eval_boundary_end
      (env := (scanTokenAux_env0 b o i n).update "r" (.int (e : Int))) (m := m)
      (scanTokenAux_env0_update2_p b o i n e) (scanTokenAux_env0_update2_r b o i n e)
      (scanTokenAux_env0_update2_n b o i n e) hen
    have hne := scanTokenAux_eval_ne_u64 (m := m) (scanTokenAux_env0_update2_r b o i n e) he0
    have hcondTail : evalCond ((scanTokenAux_env0 b o i n).update "r" (.int (e : Int))) m
        (.andThen (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64))
          (scanTokenAux_boundary (.var "p" (.ptr .u8)))) = .ok true :=
      scanTokenAux_evalCond_true_of_one (scanTokenAux_eval_andThen_one hne hbndE)
    have hbndLit : i + lit.length = bs.length ∨
        ∃ d : UInt8, bs.get? (i + lit.length) = some d ∧ isScalarByte d = false := by
      left; omega
    have hscalarEnd : scalarEnd bs i = i + lit.length :=
      scanTokenAux_scalarEnd_eq_of_lit_boundary (len := lit.length) rfl (by omega) hgetlit hscalar hbndLit
    have hrun : runOf bs i = lit := by
      unfold runOf
      rw [hscalarEnd, Nat.add_sub_cancel_left]
      exact htakeEq
    have hword := hwordSome hrun
    refine HaltsTo.step (Step.iteTrue hcondTail)
      (scanTokenAux_assign_halts _ m _ (scanTokenWord bs i) ?_)
    rw [hword]
    exact hval
  · have hlt : e < n := by omega
    have hbl : e < bs.length := by omega
    have hcellE : m.cell? b (o + e) = some (.byte (bs.get ⟨e, hbl⟩)) := hbytes e hbl
    obtain ⟨blkE, hblkE, hsizeE⟩ := scanTokenAux_cell_block hcellE
    have hbE_r := scanTokenAux_byteR_eval (scanTokenAux_env0_update2_p b o i n e)
      (scanTokenAux_env0_update2_r b o i n e) (by omega) ⟨blkE, hblkE, hsizeE⟩ hcellE
    have hbndv := scanTokenAux_eval_boundary (env := (scanTokenAux_env0 b o i n).update "r" (.int (e : Int)))
      (scanTokenAux_env0_update2_p b o i n e) (scanTokenAux_env0_update2_r b o i n e)
      (scanTokenAux_env0_update2_n b o i n e) hbE_r
    have hne := scanTokenAux_eval_ne_u64 (m := m) (scanTokenAux_env0_update2_r b o i n e) he0
    by_cases hany : scanTokenAux_nonScalar.any
        (fun k => decide ((bs.get ⟨e, hbl⟩).toNat = k)) = true
    · have hbnd1 : evalExpr ((scanTokenAux_env0 b o i n).update "r" (.int (e : Int))) m
          (scanTokenAux_boundary (.var "p" (.ptr .u8))) = .ok (.int 1) := by
        rw [hbndv, if_pos (Or.inr hany)]
      have hcondTail : evalCond ((scanTokenAux_env0 b o i n).update "r" (.int (e : Int))) m
          (.andThen (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64))
            (scanTokenAux_boundary (.var "p" (.ptr .u8)))) = .ok true :=
        scanTokenAux_evalCond_true_of_one (scanTokenAux_eval_andThen_one hne hbnd1)
      have hbndLit : i + lit.length = bs.length ∨
          ∃ d : UInt8, bs.get? (i + lit.length) = some d ∧ isScalarByte d = false := by
        right
        refine ⟨bs.get ⟨e, hbl⟩, ?_, scanTokenAux_scalar_false_of_any hany⟩
        rw [show i + lit.length = e by omega]
        exact scanTokenAux_getElem?_get hbl
      have hscalarEnd : scalarEnd bs i = i + lit.length :=
        scanTokenAux_scalarEnd_eq_of_lit_boundary (len := lit.length) rfl (by omega) hgetlit hscalar hbndLit
      have hrun : runOf bs i = lit := by
        unfold runOf
        rw [hscalarEnd, Nat.add_sub_cancel_left]
        exact htakeEq
      have hword := hwordSome hrun
      refine HaltsTo.step (Step.iteTrue hcondTail)
        (scanTokenAux_assign_halts _ m _ (scanTokenWord bs i) ?_)
      rw [hword]
      exact hval
    · have hanyF : scanTokenAux_nonScalar.any
          (fun k => decide ((bs.get ⟨e, hbl⟩).toNat = k)) = false := by
        cases hb : scanTokenAux_nonScalar.any
            (fun k => decide ((bs.get ⟨e, hbl⟩).toNat = k)) with
        | false => rfl
        | true => exact absurd hb hany
      have hbnd0 : evalExpr ((scanTokenAux_env0 b o i n).update "r" (.int (e : Int))) m
          (scanTokenAux_boundary (.var "p" (.ptr .u8))) = .ok (.int 0) := by
        rw [hbndv, if_neg (by
          rintro (h | h)
          · exact hen h
          · exact hany h)]
      have hcondTail : evalCond ((scanTokenAux_env0 b o i n).update "r" (.int (e : Int))) m
          (.andThen (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64))
            (scanTokenAux_boundary (.var "p" (.ptr .u8)))) = .ok false :=
        scanTokenAux_evalCond_false_of_zero (scanTokenAux_eval_andThen_one_zero hne hbnd0)
      have hrunne : runOf bs i ≠ lit := by
        intro hrun
        have hl := runOf_length bs i
        rw [hrun] at hl
        have hile : i ≤ scalarEnd bs i := by unfold scalarEnd; omega
        have hsc : scalarEnd bs i = e := by omega
        have hsc_e : isScalarByte (bs.get ⟨e, hbl⟩) = true :=
          scanTokenAux_any_nonScalar_false hanyF
        have hpreS : ∀ k, k < e - i →
            ∃ d : UInt8, bs.get? (i + k) = some d ∧ isScalarByte d = true := by
          intro k hk
          have hklen : k < lit.length := by omega
          refine ⟨lit.get ⟨k, hklen⟩, ?_, hscalar _ (List.getElem_mem hklen)⟩
          rw [hgetlit k hklen]
          simp only [List.get?]
          exact List.getElem?_eq_getElem hklen
        have hgt := scanTokenAux_scalarEnd_gt_of_prefix (scanTokenAux_getElem?_get hbl) hsc_e
          (by omega) hpreS
        omega
      have hword := hwordNone hrunne
      refine HaltsTo.step (Step.iteFalse hcondTail) ?_
      rw [hword]
      exact scanTokenAux_assign_zero_halts _ m

/-- A refused keyword at the cursor returns zero: no keyword run starts there. -/
theorem scanTokenAux_word_zero_of_literal {m : Mem} {b : Block} {o : Offset}
    {bs : Json.Bytes} {i n : Nat} {c : UInt8}
    (hi : i < bs.length) (hlen : n = bs.length)
    (hget : bs.get? i = some c) (hcell : m.cell? b (o + i) = some (.byte c))
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hlit : c.toNat = 110 ∨ c.toNat = 116 ∨ c.toNat = 102)
    (hzero : literalResult m b o i n = 0) :
    scanTokenWord bs i = 0 := by
  have hspanOf : ∀ {lit : Json.Bytes}, runOf bs i = lit → i + lit.length ≤ n := by
    intro lit hrun
    have hl := runOf_length bs i
    rw [hrun] at hl
    have hile : i ≤ scalarEnd bs i := by unfold scalarEnd; omega
    have h2 := scalarEnd_le_length (bs := bs) (i := i) (by omega)
    omega
  rcases hlit with h | h | h
  · have hc : c = 0x6E := UInt8.toNat_inj.mp (by rw [h]; decide)
    have hrunne : runOf bs i ≠ literalBytesNull := by
      intro hrun
      have hspan : i + 4 ≤ n := by
        have h1 := hspanOf hrun
        have hl4 : literalBytesNull.length = 4 := by simp [literalBytesNull]
        omega
      exact scanTokenAux_literalResult_null_zero m b o i n hzero
        ⟨hspan, scanTokenAux_literalReads_of_runOf hbytes hi hrun⟩
    exact scanTokenAux_word_none (scanTokenAux_tokenAt_null_none hget hc hrunne)
  · have hc : c = 0x74 := UInt8.toNat_inj.mp (by rw [h]; decide)
    have hcellT : m.cell? b (o + i) = some (.byte 0x74) := by simpa [hc] using hcell
    have hrunne : runOf bs i ≠ literalBytesTrue := by
      intro hrun
      have hspan : i + 4 ≤ n := by
        have h1 := hspanOf hrun
        have hl4 : literalBytesTrue.length = 4 := by simp [literalBytesTrue]
        omega
      exact scanTokenAux_literalResult_true_zero m b o i n hcellT hzero
        ⟨hspan, scanTokenAux_literalReads_of_runOf hbytes hi hrun⟩
    exact scanTokenAux_word_none (scanTokenAux_tokenAt_true_none hget hc hrunne)
  · have hc : c = 0x66 := UInt8.toNat_inj.mp (by rw [h]; decide)
    have hcellF : m.cell? b (o + i) = some (.byte 0x66) := by simpa [hc] using hcell
    have hrunne : runOf bs i ≠ literalBytesFalse := by
      intro hrun
      have hspan : i + 5 ≤ n := by
        have h1 := hspanOf hrun
        have hl5 : literalBytesFalse.length = 5 := by simp [literalBytesFalse]
        omega
      exact scanTokenAux_literalResult_false_zero m b o i n hcellF hzero
        ⟨hspan, scanTokenAux_literalReads_of_runOf hbytes hi hrun⟩
    exact scanTokenAux_word_none (scanTokenAux_tokenAt_false_none hget hc hrunne)

/-- The literal arm of the recogniser: a keyword start reaches the literal helper
and the packed word comes back through the shifted tag. -/
theorem scanTokenAux_arm_literal {b o i n : Nat} {bs : Json.Bytes} {m : Mem} {c : UInt8}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some c)
    (hlit : c.toNat = 110 ∨ c.toNat = 116 ∨ c.toNat = 102) :
    HaltsTo ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_ites, .seq scanTokenAux_retStmt .stop⟩
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hIn := scanTokenAux_eval_inB_true (m := m) (scanTokenAux_env0_i b o i n)
    (scanTokenAux_env0_n b o i n) hi64 hn64 hi
  have hbE := scanTokenAux_eval_byte_of_get hi hlen h8 hbytes hget
  have hf (bv : Nat) (hbv : c.toNat ≠ bv) :
      evalCond (scanTokenAux_env0 b o i n) m
        (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int (bv : Int)) .u8))) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    have h := scanTokenAux_eval_eq_byte (k := bv) hbE
    rw [if_neg hbv] at h
    simpa using h
  have hcond7 := scanTokenAux_literalCond hi hlen h8 hbytes hget hlit
  have hskip := scanTokenAux_skip7 (scanTokenAux_env0 b o i n) m (.seq scanTokenAux_retStmt .stop)
    (hf 91 (by rcases hlit with h | h | h <;> omega))
    (hf 93 (by rcases hlit with h | h | h <;> omega))
    (hf 123 (by rcases hlit with h | h | h <;> omega))
    (hf 125 (by rcases hlit with h | h | h <;> omega))
    (hf 44 (by rcases hlit with h | h | h <;> omega))
    (hf 58 (by rcases hlit with h | h | h <;> omega))
    (hf 34 (by rcases hlit with h | h | h <;> omega))
  have hite : Step ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_i7,
      .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨scanTokenAux_env0 b o i n, m,
        .seq (.extern literalKernel
          [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "r"))
          (.ite (.andThen (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64))
              (scanTokenAux_boundary (.var "p" (.ptr .u8))))
            (.assign (.local "r") (.arith .add
              (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64)
                (.const (.int 6) .u64) .u64)
              (.arith .mul
                (.cmp .ne (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
                  (.const (.int 110) .u8))
                (.arith .add (.const (.int 1) .u64)
                  (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
                    (.const (.int 102) .u8)) .u64) .u64) .u64))
            (.assign (.local "r") (.const (.int 0) .u64))),
        .seq scanTokenAux_retStmt .stop⟩) := Step.iteTrue hcond7
  have hseq : Step ⟨scanTokenAux_env0 b o i n, m,
        .seq (.extern literalKernel
          [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "r"))
          (.ite (.andThen (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64))
              (scanTokenAux_boundary (.var "p" (.ptr .u8))))
            (.assign (.local "r") (.arith .add
              (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64)
                (.const (.int 6) .u64) .u64)
              (.arith .mul
                (.cmp .ne (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
                  (.const (.int 110) .u8))
                (.arith .add (.const (.int 1) .u64)
                  (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
                    (.const (.int 102) .u8)) .u64) .u64) .u64))
            (.assign (.local "r") (.const (.int 0) .u64))),
        .seq scanTokenAux_retStmt .stop⟩
      (.step ⟨scanTokenAux_env0 b o i n, m,
        .extern literalKernel [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "r"),
        .seq (.ite (.andThen (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64))
              (scanTokenAux_boundary (.var "p" (.ptr .u8))))
            (.assign (.local "r") (.arith .add
              (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64)
                (.const (.int 6) .u64) .u64)
              (.arith .mul
                (.cmp .ne (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
                  (.const (.int 110) .u8))
                (.arith .add (.const (.int 1) .u64)
                  (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
                    (.const (.int 102) .u8)) .u64) .u64) .u64))
            (.assign (.local "r") (.const (.int 0) .u64)))
          (.seq scanTokenAux_retStmt .stop)⟩) := Step.seq
  have hargs := scanTokenAux_eval_args (m := m) (scanTokenAux_env0_p b o i n)
    (scanTokenAux_env0_i b o i n) (scanTokenAux_env0_n b o i n)
  have hpre : literalPre [.ptr b o, .int (i : Int), .int (n : Int)] m := by
    refine ⟨b, o, i, n, rfl, by omega, by omega, by omega, ?_, ?_⟩
    · simpa [hlen] using scanTokenAux_bytes_inBounds (m := m) hbytes (by omega)
    · intro k hk
      exact ⟨bs.get ⟨k, by omega⟩, hbytes k (by omega)⟩
  obtain ⟨v, m', hpost, hstepExt⟩ :=
    scanTokenAux_literal_extern (k := .seq
      (.ite (.andThen (.cmp .ne (.var "r" .u64) (.const (.int 0) .u64))
          (scanTokenAux_boundary (.var "p" (.ptr .u8))))
        (.assign (.local "r") (.arith .add
          (.arith .add (.arith .mul (.var "r" .u64) (.const (.int 16) .u64) .u64)
            (.const (.int 6) .u64) .u64)
          (.arith .mul
            (.cmp .ne (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 110) .u8))
            (.arith .add (.const (.int 1) .u64)
              (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
                (.const (.int 102) .u8)) .u64) .u64) .u64))
        (.assign (.local "r") (.const (.int 0) .u64)))
      (.seq scanTokenAux_retStmt .stop)) hargs hpre
  obtain ⟨hv, hm'⟩ := scanTokenAux_literalPost_drop hpost
  subst m'
  let e : Nat := literalResult m b o i n
  have he : e = literalResult m b o i n := rfl
  rw [← he] at hv
  have hbl : i < bs.length := by omega
  have hcellHead : m.cell? b (o + i) = some (.byte c) :=
    scanTokenAux_bytes_get? hbytes hbl hget
  by_cases he0 : e = 0
  · have hzero : literalResult m b o i n = 0 := by rw [← he]; exact he0
    rw [he0] at hv
    subst hv
    have hword := scanTokenAux_word_zero_of_literal hbl hlen hget hcellHead hbytes hlit hzero
    exact Steps.sound hskip (HaltsTo.step hite (HaltsTo.step hseq
      (HaltsTo.step hstepExt
        (scanTokenAux_literal_zero_halts (b := b) (o := o) (i := i) (n := n) (m := m) hword))))
  · subst hv
    have hbEe := scanTokenAux_eval_byte_of_get_update e hi hlen h8 hbytes hget
    rcases hlit with h | h | h
    · have hc : c = 0x6E := UInt8.toNat_inj.mp (by rw [h]; decide)
      have hcell' : m.cell? b (o + i) = some (.byte 0x6E) := by simpa [hc] using hcellHead
      have hget' : bs.get? i = some 0x6E := by simpa [hc] using hget
      have hres : e = i + 4 := by
        rw [he]
        exact scanTokenAux_literalResult_null_val m b o i n hcell'
          (by rw [← he]; exact he0)
      obtain ⟨hspan, hreads⟩ := scanTokenAux_literalResult_null_reads m b o i n
        (by rw [← he]; exact hres) hcell'
      have hval := scanTokenAux_literalThenVal
        (env := (scanTokenAux_env0 b o i n).update "r" (.int (e : Int)))
        (m := m) (b := b) (o := o) (i := i) (e := e) (c := c)
        (scanTokenAux_env0_update2_r b o i n e) hbEe (Or.inl h) (by omega)
      have hwordSome : runOf bs i = literalBytesNull →
          scanTokenWord bs i = e * 16 + 6 +
            (if c.toNat = 110 then 0 else if c.toNat = 102 then 2 else 1) := by
        intro hrun
        have hl := runOf_length bs i
        rw [hrun] at hl
        have hl4 : literalBytesNull.length = 4 := by simp [literalBytesNull]
        have hile : i ≤ scalarEnd bs i := by unfold scalarEnd; omega
        have hsc : scalarEnd bs i = e := by omega
        rw [scanTokenAux_word_null (scanTokenAux_tokenAt_null hget' rfl hrun), hsc]
        have hif : (if c.toNat = 110 then 0 else if c.toNat = 102 then 2 else 1) = 0 := by
          simp [h]
        rw [hif]
      have hwordNone : runOf bs i ≠ literalBytesNull → scanTokenWord bs i = 0 :=
        fun hrun => scanTokenAux_word_none (scanTokenAux_tokenAt_null_none hget' rfl hrun)
      exact Steps.sound hskip (HaltsTo.step hite (HaltsTo.step hseq
        (HaltsTo.step hstepExt
          (scanTokenAux_literal_hit hbl hlen h8 hget hbytes scanTokenAux_allScalar_null
            hres hspan hreads hwordSome hwordNone hval he0))))
    · have hc : c = 0x74 := UInt8.toNat_inj.mp (by rw [h]; decide)
      have hcell' : m.cell? b (o + i) = some (.byte 0x74) := by simpa [hc] using hcellHead
      have hget' : bs.get? i = some 0x74 := by simpa [hc] using hget
      have hres : e = i + 4 := by
        rw [he]
        exact scanTokenAux_literalResult_true_val m b o i n hcell'
          (by rw [← he]; exact he0)
      obtain ⟨hspan, hreads⟩ := scanTokenAux_literalResult_true_reads m b o i n
        hcell' (by rw [← he]; exact hres)
      have hval := scanTokenAux_literalThenVal
        (env := (scanTokenAux_env0 b o i n).update "r" (.int (e : Int)))
        (m := m) (b := b) (o := o) (i := i) (e := e) (c := c)
        (scanTokenAux_env0_update2_r b o i n e) hbEe (Or.inr (Or.inl h)) (by omega)
      have hwordSome : runOf bs i = literalBytesTrue →
          scanTokenWord bs i = e * 16 + 6 +
            (if c.toNat = 110 then 0 else if c.toNat = 102 then 2 else 1) := by
        intro hrun
        have hl := runOf_length bs i
        rw [hrun] at hl
        have hl4 : literalBytesTrue.length = 4 := by simp [literalBytesTrue]
        have hile : i ≤ scalarEnd bs i := by unfold scalarEnd; omega
        have hsc : scalarEnd bs i = e := by omega
        rw [scanTokenAux_word_true (scanTokenAux_tokenAt_true hget' rfl hrun), hsc]
        have hif : (if c.toNat = 110 then 0 else if c.toNat = 102 then 2 else 1) = 1 := by
          simp [h]
        rw [hif]
      have hwordNone : runOf bs i ≠ literalBytesTrue → scanTokenWord bs i = 0 :=
        fun hrun => scanTokenAux_word_none (scanTokenAux_tokenAt_true_none hget' rfl hrun)
      exact Steps.sound hskip (HaltsTo.step hite (HaltsTo.step hseq
        (HaltsTo.step hstepExt
          (scanTokenAux_literal_hit hbl hlen h8 hget hbytes scanTokenAux_allScalar_true
            hres hspan hreads hwordSome hwordNone hval he0))))
    · have hc : c = 0x66 := UInt8.toNat_inj.mp (by rw [h]; decide)
      have hcell' : m.cell? b (o + i) = some (.byte 0x66) := by simpa [hc] using hcellHead
      have hget' : bs.get? i = some 0x66 := by simpa [hc] using hget
      have hres : e = i + 5 := by
        rw [he]
        exact scanTokenAux_literalResult_false_val m b o i n hcell'
          (by rw [← he]; exact he0)
      obtain ⟨hspan, hreads⟩ := scanTokenAux_literalResult_false_reads m b o i n
        hcell' (by rw [← he]; exact hres)
      have hval := scanTokenAux_literalThenVal
        (env := (scanTokenAux_env0 b o i n).update "r" (.int (e : Int)))
        (m := m) (b := b) (o := o) (i := i) (e := e) (c := c)
        (scanTokenAux_env0_update2_r b o i n e) hbEe (Or.inr (Or.inr h)) (by omega)
      have hwordSome : runOf bs i = literalBytesFalse →
          scanTokenWord bs i = e * 16 + 6 +
            (if c.toNat = 110 then 0 else if c.toNat = 102 then 2 else 1) := by
        intro hrun
        have hl := runOf_length bs i
        rw [hrun] at hl
        have hl5 : literalBytesFalse.length = 5 := by simp [literalBytesFalse]
        have hile : i ≤ scalarEnd bs i := by unfold scalarEnd; omega
        have hsc : scalarEnd bs i = e := by omega
        rw [scanTokenAux_word_false (scanTokenAux_tokenAt_false hget' rfl hrun), hsc]
        have hif : (if c.toNat = 110 then 0 else if c.toNat = 102 then 2 else 1) = 2 := by
          simp [h]
        rw [hif]
      have hwordNone : runOf bs i ≠ literalBytesFalse → scanTokenWord bs i = 0 :=
        fun hrun => scanTokenAux_word_none (scanTokenAux_tokenAt_false_none hget' rfl hrun)
      exact Steps.sound hskip (HaltsTo.step hite (HaltsTo.step hseq
        (HaltsTo.step hstepExt
          (scanTokenAux_literal_hit hbl hlen h8 hget hbytes scanTokenAux_allScalar_false
            hres hspan hreads hwordSome hwordNone hval he0))))

/-- A cursor with no byte left starts no token: every branch is refused. -/
theorem scanTokenAux_arm_none_ge {b o i n : Nat} {bs : Json.Bytes} {m : Mem}
    (hin : ¬ i < n) (hinle : i ≤ n) (h8 : n < 2 ^ 30) (hlen : n = bs.length)
    (hget : bs.get? i = none) :
    HaltsTo ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_ites, .seq scanTokenAux_retStmt .stop⟩
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hIn := scanTokenAux_eval_inB_false (m := m) (scanTokenAux_env0_i b o i n)
    (scanTokenAux_env0_n b o i n) hi64 hn64 hin
  have hf (bv : Nat) : evalCond (scanTokenAux_env0 b o i n) m
      (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int (bv : Int)) .u8))) = .ok false :=
    scanTokenAux_evalCond_false_of_zero (scanTokenAux_eval_andThen_zero hIn)
  have hfL : evalCond (scanTokenAux_env0 b o i n) m
      (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.orElse (.orElse
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) (.const (.int 110) .u8))
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) (.const (.int 116) .u8)))
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 102) .u8)))) = .ok false :=
    scanTokenAux_evalCond_false_of_zero (scanTokenAux_eval_andThen_zero hIn)
  have hfN : evalCond (scanTokenAux_env0 b o i n) m
      (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.orElse (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 45) .u8))
          (.andThen
            (.cmp .le (.const (.int 48) .u8) (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)))
            (.cmp .le (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 57) .u8))))) = .ok false :=
    scanTokenAux_evalCond_false_of_zero (scanTokenAux_eval_andThen_zero hIn)
  have hskip := scanTokenAux_skip9 (scanTokenAux_env0 b o i n) m
    (.seq scanTokenAux_retStmt .stop) (hf 91) (hf 93) (hf 123) (hf 125) (hf 44) (hf 58)
    (hf 34) hfL hfN
  have hword : scanTokenWord bs i = 0 := by
    apply scanTokenAux_word_none
    unfold tokenAt
    rw [hget]
  rw [hword]
  refine Steps.sound hskip ?_
  rw [show scanTokenAux_i9 = .skip from scanTokenAux_i9_eq]
  exact scanTokenAux_skip_halts (scanTokenAux_env0 b o i n) m 0
    (scanTokenAux_env0_r b o i n)

/-- A cursor on a byte that starts no token returns zero and changes nothing. -/
theorem scanTokenAux_arm_none {b o i n : Nat} {bs : Json.Bytes} {m : Mem} {c : UInt8}
    (hi : i < n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hget : bs.get? i = some c)
    (h91 : c.toNat ≠ 91) (h93 : c.toNat ≠ 93) (h123 : c.toNat ≠ 123)
    (h125 : c.toNat ≠ 125) (h44 : c.toNat ≠ 44) (h58 : c.toNat ≠ 58)
    (h34 : c.toNat ≠ 34) (h116 : c.toNat ≠ 116) (h102 : c.toNat ≠ 102)
    (h110 : c.toNat ≠ 110) (h45 : c.toNat ≠ 45)
    (hdig : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) :
    HaltsTo ⟨scanTokenAux_env0 b o i n, m, scanTokenAux_ites, .seq scanTokenAux_retStmt .stop⟩
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hIn := scanTokenAux_eval_inB_true (m := m) (scanTokenAux_env0_i b o i n)
    (scanTokenAux_env0_n b o i n) hi64 hn64 hi
  have hbE := scanTokenAux_eval_byte_of_get hi hlen h8 hbytes hget
  have hf (bv : Nat) (hbv : c.toNat ≠ bv) :
      evalCond (scanTokenAux_env0 b o i n) m
        (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int (bv : Int)) .u8))) = .ok false := by
    apply scanTokenAux_evalCond_false_of_zero
    apply scanTokenAux_eval_andThen_one_zero hIn
    have h := scanTokenAux_eval_eq_byte (k := bv) hbE
    rw [if_neg hbv] at h
    simpa using h
  have hfL : evalCond (scanTokenAux_env0 b o i n) m
      (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.orElse (.orElse
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) (.const (.int 110) .u8))
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) (.const (.int 116) .u8)))
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 102) .u8)))) = .ok false := by
    have h0 : evalExpr (scanTokenAux_env0 b o i n) m
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 110) .u8)) = .ok (.int 0) := by
      have h := scanTokenAux_eval_eq_byte (k := 110) hbE
      rw [if_neg h110] at h
      simpa using h
    have h1 : evalExpr (scanTokenAux_env0 b o i n) m
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 116) .u8)) = .ok (.int 0) := by
      have h := scanTokenAux_eval_eq_byte (k := 116) hbE
      rw [if_neg h116] at h
      simpa using h
    have h2 : evalExpr (scanTokenAux_env0 b o i n) m
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 102) .u8)) = .ok (.int 0) := by
      have h := scanTokenAux_eval_eq_byte (k := 102) hbE
      rw [if_neg h102] at h
      simpa using h
    have hinner : evalExpr (scanTokenAux_env0 b o i n) m
        (.orElse (.orElse
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) (.const (.int 110) .u8))
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)) (.const (.int 116) .u8)))
          (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 102) .u8))) = .ok (.int 0) :=
      scanTokenAux_eval_orElse_zero_zero (scanTokenAux_eval_orElse_zero_zero h0 h1) h2
    exact scanTokenAux_evalCond_false_of_zero (scanTokenAux_eval_andThen_one_zero hIn hinner)
  have hfN : evalCond (scanTokenAux_env0 b o i n) m
      (.andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64))
        (.orElse (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 45) .u8))
          (.andThen
            (.cmp .le (.const (.int 48) .u8) (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)))
            (.cmp .le (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 57) .u8))))) = .ok false := by
    have h0 : evalExpr (scanTokenAux_env0 b o i n) m
        (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
          (.const (.int 45) .u8)) = .ok (.int 0) := by
      have h := scanTokenAux_eval_eq_byte (k := 45) hbE
      rw [if_neg h45] at h
      simpa using h
    have hle1 := scanTokenAux_eval_le_const (i := i) (k := 48) (by decide) hbE
    have hle2 := scanTokenAux_eval_le (i := i) (k := 57) (by decide) hbE
    have hz : evalExpr (scanTokenAux_env0 b o i n) m
        (.andThen
          (.cmp .le (.const (.int 48) .u8) (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)))
          (.cmp .le (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 57) .u8))) = .ok (.int 0) := by
      by_cases h1 : 48 ≤ c.toNat
      · have h2 : ¬ c.toNat ≤ 57 := by omega
        have h0' : evalExpr (scanTokenAux_env0 b o i n) m
            (.cmp .le (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 57) .u8)) = .ok (.int 0) := by
          simpa [h2] using hle2
        have h1' : evalExpr (scanTokenAux_env0 b o i n) m
            (.cmp .le (.const (.int 48) .u8)
              (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))) = .ok (.int 1) := by
          simpa [h1] using hle1
        exact scanTokenAux_eval_andThen_one_zero h1' h0'
      · have h0' : evalExpr (scanTokenAux_env0 b o i n) m
            (.cmp .le (.const (.int 48) .u8)
              (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))) = .ok (.int 0) := by
          simpa [h1] using hle1
        exact scanTokenAux_eval_andThen_zero h0'
    have hinner : evalExpr (scanTokenAux_env0 b o i n) m
        (.orElse (.cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
            (.const (.int 45) .u8))
          (.andThen
            (.cmp .le (.const (.int 48) .u8) (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)))
            (.cmp .le (u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64))
              (.const (.int 57) .u8)))) = .ok (.int 0) :=
      scanTokenAux_eval_orElse_zero_zero h0 hz
    exact scanTokenAux_evalCond_false_of_zero (scanTokenAux_eval_andThen_one_zero hIn hinner)
  have hskip := scanTokenAux_skip9 (scanTokenAux_env0 b o i n) m
    (.seq scanTokenAux_retStmt .stop) (hf 91 h91) (hf 93 h93) (hf 123 h123) (hf 125 h125)
    (hf 44 h44) (hf 58 h58) (hf 34 h34) hfL hfN
  have hword : scanTokenWord bs i = 0 :=
    scanTokenAux_word_none (scanTokenAux_tokenAt_none hget h91 h93 h123 h125 h44 h58 h34
      h116 h102 h110 h45 hdig)
  rw [hword]
  refine Steps.sound hskip ?_
  rw [show scanTokenAux_i9 = .skip from scanTokenAux_i9_eq]
  exact scanTokenAux_skip_halts (scanTokenAux_env0 b o i n) m 0
    (scanTokenAux_env0_r b o i n)

/-- Every admitted `scan_token` call terminates, does not fault and returns the
packed word. -/
theorem scanToken_totalCorrect :
    SatisfiesTotal scanTokenFunc scanTokenContract := by
  intro args m hpre
  obtain ⟨b, o, i, n, bs, hargs, hin, hlen, h8, hbytes⟩ := hpre
  subst hargs
  have hH : HaltsTo (initState scanTokenFunc [.ptr b o, .int (i : Int), .int (n : Int)] m)
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
    refine Steps.sound (scanTokenAux_steps_entry b o i n m) ?_
    by_cases hi : i < n
    · have hbl : i < bs.length := by omega
      let d := bs.get ⟨i, hbl⟩
      have hget : bs.get? i = some d := scanTokenAux_getElem?_get hbl
      by_cases h91 : d.toNat = 91
      · have hd : d = 0x5B := UInt8.toNat_inj.mp (by rw [h91]; decide)
        exact scanTokenAux_arm_openBracket hi hlen h8 hbytes (by simpa [hd] using hget)
      by_cases h93 : d.toNat = 93
      · have hd : d = 0x5D := UInt8.toNat_inj.mp (by rw [h93]; decide)
        exact scanTokenAux_arm_closeBracket hi hlen h8 hbytes (by simpa [hd] using hget)
      by_cases h123 : d.toNat = 123
      · have hd : d = 0x7B := UInt8.toNat_inj.mp (by rw [h123]; decide)
        exact scanTokenAux_arm_openBrace hi hlen h8 hbytes (by simpa [hd] using hget)
      by_cases h125 : d.toNat = 125
      · have hd : d = 0x7D := UInt8.toNat_inj.mp (by rw [h125]; decide)
        exact scanTokenAux_arm_closeBrace hi hlen h8 hbytes (by simpa [hd] using hget)
      by_cases h44 : d.toNat = 44
      · have hd : d = 0x2C := UInt8.toNat_inj.mp (by rw [h44]; decide)
        exact scanTokenAux_arm_comma hi hlen h8 hbytes (by simpa [hd] using hget)
      by_cases h58 : d.toNat = 58
      · have hd : d = 0x3A := UInt8.toNat_inj.mp (by rw [h58]; decide)
        exact scanTokenAux_arm_colon hi hlen h8 hbytes (by simpa [hd] using hget)
      by_cases h34 : d.toNat = 34
      · have hd : d = 0x22 := UInt8.toNat_inj.mp (by rw [h34]; decide)
        exact scanTokenAux_arm_quote hi hlen h8 hbytes (by simpa [hd] using hget)
      by_cases h110 : d.toNat = 110
      · exact scanTokenAux_arm_literal hi hlen h8 hbytes hget (Or.inl h110)
      by_cases h116 : d.toNat = 116
      · exact scanTokenAux_arm_literal hi hlen h8 hbytes hget (Or.inr (Or.inl h116))
      by_cases h102 : d.toNat = 102
      · exact scanTokenAux_arm_literal hi hlen h8 hbytes hget (Or.inr (Or.inr h102))
      by_cases h45 : d.toNat = 45
      · exact scanTokenAux_arm_number hi hlen h8 hbytes hget
          (Or.inr (UInt8.toNat_inj.mp (by rw [h45]; decide)))
      by_cases hdig : 48 ≤ d.toNat ∧ d.toNat ≤ 57
      · exact scanTokenAux_arm_number hi hlen h8 hbytes hget
          (Or.inl (by
            unfold isDigitByte
            rw [decide_eq_true_eq]
            exact hdig))
      · exact scanTokenAux_arm_none hi hlen h8 hbytes hget h91 h93 h123 h125 h44 h58
          h34 h116 h102 h110 h45 hdig
    · have hget : bs.get? i = none := by
        rw [List.get?]
        exact List.getElem?_eq_none (by omega)
      exact scanTokenAux_arm_none_ge hi (by omega) h8 hlen hget
  exact ⟨.int (scanTokenWord bs i), m, hH, b, o, i, n, bs, rfl, hlen, hbytes, rfl, rfl⟩

/-- Two decimal digits at the cursor are the number token ending at offset 2:
`2 * 16 + 9`. -/
example : scanTokenWord [0x31, 0x30] 0 = 41 := by decide

/-- A leading blank at the cursor starts no token and returns the packed zero. -/
example : scanTokenWord [0x20, 0x30] 0 = 0 := by decide

/-- `scan_token` as a verified kernel. -/
noncomputable def scanTokenKernel : VerifiedKernel :=
  Kernel.ofContract scanTokenFunc scanTokenContract scanToken_totalCorrect

/-- A `scan_token` kernel call is legal under the contract's precondition. -/
theorem scanTokenKernel_pre {b o i n : Nat} {bs : Json.Bytes} {m : Mem}
    (hi : i ≤ n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m) :
    scanTokenKernel.kernel.pre [.ptr b o, .int (i : Int), .int (n : Int)] m = true := by
  classical
  have hpre : scanTokenPre [.ptr b o, .int (i : Int), .int (n : Int)] m :=
    ⟨b, o, i, n, bs, rfl, hi, hlen, h8, hbytes⟩
  dsimp only [scanTokenKernel, Kernel.ofContract]
  exact decide_eq_true hpre


/-! ## `grammar_step` -/

/-- The packed transition word of a `(state, tag)` pair, or `0` when the table
refuses. -/
def grammarStepWord (st tag : Nat) : Int :=
  match stepTag st tag with
  | some (a, n, c) => (packTrans a n c : Int)
  | none => 0

/-- The table's precondition: a state code (0--9) and a token tag (0--10). These
are exactly the arguments the C table is defined on — the caller passes
`stk % 16` for the state code and a token's `kindTag` for the tag — and both are
`u64`-canonical at those bounds, so the C comparisons agree with `stepTag`. -/
def grammarStepPre (args : List Val) (m : Mem) : Prop :=
  ∃ st tag : Nat, args = [.int (st : Int), .int (tag : Int)] ∧
    st < 10 ∧ tag < 11

/-- The table's postcondition: the packed word, heap unchanged. -/
def grammarStepPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ st tag : Nat, args = [.int (st : Int), .int (tag : Int)] ∧
    m' = m ∧ v = .int (grammarStepWord st tag)

def grammarStepContract : Contract where
  pre := grammarStepPre
  post := grammarStepPost

/-- `uint64_t grammar_step(uint64_t st, uint64_t tag)`: the ten-state table as
a C function returning `packTrans` of its entry. -/
def grammarStepFunc : Func where
  name := "grammar_step"
  params := [{ name := "st", ty := .u64 }, { name := "tag", ty := .u64 }]
  ret := .u64
  body :=
    .seq (.assign (.local "r") (.const (.int 0) .u64))
      (.seq
        (.ite (.cmp .eq (.var "st" .u64) (.const (.int 0) .u64))
          (.ite (.andThen (.cmp .le (.const (.int 6) .u64) (.var "tag" .u64))
              (.cmp .le (.var "tag" .u64) (.const (.int 10) .u64)))
            (.assign (.local "r") (.arith .add (.const (.int 1) .u64)
              (.arith .mul (.const (.int 4) .u64) (.const (.int 1) .u64) .u64) .u64))
            (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 0) .u64))
              (.assign (.local "r") (.arith .add
                (.arith .add (.const (.int 2) .u64)
                  (.arith .mul (.const (.int 4) .u64) (.const (.int 1) .u64) .u64) .u64)
                (.arith .mul (.const (.int 64) .u64) (.const (.int 2) .u64) .u64) .u64))
              (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 2) .u64))
                (.assign (.local "r") (.arith .add
                  (.arith .add (.const (.int 2) .u64)
                    (.arith .mul (.const (.int 4) .u64) (.const (.int 1) .u64) .u64) .u64)
                  (.arith .mul (.const (.int 64) .u64) (.const (.int 5) .u64) .u64) .u64))
                .skip)))
          (.ite (.cmp .eq (.var "st" .u64) (.const (.int 2) .u64))
            (.ite (.andThen (.cmp .le (.const (.int 6) .u64) (.var "tag" .u64))
                (.cmp .le (.var "tag" .u64) (.const (.int 10) .u64)))
              (.assign (.local "r") (.arith .add (.const (.int 1) .u64)
                (.arith .mul (.const (.int 4) .u64) (.const (.int 4) .u64) .u64) .u64))
              (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 0) .u64))
                (.assign (.local "r") (.arith .add
                  (.arith .add (.const (.int 2) .u64)
                    (.arith .mul (.const (.int 4) .u64) (.const (.int 4) .u64) .u64) .u64)
                  (.arith .mul (.const (.int 64) .u64) (.const (.int 2) .u64) .u64) .u64))
                (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 2) .u64))
                  (.assign (.local "r") (.arith .add
                    (.arith .add (.const (.int 2) .u64)
                      (.arith .mul (.const (.int 4) .u64) (.const (.int 4) .u64) .u64) .u64)
                    (.arith .mul (.const (.int 64) .u64) (.const (.int 5) .u64) .u64) .u64))
                  (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 1) .u64))
                    (.assign (.local "r") (.const (.int 3) .u64)) .skip))))
            (.ite (.cmp .eq (.var "st" .u64) (.const (.int 3) .u64))
              (.ite (.andThen (.cmp .le (.const (.int 6) .u64) (.var "tag" .u64))
                  (.cmp .le (.var "tag" .u64) (.const (.int 10) .u64)))
                (.assign (.local "r") (.arith .add (.const (.int 1) .u64)
                  (.arith .mul (.const (.int 4) .u64) (.const (.int 4) .u64) .u64) .u64))
                (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 0) .u64))
                  (.assign (.local "r") (.arith .add
                    (.arith .add (.const (.int 2) .u64)
                      (.arith .mul (.const (.int 4) .u64) (.const (.int 4) .u64) .u64) .u64)
                    (.arith .mul (.const (.int 64) .u64) (.const (.int 2) .u64) .u64) .u64))
                  (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 2) .u64))
                    (.assign (.local "r") (.arith .add
                      (.arith .add (.const (.int 2) .u64)
                        (.arith .mul (.const (.int 4) .u64) (.const (.int 4) .u64) .u64) .u64)
                      (.arith .mul (.const (.int 64) .u64) (.const (.int 5) .u64) .u64) .u64))
                    .skip)))
              (.ite (.cmp .eq (.var "st" .u64) (.const (.int 4) .u64))
                (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 4) .u64))
                  (.assign (.local "r") (.arith .add (.const (.int 1) .u64)
                    (.arith .mul (.const (.int 4) .u64) (.const (.int 3) .u64) .u64) .u64))
                  (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 1) .u64))
                    (.assign (.local "r") (.const (.int 3) .u64)) .skip))
                (.ite (.cmp .eq (.var "st" .u64) (.const (.int 5) .u64))
                  (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 10) .u64))
                    (.assign (.local "r") (.arith .add (.const (.int 1) .u64)
                      (.arith .mul (.const (.int 4) .u64) (.const (.int 7) .u64) .u64) .u64))
                    (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 3) .u64))
                      (.assign (.local "r") (.const (.int 3) .u64)) .skip))
                  (.ite (.cmp .eq (.var "st" .u64) (.const (.int 6) .u64))
                    (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 10) .u64))
                      (.assign (.local "r") (.arith .add (.const (.int 1) .u64)
                        (.arith .mul (.const (.int 4) .u64) (.const (.int 7) .u64) .u64) .u64))
                      .skip)
                    (.ite (.cmp .eq (.var "st" .u64) (.const (.int 7) .u64))
                      (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 5) .u64))
                        (.assign (.local "r") (.arith .add (.const (.int 1) .u64)
                          (.arith .mul (.const (.int 4) .u64) (.const (.int 8) .u64) .u64) .u64))
                        .skip)
                      (.ite (.cmp .eq (.var "st" .u64) (.const (.int 8) .u64))
                        (.ite (.andThen (.cmp .le (.const (.int 6) .u64) (.var "tag" .u64))
                            (.cmp .le (.var "tag" .u64) (.const (.int 10) .u64)))
                          (.assign (.local "r") (.arith .add (.const (.int 1) .u64)
                            (.arith .mul (.const (.int 4) .u64) (.const (.int 9) .u64) .u64) .u64))
                          (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 0) .u64))
                            (.assign (.local "r") (.arith .add
                              (.arith .add (.const (.int 2) .u64)
                                (.arith .mul (.const (.int 4) .u64) (.const (.int 9) .u64) .u64) .u64)
                              (.arith .mul (.const (.int 64) .u64) (.const (.int 2) .u64) .u64) .u64))
                            (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 2) .u64))
                              (.assign (.local "r") (.arith .add
                                (.arith .add (.const (.int 2) .u64)
                                  (.arith .mul (.const (.int 4) .u64) (.const (.int 9) .u64) .u64) .u64)
                                (.arith .mul (.const (.int 64) .u64) (.const (.int 5) .u64) .u64) .u64))
                              .skip)))
                        (.ite (.cmp .eq (.var "st" .u64) (.const (.int 9) .u64))
                          (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 4) .u64))
                            (.assign (.local "r") (.arith .add (.const (.int 1) .u64)
                              (.arith .mul (.const (.int 4) .u64) (.const (.int 6) .u64) .u64) .u64))
                            (.ite (.cmp .eq (.var "tag" .u64) (.const (.int 3) .u64))
                              (.assign (.local "r") (.const (.int 3) .u64)) .skip))
                          .skip)))))))))
        (.ret (some (.var "r" .u64))))

/-- Every admitted `grammar_step` call terminates, does not fault and returns
the packed table word.

On the contract's domain the table is finite: nine state codes times eleven
tags, so the C body's condition chain and `stepTag` both reduce, and each of
the 110 calls closes by evaluating the straight-line run. -/
theorem grammarStep_totalCorrect :
    SatisfiesTotal grammarStepFunc grammarStepContract := by
  intro args m hpre
  obtain ⟨st, tag, hargs, hst, htag⟩ := hpre
  subst hargs
  refine ⟨.int (grammarStepWord st tag), m, ?_, ⟨st, tag, rfl, rfl, rfl⟩⟩
  have hst' : st = 0 ∨ st = 1 ∨ st = 2 ∨ st = 3 ∨ st = 4 ∨ st = 5 ∨ st = 6 ∨
      st = 7 ∨ st = 8 ∨ st = 9 := by omega
  have htag' : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 ∨ tag = 6 ∨
      tag = 7 ∨ tag = 8 ∨ tag = 9 ∨ tag = 10 := by omega
  rcases hst' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases htag' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact run_sound (n := 256) (by rfl)

/-- The reused kernel's transition is the C table's word. -/
theorem grammarStepKernel_exec (st tag : Nat) (m : Mem) :
    grammarStepVerified.kernel.exec [.int (st : Int), .int (tag : Int)] m =
      .ok (.int (grammarStepWord st tag)) m := by
  cases h : stepTag st tag with
  | none =>
      simp [grammarStepVerified, grammarStepKernel, grammarStepWord, h,
        Int.toNat_natCast]
  | some p =>
      obtain ⟨a, n, c⟩ := p
      simp [grammarStepVerified, grammarStepKernel, grammarStepWord, h,
        Int.toNat_natCast]

/-! ## `json_lex` -/

/-- The lexer's precondition: readable `n < 2^30` bytes, an eight-aligned tape,
every word below `cap` writable, and the input outside the record window
`[to' + 16, to' + 8 * cap)` the lexer writes. -/
def jsonLexPre (args : List Val) (m : Mem) : Prop :=
  ∃ (db tb : Block) (do' to' : Offset) (n cap : Nat) (bs : Json.Bytes),
    args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
      n = bs.length ∧ n < 2 ^ 30 ∧ cap < 2 ^ 64 ∧ to' % 8 = 0 ∧
      (Assertion.bytes db do' bs).holds m ∧
      jsonTapeRecordsPre m tb to' cap ∧
      (db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16)

/-- The lexer's postcondition: the packed status word, the record prefix, and
the written region. -/
def jsonLexPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (db tb : Block) (do' to' : Offset) (n cap : Nat) (bs : Json.Bytes),
    args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
      n = bs.length ∧ (Assertion.bytes db do' bs).holds m ∧
      v = .int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int) ∧
      tapeRecords m' tb (to' + 16) ((refLex bs).take (refLexCount bs cap)) ∧
      jsonFrame m m' tb (to' + 16) (8 * refLexCount bs cap)

def jsonLexContract : Contract where
  pre := jsonLexPre
  post := jsonLexPost

/-- `uint64_t json_lex(const uint8_t *data, uint64_t n, uint64_t *tape,
uint64_t cap)`: whitespace, one token per step, a record word per token, and
`count * 16 + statusCode` returned. -/
noncomputable def jsonLexFunc : Func where
  name := "json_lex"
  params := [{ name := "data", ty := .ptr .u8 }, { name := "n", ty := .u64 },
    { name := "tape", ty := .ptr .u64 }, { name := "cap", ty := .u64 }]
  ret := .u64
  body :=
    let data : Expr := .var "data" (.ptr .u8)
    let tape : Expr := .var "tape" (.ptr .u64)
    let i : Expr := .var "i" .u64
    let k : Expr := .var "k" .u64
    let n : Expr := .var "n" .u64
    let cap : Expr := .var "cap" .u64
    let r : Expr := .var "r" .u64
    let byte : Expr := u8AtIndex data i
    let one : Expr := .const (.int 1) .u64
    let two : Expr := .const (.int 2) .u64
    let zero : Expr := .const (.int 0) .u64
    let sixteen : Expr := .const (.int 16) .u64
    let wsCond : Expr := .andThen (.cmp .lt i n)
      (.orElse (.orElse (.orElse
          (.cmp .eq byte (.const (.int 32) .u8))
          (.cmp .eq byte (.const (.int 9) .u8)))
        (.cmp .eq byte (.const (.int 10) .u8)))
        (.cmp .eq byte (.const (.int 13) .u8)))
    let lexBody : Stmt :=
      .seq (.while wsCond (.assign (.local "i") (.arith .add i one .u64)))
        (.ite (.cmp .lt i n)
          (List.foldr Stmt.seq .skip
            [ .extern scanTokenKernel [data, i, n] (some "r"),
              .ite (.cmp .eq r zero)
                (.ret (some (.arith .add
                  (.arith .mul k sixteen .u64) (.const (.int 1) .u64) .u64))) .skip,
              .ite (.cmp .ge (.arith .add k two .u64) cap)
                (.ret (some (.arith .add
                  (.arith .mul k sixteen .u64) (.const (.int 4) .u64) .u64))) .skip,
              .assign (.index tape (.arith .add two k .u64) .u64)
                (.arith .add (.arith .add
                    (.arith .mod r sixteen .u64)
                    (.arith .mul i sixteen .u64) .u64)
                  (.arith .mul (.arith .div r sixteen .u64)
                    (.const (.int 17179869184) .u64) .u64) .u64),
              .assign (.local "k") (.arith .add k one .u64),
              .assign (.local "i") (.arith .div r sixteen .u64) ])
          .skip)
    List.foldr Stmt.seq (.ret (some (.arith .mul k sixteen .u64)))
      [ .assign (.local "i") zero,
        .assign (.local "k") zero,
        .assign (.local "r") zero,
        .while (.cmp .lt i n) lexBody ]
/-! ## `json_lex` helpers -/

theorem jsonLexAux_params : jsonLexFunc.params =
    [{ name := "data", ty := .ptr .u8 }, { name := "n", ty := .u64 },
     { name := "tape", ty := .ptr .u64 }, { name := "cap", ty := .u64 }] := rfl

noncomputable def jsonLexAux_lexEnv (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) : Env :=
  (((bindArgs jsonLexFunc.params
      [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]).update "i"
        (.int (i : Int))).update "k" (.int (k : Int))).update "r" (.int (r : Int))

def jsonLexAux_outerCond : Expr := .cmp .lt (.var "i" .u64) (.var "n" .u64)

def jsonLexAux_lexK : Cont :=
  .seq (.ret (some (.arith .mul (.var "k" .u64) (.const (.int 16) .u64) .u64))) .stop

/-! Environment lookups and updates -/

theorem jsonLexAux_lexEnv_data (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    jsonLexAux_lexEnv db tb do' to' i n cap k r "data" = some (.ptr db do') := by
  simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update]

theorem jsonLexAux_lexEnv_n (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    jsonLexAux_lexEnv db tb do' to' i n cap k r "n" = some (.int (n : Int)) := by
  simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update]

theorem jsonLexAux_lexEnv_tape (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    jsonLexAux_lexEnv db tb do' to' i n cap k r "tape" = some (.ptr tb to') := by
  simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update]

theorem jsonLexAux_lexEnv_cap (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    jsonLexAux_lexEnv db tb do' to' i n cap k r "cap" = some (.int (cap : Int)) := by
  simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update]

theorem jsonLexAux_lexEnv_i (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    jsonLexAux_lexEnv db tb do' to' i n cap k r "i" = some (.int (i : Int)) := by
  simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update]

theorem jsonLexAux_lexEnv_k (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    jsonLexAux_lexEnv db tb do' to' i n cap k r "k" = some (.int (k : Int)) := by
  simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update]

theorem jsonLexAux_lexEnv_r (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    jsonLexAux_lexEnv db tb do' to' i n cap k r "r" = some (.int (r : Int)) := by
  simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update]

theorem jsonLexAux_lexEnv_update_i (db tb : Block) (do' to' : Offset) (i n cap k r i' : Nat) :
    (jsonLexAux_lexEnv db tb do' to' i n cap k r).update "i" (.int (i' : Int)) =
      jsonLexAux_lexEnv db tb do' to' i' n cap k r := by
  funext x
  by_cases hx : x = "i"
  · subst hx
    simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update]
  · simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update, hx]

theorem jsonLexAux_lexEnv_update_k (db tb : Block) (do' to' : Offset) (i n cap k r k' : Nat) :
    (jsonLexAux_lexEnv db tb do' to' i n cap k r).update "k" (.int (k' : Int)) =
      jsonLexAux_lexEnv db tb do' to' i n cap k' r := by
  funext x
  by_cases hx : x = "k"
  · subst hx
    simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update]
  · simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update, hx]

theorem jsonLexAux_lexEnv_update_r (db tb : Block) (do' to' : Offset) (i n cap k r r' : Nat) :
    (jsonLexAux_lexEnv db tb do' to' i n cap k r).update "r" (.int (r' : Int)) =
      jsonLexAux_lexEnv db tb do' to' i n cap k r' := by
  funext x
  by_cases hx : x = "r"
  · subst hx
    simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update]
  · simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update, hx]

theorem jsonLexAux_lexEnv_update_i_add (db tb : Block) (do' to' : Offset) (i n cap k r : Nat) :
    (jsonLexAux_lexEnv db tb do' to' i n cap k r).update "i" (.int ((i : Int) + 1)) =
      jsonLexAux_lexEnv db tb do' to' (i + 1) n cap k r := by
  funext x
  by_cases hx : x = "i"
  · subst hx
    simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update]
  · simp [jsonLexAux_lexEnv, jsonLexAux_params, bindArgs, Env.update, hx]

/-! Byte and whitespace bridges -/

theorem jsonLexAux_mem_load_u8_byte {m : Mem} {b : Block} {o : Offset} {c : UInt8}
    (h : m.cell? b o = some (.byte c)) :
    m.load .u8 b o = .ok (.int (c.toNat : Int)) := by
  have hlt256 : (c.toNat : Int) < 256 := Int.ofNat_lt.mpr c.toNat_lt
  have hmod : (c.toNat : Int) % 256 = (c.toNat : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt256
  unfold Mem.cell? at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some blk =>
    by_cases hosz : o < blk.size
    · have hdata : blk.data o = .byte c := by simpa [hb, hosz] using h
      have hnot : ¬ blk.size < o + 1 := Nat.not_lt.mpr (Nat.succ_le_of_lt hosz)
      simp [Mem.load, hb, hnot, Nat.mod_one, hdata, Chunk.size, Chunk.signed, Chunk.decode,
        Chunk.decodeBytes, Chunk.interpret, Val.normalize]
      exact hmod
    · simp [hb, hosz] at h

theorem jsonLexAux_cell_bounds {m : Mem} {b : Block} {o : Offset} {c : UInt8}
    (h : m.cell? b o = some (.byte c)) :
    ∃ blk : Alloc, m.blocks b = some blk ∧ o < blk.size := by
  unfold Mem.cell? at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some blk =>
    by_cases hosz : o < blk.size
    · exact ⟨blk, rfl, hosz⟩
    · simp [hb, hosz] at h

theorem jsonLexAux_whitespace_iff (c : UInt8) :
    Whitespace c ↔ isWhitespace (c.toNat : Int) := by
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> decide
  · rintro (h | h | h | h)
    · left; apply UInt8.toNat_inj.mp; show (c.toNat : Nat) = 32; omega
    · right; left; apply UInt8.toNat_inj.mp; show (c.toNat : Nat) = 9; omega
    · right; right; left; apply UInt8.toNat_inj.mp; show (c.toNat : Nat) = 10; omega
    · right; right; right; apply UInt8.toNat_inj.mp; show (c.toNat : Nat) = 13; omega

theorem jsonLexAux_isSpaceB_iff (c : UInt8) :
    isSpaceB c = true ↔ isWhitespace (c.toNat : Int) := by
  constructor
  · intro h
    exact (jsonLexAux_whitespace_iff c).mp (whitespace_of_isSpace h)
  · intro h
    unfold isSpaceB Sealean.Json.Stage1.isSpace
    rcases (jsonLexAux_whitespace_iff c).mpr h with rfl | rfl | rfl | rfl <;> decide

theorem jsonLexAux_get?_cons_succ (a : UInt8) (as : List UInt8) (n : Nat) :
    (a :: as).get? (n + 1) = as.get? n := by
  cases n <;> rfl

theorem jsonLexAux_takeWhile_stop {p : UInt8 → Bool} {l : List UInt8} {t : Nat}
    (ht : (l.takeWhile p).length = t) (h : t < l.length) :
    ∃ c, l.get? t = some c ∧ p c = false := by
  induction l generalizing t with
  | nil => simp at h
  | cons a as ih =>
    by_cases hp : p a = true
    · rw [List.takeWhile_cons_of_pos hp] at ht
      cases t with
      | zero => simp at ht
      | succ t' =>
        have ht' : (as.takeWhile p).length = t' := by simpa using ht
        have h' : t' < as.length := by simpa using h
        obtain ⟨c, hc, hpc⟩ := ih ht' h'
        exact ⟨c, by rw [jsonLexAux_get?_cons_succ]; exact hc, hpc⟩
    · rw [List.takeWhile_cons_of_neg hp] at ht
      have ht0 : t = 0 := by simpa using ht.symm
      subst ht0
      exact ⟨a, rfl, by simpa using hp⟩

theorem jsonLexAux_get?_drop (bs : Json.Bytes) (i k : Nat) :
    (bs.drop i).get? k = bs.get? (i + k) := by
  change (bs.drop i)[k]? = bs[i + k]?
  by_cases h : i + k < bs.length
  · have hk : k < (bs.drop i).length := by rw [List.length_drop]; omega
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem h, List.getElem_drop]
  · have hk : ¬ k < (bs.drop i).length := by rw [List.length_drop]; omega
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hk), List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem jsonLexAux_skipWs_le_length {bs : Json.Bytes} {i : Nat} (hi : i ≤ bs.length) :
    skipWs bs i ≤ bs.length := by
  unfold skipWs
  have h := takeWhile_length_le isSpaceB (bs.drop i)
  rw [List.length_drop] at h
  omega

theorem jsonLexAux_skipWs_succ {bs : Json.Bytes} {i : Nat} {c : UInt8}
    (hg : bs.get? i = some c) (hp : isSpaceB c = true) :
    skipWs bs (i + 1) = skipWs bs i := by
  have hlen : i < bs.length := get?_some_lt hg
  have hcons : bs.drop i = c :: bs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hlen]
    have hget : bs[i] = c := by
      have h1 : bs.get? i = some bs[i] := List.getElem?_eq_getElem hlen
      rw [h1] at hg
      exact Option.some.inj hg
    rw [hget]
  have htake : (bs.drop i).takeWhile isSpaceB = c :: (bs.drop (i + 1)).takeWhile isSpaceB := by
    rw [hcons, List.takeWhile_cons_of_pos hp]
  unfold skipWs
  rw [htake]
  simp only [List.length_cons]
  omega

theorem jsonLexAux_skipWs_stop_at {bs : Json.Bytes} {i : Nat} (hi : i ≤ bs.length) :
    skipWs bs i = bs.length ∨
      ∃ c, bs.get? (skipWs bs i) = some c ∧ isSpaceB c = false := by
  by_cases hge : bs.length ≤ skipWs bs i
  · left
    exact Nat.le_antisymm (jsonLexAux_skipWs_le_length hi) hge
  · right
    have hlt : skipWs bs i < bs.length := Nat.lt_of_not_le hge
    have ht : ((bs.drop i).takeWhile isSpaceB).length = skipWs bs i - i := by
      unfold skipWs
      rw [Nat.add_sub_cancel_left]
    have hsi : i ≤ skipWs bs i := skipWs_ge bs i
    have htlen : skipWs bs i - i < (bs.drop i).length := by
      rw [List.length_drop]; omega
    obtain ⟨c, hc, hpc⟩ := jsonLexAux_takeWhile_stop ht htlen
    refine ⟨c, ?_, hpc⟩
    rw [jsonLexAux_get?_drop] at hc
    rwa [show i + (skipWs bs i - i) = skipWs bs i by omega] at hc

/-! `scan_token`'s packed word -/

theorem jsonLexAux_scanTokenWord_eq_zero (bs : Json.Bytes) (i : Nat) :
    scanTokenWord bs i = 0 ↔ tokenAt bs i = none := by
  unfold scanTokenWord
  cases h : tokenAt bs i with
  | none => simp
  | some tk =>
    have hb := tokenAt_stop_bounds h
    have hpos : 0 < tk.stop * 16 + kindTag tk.kind := by
      have h1 : 0 < tk.stop := by omega
      have h2 : 0 < tk.stop * 16 := Nat.mul_pos h1 (by decide)
      omega
    dsimp only
    exact iff_of_false (by omega) (by simp)

theorem jsonLexAux_scanTokenWord_pos {bs : Json.Bytes} {i : Nat}
    (h : scanTokenWord bs i ≠ 0) : ∃ tk, tokenAt bs i = some tk := by
  cases hh : tokenAt bs i with
  | none => exact absurd ((jsonLexAux_scanTokenWord_eq_zero bs i).mpr hh) h
  | some tk => exact ⟨tk, rfl⟩

theorem jsonLexAux_scanTokenWord_some {bs : Json.Bytes} {i : Nat} {tk : Json.Token}
    (h : tokenAt bs i = some tk) :
    scanTokenWord bs i = tk.stop * 16 + kindTag tk.kind := by
  unfold scanTokenWord
  rw [h]

theorem jsonLexAux_scanTokenWord_mod16 {bs : Json.Bytes} {i : Nat} {tk : Json.Token}
    (h : tokenAt bs i = some tk) :
    scanTokenWord bs i % 16 = kindTag tk.kind := by
  rw [jsonLexAux_scanTokenWord_some h]
  rw [Nat.add_comm (tk.stop * 16) (kindTag tk.kind), Nat.mul_comm tk.stop 16,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (kindTag_lt tk.kind)]

theorem jsonLexAux_scanTokenWord_div16 {bs : Json.Bytes} {i : Nat} {tk : Json.Token}
    (h : tokenAt bs i = some tk) :
    scanTokenWord bs i / 16 = tk.stop := by
  rw [jsonLexAux_scanTokenWord_some h]
  rw [Nat.add_comm (tk.stop * 16) (kindTag tk.kind), Nat.mul_comm tk.stop 16,
    Nat.add_mul_div_left (kindTag tk.kind) tk.stop (by decide),
    Nat.div_eq_of_lt (kindTag_lt tk.kind), Nat.zero_add]

/-! `refLexAux` equations -/

theorem jsonLexAux_refLexAux_nil (bs : Json.Bytes) (fuel i : Nat)
    (h : ¬ skipWs bs i < bs.length) : refLexAux bs (fuel + 1) i = [] := by
  rw [refLexAux.eq_2]
  simp [h]

theorem jsonLexAux_refLexAux_none (bs : Json.Bytes) (fuel i : Nat)
    (hlt : skipWs bs i < bs.length) (h : tokenAt bs (skipWs bs i) = none) :
    refLexAux bs (fuel + 1) i = [] := by
  rw [refLexAux.eq_2]
  simp [hlt, h]

theorem jsonLexAux_refLexAux_some (bs : Json.Bytes) (fuel i : Nat) (tk : Json.Token)
    (hlt : skipWs bs i < bs.length) (h : tokenAt bs (skipWs bs i) = some tk) :
    refLexAux bs (fuel + 1) i = tk :: refLexAux bs fuel tk.stop := by
  rw [refLexAux.eq_2]
  simp [hlt, h]

theorem jsonLexAux_load_at {bs : Json.Bytes} {db : Block} {do' : Offset} {m : Mem}
    (hbytes : (Assertion.bytes db do' bs).holds m) {k : Nat} (hk : k < bs.length) :
    ∃ c : UInt8, bs.get? k = some c ∧ m.load .u8 db (do' + k) = .ok (.int (c.toNat : Int)) := by
  refine ⟨bs.get ⟨k, hk⟩, ?_, jsonLexAux_mem_load_u8_byte (hbytes k hk)⟩
  exact List.getElem?_eq_getElem hk

/-! The whitespace loop as deterministic steps -/

theorem jsonLexAux_eval_inc (env : Env) (m : Mem) (i : Nat)
    (hi : env "i" = some (.int (i : Int))) (hi64 : i + 1 < 2 ^ 64) :
    evalExpr env m (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64) =
      .ok (.int ((i : Int) + 1)) := by
  have h := eval_u64_add env m (.var "i" .u64) (.const (.int 1) .u64) (i : Int) 1
    (by simp [evalExpr, hi]) (by simp [evalExpr]) (by omega)
    (by exact_mod_cast (by omega : i < 2 ^ 64)) (by decide) (by decide)
  have h' : ((i : Int) + 1) % 2 ^ 64 = (i : Int) + 1 :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast (by omega : i + 1 < 2 ^ 64))
  rwa [h'] at h

theorem jsonLexAux_load_of_get? {bs : Json.Bytes} {db : Block} {do' : Offset} {m : Mem}
    (hbytes : (Assertion.bytes db do' bs).holds m) {k : Nat} (hk : k < bs.length) {c : UInt8}
    (hget : bs.get? k = some c) :
    m.load .u8 db (do' + k) = .ok (.int (c.toNat : Int)) := by
  have hcell : m.cell? db (do' + k) = some (.byte c) := by
    have h1 := hbytes k hk
    have h2 : bs.get ⟨k, hk⟩ = c := by
      have hg : bs.get? k = some (bs.get ⟨k, hk⟩) := List.getElem?_eq_getElem hk
      rw [hg] at hget
      exact Option.some.inj hget
    rwa [h2] at h1
  exact jsonLexAux_mem_load_u8_byte hcell

theorem jsonLexAux_ws_body_steps
    (db tb : Block) (do' to' : Offset) (n cap k r : Nat) (m : Mem) (bs : Json.Bytes)
    (rest : Stmt) (K : Cont)
    (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes db do' bs).holds m) :
    ∀ w i, skipWs bs i - i ≤ w → i ≤ n → i < skipWs bs i →
      Steps ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m, parserWsBody,
          .loop parserWsCond parserWsBody (.seq rest K)⟩
        ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k r, m, rest, K⟩ := by
  intro w
  induction w with
  | zero =>
    intro i hle hi hlt
    exfalso
    have hge : i ≤ skipWs bs i := skipWs_ge bs i
    omega
  | succ w ih =>
    intro i hle hi hlt
    have hn64 : n < 2 ^ 64 := by omega
    have hi64 : i < 2 ^ 64 := by omega
    have hsle : skipWs bs i ≤ n := by
      have h := jsonLexAux_skipWs_le_length (bs := bs) (i := i) (by rw [← hlen]; exact hi)
      omega
    have hib : i < bs.length := by rw [← hlen]; exact Nat.lt_of_lt_of_le hlt hsle
    obtain ⟨c, hgetc, hloadc⟩ :=
      jsonLexAux_load_at (bs := bs) (db := db) (do' := do') hbytes hib
    obtain ⟨blk, hblk, hsize⟩ := jsonLexAux_cell_bounds (hbytes i hib)
    have hbnd : do' + i + 1 ≤ blk.size := Nat.succ_le_of_lt hsize
    have hloadE : evalExpr (jsonLexAux_lexEnv db tb do' to' i n cap k r) m parserWsLoad =
        .ok (.int (c.toNat : Int)) :=
      json_load_eval _ m blk db do' i _ (jsonLexAux_lexEnv_data ..) (jsonLexAux_lexEnv_i ..) hi64
        hblk hbnd hloadc
    have hspace : isWhitespace (c.toNat : Int) :=
      (jsonLexAux_whitespace_iff c).mp (space_of_lt_skipWs (Nat.le_refl i) hlt hgetc)
    have hinlt : i < n := Nat.lt_of_lt_of_le hlt hsle
    have hcond : evalCond (jsonLexAux_lexEnv db tb do' to' i n cap k r) m parserWsCond = .ok true :=
      json_ws_cond_true _ m i n _ (jsonLexAux_lexEnv_i ..) (jsonLexAux_lexEnv_n ..) hi64 hn64
        hinlt hloadE hspace
    have hi164 : i + 1 < 2 ^ 64 := by omega
    have hinc := jsonLexAux_eval_inc (jsonLexAux_lexEnv db tb do' to' i n cap k r) m i
      (jsonLexAux_lexEnv_i ..) hi164
    by_cases hnext : i + 1 = skipWs bs i
    · have hstop : i + 1 = bs.length ∨
          ∃ c', bs.get? (i + 1) = some c' ∧ isSpaceB c' = false := by
        have h := jsonLexAux_skipWs_stop_at (bs := bs) (i := i) (by rw [← hlen]; exact hi)
        rwa [← hnext] at h
      have hcondF : evalCond (jsonLexAux_lexEnv db tb do' to' (i + 1) n cap k r) m
          parserWsCond = .ok false := by
        by_cases hin : i + 1 < n
        · obtain ⟨c', hgetc', hpc'⟩ := hstop.resolve_left (by rw [← hlen]; exact Nat.ne_of_lt hin)
          have hnows : ¬ isWhitespace (c'.toNat : Int) := by
            intro hws
            exact absurd ((jsonLexAux_isSpaceB_iff c').mpr hws) (by simp [hpc'])
          have hib1 : i + 1 < bs.length := by rw [← hlen]; exact hin
          have hloadc' := jsonLexAux_load_of_get? hbytes hib1 hgetc'
          obtain ⟨blk', hblk', hsize'⟩ := jsonLexAux_cell_bounds (hbytes (i + 1) hib1)
          have hbnd' : do' + (i + 1) + 1 ≤ blk'.size := Nat.succ_le_of_lt hsize'
          have hi164' : i + 1 < 2 ^ 64 := by omega
          have hloadE' : evalExpr (jsonLexAux_lexEnv db tb do' to' (i + 1) n cap k r) m
              parserWsLoad = .ok (.int (c'.toNat : Int)) :=
            json_load_eval _ m blk' db do' (i + 1) _ (jsonLexAux_lexEnv_data ..)
              (jsonLexAux_lexEnv_i ..) hi164' hblk' hbnd' hloadc'
          exact json_ws_cond_false_nonws _ m (i + 1) n _ (jsonLexAux_lexEnv_i ..)
            (jsonLexAux_lexEnv_n ..) hi164' hn64 hin hloadE' hnows
        · exact json_ws_cond_false_lt _ m (i + 1) n (jsonLexAux_lexEnv_i ..) (jsonLexAux_lexEnv_n ..)
            hi164 hn64 hin
      have hstep : Steps ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m, parserWsBody,
          .loop parserWsCond parserWsBody (.seq rest K)⟩
          ⟨(jsonLexAux_lexEnv db tb do' to' i n cap k r).update "i" (.int ((i : Int) + 1)),
            m, rest, K⟩ :=
        Steps.step (Step.assignLocal hinc
          (Resume.loopFalse hcondF (Resume.seq _ _ _ _))) (Steps.refl _)
      rw [jsonLexAux_lexEnv_update_i_add] at hstep
      rw [hnext] at hstep
      exact hstep
    · have hlt' : i + 1 < skipWs bs i := by omega
      have hib1 : i + 1 < bs.length := by rw [← hlen]; exact Nat.lt_of_lt_of_le hlt' hsle
      obtain ⟨c', hgetc', hloadc'⟩ :=
        jsonLexAux_load_at (bs := bs) (db := db) (do' := do') hbytes hib1
      have hspace' : isWhitespace (c'.toNat : Int) :=
        (jsonLexAux_whitespace_iff c').mp
          (space_of_lt_skipWs (x := i) (Nat.le_add_right i 1) hlt' hgetc')
      obtain ⟨blk', hblk', hsize'⟩ := jsonLexAux_cell_bounds (hbytes (i + 1) hib1)
      have hbnd' : do' + (i + 1) + 1 ≤ blk'.size := Nat.succ_le_of_lt hsize'
      have hi164' : i + 1 < 2 ^ 64 := by omega
      have hloadE' : evalExpr (jsonLexAux_lexEnv db tb do' to' (i + 1) n cap k r) m parserWsLoad =
          .ok (.int (c'.toNat : Int)) :=
        json_load_eval _ m blk' db do' (i + 1) _ (jsonLexAux_lexEnv_data ..)
          (jsonLexAux_lexEnv_i ..) hi164' hblk' hbnd' hloadc'
      have hin' : i + 1 < n := Nat.lt_of_lt_of_le hlt' hsle
      have hcond' : evalCond (jsonLexAux_lexEnv db tb do' to' (i + 1) n cap k r) m parserWsCond =
          .ok true :=
        json_ws_cond_true _ m (i + 1) n _ (jsonLexAux_lexEnv_i ..) (jsonLexAux_lexEnv_n ..)
          hi164' hn64 hin' hloadE' hspace'
      have hstep : Steps ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m, parserWsBody,
          .loop parserWsCond parserWsBody (.seq rest K)⟩
          ⟨(jsonLexAux_lexEnv db tb do' to' i n cap k r).update "i" (.int ((i : Int) + 1)),
            m, parserWsBody, .loop parserWsCond parserWsBody (.seq rest K)⟩ :=
        Steps.step (Step.assignLocal hinc (Resume.loopTrue hcond')) (Steps.refl _)
      rw [jsonLexAux_lexEnv_update_i_add] at hstep
      have hsk : skipWs bs (i + 1) = skipWs bs i :=
        jsonLexAux_skipWs_succ hgetc ((jsonLexAux_isSpaceB_iff c).mpr hspace)
      have hvar : skipWs bs (i + 1) - (i + 1) ≤ w := by
        rw [hsk, ← Nat.sub_sub]
        simpa using Nat.sub_le_sub_right hle 1
      have hi1n : i + 1 ≤ n := Nat.le_of_lt hin'
      have hrec := ih (i + 1) hvar hi1n (by rw [hsk]; exact hlt')
      rw [hsk] at hrec
      exact Steps_trans hstep hrec

theorem jsonLexAux_ws_steps
    (db tb : Block) (do' to' : Offset) (n cap k r : Nat) (m : Mem) (bs : Json.Bytes)
    (rest : Stmt) (K : Cont) (i : Nat)
    (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes db do' bs).holds m) (hi : i ≤ n) :
    Steps ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m, .while parserWsCond parserWsBody,
        .seq rest K⟩
      ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k r, m, rest, K⟩ := by
  have hn64 : n < 2 ^ 64 := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have hsle : skipWs bs i ≤ n := by
    have h := jsonLexAux_skipWs_le_length (bs := bs) (i := i) (by rw [← hlen]; exact hi)
    omega
  by_cases hlt : i < skipWs bs i
  · have hib : i < bs.length := by rw [← hlen]; exact Nat.lt_of_lt_of_le hlt hsle
    obtain ⟨c, hgetc, hloadc⟩ :=
      jsonLexAux_load_at (bs := bs) (db := db) (do' := do') hbytes hib
    obtain ⟨blk, hblk, hsize⟩ := jsonLexAux_cell_bounds (hbytes i hib)
    have hbnd : do' + i + 1 ≤ blk.size := Nat.succ_le_of_lt hsize
    have hloadE : evalExpr (jsonLexAux_lexEnv db tb do' to' i n cap k r) m parserWsLoad =
        .ok (.int (c.toNat : Int)) :=
      json_load_eval _ m blk db do' i _ (jsonLexAux_lexEnv_data ..) (jsonLexAux_lexEnv_i ..) hi64
        hblk hbnd hloadc
    have hspace : isWhitespace (c.toNat : Int) :=
      (jsonLexAux_whitespace_iff c).mp (space_of_lt_skipWs (Nat.le_refl i) hlt hgetc)
    have hinlt : i < n := Nat.lt_of_lt_of_le hlt hsle
    have hcond : evalCond (jsonLexAux_lexEnv db tb do' to' i n cap k r) m parserWsCond = .ok true :=
      json_ws_cond_true _ m i n _ (jsonLexAux_lexEnv_i ..) (jsonLexAux_lexEnv_n ..) hi64 hn64
        hinlt hloadE hspace
    have hstep : Step ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
        .while parserWsCond parserWsBody, .seq rest K⟩
        (.step ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m, parserWsBody,
          .loop parserWsCond parserWsBody (.seq rest K)⟩) :=
      Step.whileEnter (Resume.loopTrue hcond)
    exact Steps.step hstep
      (jsonLexAux_ws_body_steps db tb do' to' n cap k r m bs rest K hlen h8 hbytes
        (skipWs bs i - i) i (Nat.le_refl _) hi hlt)
  · have heq : skipWs bs i = i := Nat.le_antisymm (Nat.le_of_not_lt hlt) (skipWs_ge bs i)
    have hstop : i = bs.length ∨ ∃ c', bs.get? i = some c' ∧ isSpaceB c' = false := by
      have h := jsonLexAux_skipWs_stop_at (bs := bs) (i := i) (by rw [← hlen]; exact hi)
      rwa [heq] at h
    have hcondF : evalCond (jsonLexAux_lexEnv db tb do' to' i n cap k r) m parserWsCond =
        .ok false := by
      by_cases hin : i < n
      · obtain ⟨c', hgetc', hpc'⟩ := hstop.resolve_left (by rw [← hlen]; exact Nat.ne_of_lt hin)
        have hnows : ¬ isWhitespace (c'.toNat : Int) := by
          intro hws
          exact absurd ((jsonLexAux_isSpaceB_iff c').mpr hws) (by simp [hpc'])
        have hib : i < bs.length := by rw [← hlen]; exact hin
        have hloadc' := jsonLexAux_load_of_get? hbytes hib hgetc'
        obtain ⟨blk', hblk', hsize'⟩ := jsonLexAux_cell_bounds (hbytes i hib)
        have hbnd' : do' + i + 1 ≤ blk'.size := Nat.succ_le_of_lt hsize'
        have hloadE' : evalExpr (jsonLexAux_lexEnv db tb do' to' i n cap k r) m parserWsLoad =
            .ok (.int (c'.toNat : Int)) :=
          json_load_eval _ m blk' db do' i _ (jsonLexAux_lexEnv_data ..) (jsonLexAux_lexEnv_i ..)
            hi64 hblk' hbnd' hloadc'
        exact json_ws_cond_false_nonws _ m i n _ (jsonLexAux_lexEnv_i ..) (jsonLexAux_lexEnv_n ..)
          hi64 hn64 hin hloadE' hnows
      · exact json_ws_cond_false_lt _ m i n (jsonLexAux_lexEnv_i ..) (jsonLexAux_lexEnv_n ..)
          hi64 hn64 hin
    have hstep : Step ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
        .while parserWsCond parserWsBody, .seq rest K⟩
        (.step ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m, rest, K⟩) :=
      Step.whileEnter (Resume.loopFalse hcondF (Resume.seq _ _ _ _))
    rw [heq]
    exact Steps.step hstep (Steps.refl _)


/-! ### Outer condition -/

theorem jsonLexAux_cond_true {db tb : Block} {do' to' : Offset} {i n cap k r : Nat} {m : Mem}
    (hi : i < n) (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalCond (jsonLexAux_lexEnv db tb do' to' i n cap k r) m jsonLexAux_outerCond = .ok true := by
  simp [jsonLexAux_outerCond, evalCond, evalExpr, jsonLexAux_lexEnv_i, jsonLexAux_lexEnv_n,
    Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, Expr.ty, Val.truthy]
  change (i : Int) % ((2 : Int) ^ 64) < (n : Int) % ((2 : Int) ^ 64)
  rw [nat_mod_2_64 i hi64, nat_mod_2_64 n hn64]
  exact_mod_cast hi

theorem jsonLexAux_cond_false {db tb : Block} {do' to' : Offset} {i n cap k r : Nat} {m : Mem}
    (hin : ¬ i < n) (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalCond (jsonLexAux_lexEnv db tb do' to' i n cap k r) m jsonLexAux_outerCond = .ok false := by
  simp [jsonLexAux_outerCond, evalCond, evalExpr, jsonLexAux_lexEnv_i, jsonLexAux_lexEnv_n,
    Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, Expr.ty, Val.truthy]
  change (n : Int) % ((2 : Int) ^ 64) ≤ (i : Int) % ((2 : Int) ^ 64)
  rw [nat_mod_2_64 i hi64, nat_mod_2_64 n hn64]
  exact_mod_cast Nat.le_of_not_lt hin

/-! ### The tokenizer versus the canonical recursion -/

theorem jsonLexAux_tokenizeFrom_all_space {bs : Json.Bytes} {i : Nat}
    (hge : bs.length ≤ skipWs bs i) : tokenizeFrom bs i = some [] :=
  scan_nil (fun k c hk hc => isSpace_of_whitespace (all_space_of_skipWs_ge hge hc hk))

theorem jsonLexAux_tokenizeFrom_none {bs : Json.Bytes} {i : Nat}
    (hj : skipWs bs i < bs.length) (htk : tokenAt bs (skipWs bs i) = none) :
    tokenizeFrom bs i = none := by
  rw [tokenizeFrom.eq_1, if_pos hj, htk]

theorem jsonLexAux_tokenizeFrom_cons_inv {bs : Json.Bytes} {i : Nat} {tk : Json.Token}
    {tail : List Json.Token} (hj : skipWs bs i < bs.length)
    (htk : tokenAt bs (skipWs bs i) = some tk)
    (h : tokenizeFrom bs i = some (tk :: tail)) :
    tokenizeFrom bs tk.stop = some tail := by
  rw [tokenizeFrom.eq_1, if_pos hj, htk, Option.map_eq_some_iff] at h
  obtain ⟨rest, hrest, hcons⟩ := h
  have hrest' : rest = tail := by injection hcons
  rwa [hrest'] at hrest

theorem jsonLexAux_reconstruct {bs : Json.Bytes} :
    ∀ (fuel i : Nat), bs.length + 1 ≤ fuel + i → i ≤ bs.length →
      tokenizeFrom bs i = none ∨ tokenizeFrom bs i = some (refLexAux bs fuel i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hge hi
    exfalso
    omega
  | succ fuel ih =>
    intro i hge hi
    by_cases hj : skipWs bs i < bs.length
    · by_cases htkne : tokenAt bs (skipWs bs i) = none
      · have htok : tokenizeFrom bs i = none := jsonLexAux_tokenizeFrom_none hj htkne
        have hlex0 : refLexAux bs (fuel + 1) i = [] :=
          jsonLexAux_refLexAux_none bs fuel i hj htkne
        rw [htok, hlex0]
        exact Or.inl rfl
      · obtain ⟨tk, htkSome⟩ : ∃ tk, tokenAt bs (skipWs bs i) = some tk := by
          cases h : tokenAt bs (skipWs bs i) with
          | none => exact absurd h htkne
          | some tk => exact ⟨tk, rfl⟩
        rw [jsonLexAux_refLexAux_some bs fuel i tk hj htkSome]
        have hstop := tokenAt_stop_bounds htkSome
        have hge' : bs.length + 1 ≤ fuel + tk.stop := by
          have hile : i < tk.stop := by
            have hge2 := skipWs_ge bs i
            omega
          omega
        rcases ih tk.stop hge' hstop.2 with h | h
        · refine Or.inl ?_
          rw [tokenizeFrom_step bs hj htkSome, h]
          rfl
        · refine Or.inr ?_
          rw [tokenizeFrom_step bs hj htkSome, h]
          rfl
    · have htok : tokenizeFrom bs i = some [] :=
        jsonLexAux_tokenizeFrom_all_space (Nat.le_of_not_lt hj)
      have hlex0 : refLexAux bs (fuel + 1) i = [] := jsonLexAux_refLexAux_nil bs fuel i hj
      rw [htok, hlex0]
      exact Or.inr rfl

/-! ### The reference status and count in each exit case -/

theorem jsonLexAux_refLexStatus_ok {bs : Json.Bytes} {cap : Nat}
    (hc : ¬ fullRefMaxTokens cap < (refLex bs).length) (ht : Walk.tokenize bs ≠ none) :
    refLexStatus bs cap = .ok := by
  unfold refLexStatus
  rw [if_neg hc, if_neg ht]

theorem jsonLexAux_refLexStatus_invalid {bs : Json.Bytes} {cap : Nat}
    (hc : ¬ fullRefMaxTokens cap < (refLex bs).length) (ht : Walk.tokenize bs = none) :
    refLexStatus bs cap = .invalid := by
  unfold refLexStatus
  rw [if_neg hc, if_pos ht]

theorem jsonLexAux_refLexStatus_cap {bs : Json.Bytes} {cap : Nat}
    (hc : fullRefMaxTokens cap < (refLex bs).length) :
    refLexStatus bs cap = .outOfCapacity := by
  unfold refLexStatus
  rw [if_pos hc]

theorem jsonLexAux_refLexCount_eq {bs : Json.Bytes} {cap k : Nat}
    (hlen : (refLex bs).length = k) (hk : k ≤ fullRefMaxTokens cap) :
    refLexCount bs cap = k := by
  unfold refLexCount
  rw [hlen]
  exact Nat.min_eq_left hk

/-! ### Taking one more token -/

theorem jsonLexAux_take_succ {l : List Json.Token} {k : Nat} {tk : Json.Token}
    {tail : List Json.Token} (h : l = l.take k ++ tk :: tail) :
    l = l.take (k + 1) ++ tail := by
  have hk : k < l.length := by
    by_cases hlt : k < l.length
    · exact hlt
    · exfalso
      have hge : l.length ≤ k := Nat.le_of_not_lt hlt
      have htake : l.take k = l := List.take_of_length_le hge
      have hlen := congrArg List.length h
      rw [htake, List.length_append, List.length_cons] at hlen
      omega
  have hlenA : (l.take k).length = k := by
    rw [List.length_take]
    exact Nat.min_eq_left (Nat.le_of_lt hk)
  have hget : l.get? k = some tk := by
    have hq := congrArg (fun x => x.get? k) h
    rw [hq]
    change (List.take k l ++ tk :: tail)[k]? = some tk
    rw [List.getElem?_append_right (l₁ := l.take k) (l₂ := tk :: tail) (i := k)
      (by rw [hlenA]; exact Nat.le_refl k)]
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), Nat.sub_self]
    simp
  obtain ⟨hk', hEq⟩ := List.getElem?_eq_some_iff.mp (by simpa [List.get?] using hget)
  have htake : l.take (k + 1) = l.take k ++ [tk] := by
    rw [List.take_succ_eq_append_getElem hk', hEq]
  rw [htake]
  simp only [List.append_assoc, List.singleton_append]
  exact h

/-! ### Encoding a record word -/

theorem jsonLexAux_encodeRecord_eq {tk : Json.Token} {i : Nat} :
    encodeRecord tk.kind i tk.stop =
      kindTag tk.kind + i * 16 + tk.stop * 17179869184 := by
  rw [encodeRecord_form, mul16_form, show (2 : Nat) ^ 34 = 17179869184 from rfl]
  omega

/-! ### The tape precondition and the record prefix survive a store -/

theorem jsonLexAux_inBounds_bounds {m : Mem} {tb : Block} {o len : Nat}
    (h : m.inBounds tb o len = true) :
    ∃ blk : Alloc, m.blocks tb = some blk ∧ o + len ≤ blk.size := by
  unfold Mem.inBounds at h
  cases hb : m.blocks tb with
  | none => rw [hb] at h; simp at h
  | some blk => rw [hb] at h; exact ⟨blk, rfl, of_decide_eq_true h⟩

theorem jsonLexAux_rec_pre_store {m : Mem} {tb : Block} {to' cap o : Nat} {blk : Alloc}
    {w : Int} (hrec : jsonTapeRecordsPre m tb to' cap) (hblk : m.blocks tb = some blk) :
    jsonTapeRecordsPre (storedU64 m blk tb o w) tb to' cap := by
  intro q hq2 hqc
  obtain ⟨hin, hw⟩ := hrec q hq2 hqc
  have hblk' : (storedU64 m blk tb o w).blocks tb =
      some (blk.writeRange o (Chunk.encode .u64 (.int w))) := by
    show (if tb = tb then _ else _) = some _
    exact if_pos rfl
  refine ⟨?_, ?_⟩
  · have h1 : to' + 8 * q + 8 ≤ blk.size := by
      simpa [Mem.inBounds, hblk] using hin
    unfold Mem.inBounds
    rw [hblk']
    change decide (to' + 8 * q + 8 ≤ (blk.writeRange o (Chunk.encode .u64 (.int w))).size) = true
    rw [Alloc.writeRange_size, decide_eq_true_eq]
    exact h1
  · have h1 : blk.canWrite (to' + 8 * q) 8 = true := by
      simpa [Mem.writable, hblk] using hw
    unfold Mem.writable
    rw [hblk']
    change (blk.writeRange o (Chunk.encode .u64 (.int w))).canWrite (to' + 8 * q) 8 = true
    rw [Alloc.canWrite_writeRange]
    exact h1

theorem jsonLexAux_bytes_store {db tb : Block} {do' to' n cap k : Nat} {bs : Json.Bytes}
    {m : Mem} {blk : Alloc} {w : Int}
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hblk : m.blocks tb = some blk)
    (hlen : n = bs.length)
    (hdis : db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16)
    (hk2 : 2 + k < cap) :
    (Assertion.bytes db do' bs).holds (storedU64 m blk tb (to' + 8 * (2 + k)) w) := by
  intro i hi
  have hcell := hbytes i hi
  by_cases hne : db = tb
  · subst hne
    rw [storedU64_cell_same_out hblk ?_]
    exact hcell
    rcases hdis with h | h | h
    · exact absurd rfl h
    · have hmul : 8 * (2 + k) + 8 ≤ 8 * cap := by
        have hle : 3 + k ≤ cap := by omega
        calc 8 * (2 + k) + 8 = 8 * (3 + k) := by omega
          _ ≤ 8 * cap := Nat.mul_le_mul_left 8 hle
      have h3 : to' + 8 * (2 + k) + 8 ≤ do' := by
        have h4 : to' + (8 * (2 + k) + 8) ≤ to' + 8 * cap := Nat.add_le_add_left hmul to'
        have h5 : to' + 8 * (2 + k) + 8 = to' + (8 * (2 + k) + 8) := Nat.add_assoc _ _ _
        rw [h5]
        exact Nat.le_trans h4 h
      intro hc
      obtain ⟨h1, h2⟩ := hc
      have hle := Nat.le_add_right do' i
      exact absurd h2 (Nat.not_lt.mpr (Nat.le_trans h3 hle))
    · have hin : i < n := by rw [hlen]; exact hi
      have ho : to' + 16 ≤ to' + 8 * (2 + k) := by
        have h16 : 16 ≤ 8 * (2 + k) := by omega
        exact Nat.add_le_add_left h16 to'
      intro hc
      obtain ⟨h1, h2⟩ := hc
      have hlt1 : do' + i < do' + n := Nat.add_lt_add_left hin do'
      have hle1 : do' + n ≤ to' + 16 := h
      have hle3 : to' + 8 * (2 + k) ≤ do' + i := h1
      exact absurd (Nat.lt_of_lt_of_le hlt1 (Nat.le_trans hle1 ho)) (Nat.not_lt.mpr hle3)
  · rw [storedU64_cell_other hne]
    exact hcell

theorem jsonLexAux_frame_store_ext {m0 m : Mem} {tb : Block} {base k : Nat} {blk : Alloc}
    {w : Int} (hframe : jsonFrame m0 m tb base (8 * k)) (hblk : m.blocks tb = some blk) :
    jsonFrame m0 (storedU64 m blk tb (base + 8 * k) w) tb base (8 * (k + 1)) := by
  refine ⟨?_, ?_⟩
  · intro b hb
    rw [storedU64_blocks_other hb]
    exact hframe.1 b hb
  · intro j hj
    have hout : ¬ (base + 8 * k ≤ j ∧ j < base + 8 * k + 8) := by
      intro hc
      exact hj (by constructor <;> omega)
    rw [storedU64_cell_same_out hblk hout]
    exact hframe.2 j (by intro hc; exact hj (by constructor <;> omega))

theorem jsonLexAux_take_succ_eq {toks : List Json.Token} {k : Nat} {tk : Json.Token}
    (hget : toks.get? k = some tk) : toks.take (k + 1) = toks.take k ++ [tk] := by
  obtain ⟨hk, hEq⟩ := List.getElem?_eq_some_iff.mp (by simpa [List.get?] using hget)
  rw [List.take_succ_eq_append_getElem hk, hEq]

theorem jsonLexAux_tapeRecords_store {m : Mem} {tb : Block} {base k : Nat}
    {toks : List Json.Token} {tk : Json.Token} {blk : Alloc} {w : Int}
    (htape : tapeRecords m tb base (toks.take k))
    (hget : toks.get? k = some tk)
    (hblk : m.blocks tb = some blk)
    (hinb : base + 8 * k + 8 ≤ blk.size)
    (hal : (base + 8 * k) % 8 = 0)
    (hw0 : 0 ≤ w) (hw64 : w < 2 ^ 64)
    (hval : w = (encodeRecord tk.kind tk.start tk.stop : Int)) :
    tapeRecords (storedU64 m blk tb (base + 8 * k) w) tb base (toks.take (k + 1)) := by
  intro j tj hj
  have hjlen : j < (toks.take (k + 1)).length :=
    (List.getElem?_eq_some_iff.mp (by simpa [List.get?] using hj)).1
  have hklen : k < toks.length :=
    (List.getElem?_eq_some_iff.mp (by simpa [List.get?] using hget)).1
  have hjlt : j < k + 1 := by
    have := hjlen
    rw [List.length_take] at this
    omega
  have hlenk : (toks.take k).length = k := by
    rw [List.length_take]
    omega
  rw [jsonLexAux_take_succ_eq hget] at hj
  by_cases hjk : j < k
  · have hj' : (toks.take k).get? j = some tj := by
      rw [get?_append_singleton_left _ _ (by rw [hlenk]; exact hjk)] at hj
      exact hj
    have hold := htape j tj hj'
    have hdisj : base + 8 * j + Chunk.size .u64 ≤ base + 8 * k := by
      have h8 : Chunk.size .u64 = 8 := rfl
      rw [h8]
      have hmul := Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hjk)
      have hsum : base + 8 * (j + 1) ≤ base + 8 * k := Nat.add_le_add_left hmul base
      have heq : base + 8 * j + 8 = base + 8 * (j + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      rw [heq]
      exact hsum
    rw [storedU64_load_disjoint (c := .u64) (o' := base + 8 * j) hblk (Or.inl hdisj)]
    exact hold
  · have hjeq : j = k := by omega
    rw [hjeq] at hj ⊢
    have hj' : (toks.take k ++ [tk]).get? (toks.take k).length = some tj := by
      rw [hlenk]
      exact hj
    rw [get?_append_singleton_length] at hj'
    have htj : tj = tk := (Option.some.inj hj').symm
    subst htj
    rw [storedU64_load hblk hinb hal hw0 hw64, hval]

/-! ### The record-pass statements -/

noncomputable def jsonLexAux_scanCall : Stmt :=
  .extern scanTokenKernel [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "r")

def jsonLexAux_zeroCond : Expr := .cmp .eq (.var "r" .u64) (.const (.int 0) .u64)

def jsonLexAux_capCond : Expr :=
  .cmp .ge (.arith .add (.var "k" .u64) (.const (.int 2) .u64) .u64) (.var "cap" .u64)

def jsonLexAux_zeroBranch : Stmt :=
  .ret (some (.arith .add
    (.arith .mul (.var "k" .u64) (.const (.int 16) .u64) .u64)
    (.const (.int 1) .u64) .u64))

def jsonLexAux_capBranch : Stmt :=
  .ret (some (.arith .add
    (.arith .mul (.var "k" .u64) (.const (.int 16) .u64) .u64)
    (.const (.int 4) .u64) .u64))

def jsonLexAux_zeroTest : Stmt := .ite jsonLexAux_zeroCond jsonLexAux_zeroBranch .skip

def jsonLexAux_capTest : Stmt := .ite jsonLexAux_capCond jsonLexAux_capBranch .skip

def jsonLexAux_recordWord : Expr :=
  .arith .add (.arith .add
      (.arith .mod (.var "r" .u64) (.const (.int 16) .u64) .u64)
      (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) .u64)
    (.arith .mul (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64)
      (.const (.int 17179869184) .u64) .u64) .u64

def jsonLexAux_recordStore : Stmt :=
  .assign (.index (.var "tape" (.ptr .u64))
      (.arith .add (.const (.int 2) .u64) (.var "k" .u64) .u64) .u64)
    jsonLexAux_recordWord

def jsonLexAux_incK : Stmt :=
  .assign (.local "k") (.arith .add (.var "k" .u64) (.const (.int 1) .u64) .u64)

def jsonLexAux_setI : Stmt :=
  .assign (.local "i") (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64)

noncomputable def jsonLexAux_afterScan : Stmt :=
  .seq jsonLexAux_zeroTest
    (.seq jsonLexAux_capTest
      (.seq jsonLexAux_recordStore
        (.seq jsonLexAux_incK (.seq jsonLexAux_setI .skip))))

noncomputable def jsonLexAux_scanSeq : Stmt := .seq jsonLexAux_scanCall jsonLexAux_afterScan

noncomputable def jsonLexAux_scanBody : Stmt :=
  .seq (.while parserWsCond parserWsBody)
    (.ite jsonLexAux_outerCond jsonLexAux_scanSeq .skip)

/-! ### Arithmetic evaluation helpers -/

private theorem jsonLexAux_eval_u64_add (env : Env) (m : Mem) (a b : Expr) (x y : Nat)
    (hx : evalExpr env m a = .ok (.int (x : Int)))
    (hy : evalExpr env m b = .ok (.int (y : Int)))
    (hx64 : x < 2 ^ 64) (hy64 : y < 2 ^ 64) (hs : x + y < 2 ^ 64) :
    evalExpr env m (.arith .add a b .u64) = .ok (.int ((x + y : Nat) : Int)) := by
  have h := eval_u64_add env m a b (x : Int) (y : Int) hx hy (by omega)
    (by exact_mod_cast hx64) (by omega) (by exact_mod_cast hy64)
  have h' : ((x : Int) + (y : Int)) % 2 ^ 64 = ((x + y : Nat) : Int) := by
    rw [Int.natCast_add]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hs)
  rwa [h'] at h

private theorem jsonLexAux_eval_u64_mul (env : Env) (m : Mem) (a b : Expr) (x y : Nat)
    (hx : evalExpr env m a = .ok (.int (x : Int)))
    (hy : evalExpr env m b = .ok (.int (y : Int)))
    (hx64 : x < 2 ^ 64) (hy64 : y < 2 ^ 64) (hs : x * y < 2 ^ 64) :
    evalExpr env m (.arith .mul a b .u64) = .ok (.int ((x * y : Nat) : Int)) := by
  have hx0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
  have hy0 : (0 : Int) ≤ (y : Int) := Int.natCast_nonneg y
  have hcx : (x : Int) % (2 ^ 64 : Int) = (x : Int) := Int.emod_eq_of_lt hx0 (by exact_mod_cast hx64)
  have hcy : (y : Int) % (2 ^ 64 : Int) = (y : Int) := Int.emod_eq_of_lt hy0 (by exact_mod_cast hy64)
  have hfin : ((x : Int) * (y : Int)) % (2 ^ 64 : Int) = ((x * y : Nat) : Int) := by
    rw [Int.natCast_mul]
    exact Int.emod_eq_of_lt (Int.mul_nonneg hx0 hy0) (by exact_mod_cast hs)
  have hval : Val.arith .u64 .mul (.int (x : Int)) (.int (y : Int)) =
      .ok (.int ((x * y : Nat) : Int)) := by
    simp only [Val.arith, Val.ofSigned, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize,
      Bool.false_eq_true, if_false, hcx, hcy, hfin]
  rw [show evalExpr env m (.arith .mul a b .u64) = (match evalExpr env m a with
      | .error f => .error f
      | .ok va => match evalExpr env m b with
        | .error f => .error f
        | .ok vb => Val.arith .u64 .mul va vb) from rfl]
  rw [hx, hy]
  simp [hval]

private theorem jsonLexAux_eval_u64_div (env : Env) (m : Mem) (a b : Expr) (x y : Nat)
    (hx : evalExpr env m a = .ok (.int (x : Int)))
    (hy : evalExpr env m b = .ok (.int (y : Int)))
    (hx64 : x < 2 ^ 64) (hy64 : y < 2 ^ 64) (hy0 : y ≠ 0) :
    evalExpr env m (.arith .div a b .u64) = .ok (.int ((x / y : Nat) : Int)) := by
  have hx0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
  have hcx : (x : Int) % (2 ^ 64 : Int) = (x : Int) := Int.emod_eq_of_lt hx0 (by exact_mod_cast hx64)
  have hcy : (y : Int) % (2 ^ 64 : Int) = (y : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg y) (by exact_mod_cast hy64)
  have hyne : ¬ ((y : Int) % (2 ^ 64 : Int) = 0) := by
    rw [hcy]
    exact_mod_cast hy0
  have hsign : ¬ (Ty.isSigned .u64 = true ∧ (x : Int) % (2 ^ 64 : Int) = -2 ^ 63 ∧
      (y : Int) % (2 ^ 64 : Int) = -1) := by
    simp [Ty.isSigned]
  have htdiv : (x : Int).tdiv (y : Int) = (x : Int) / (y : Int) :=
    Int.tdiv_eq_ediv_of_nonneg hx0
  have hfin : ((x : Int) / (y : Int)) % (2 ^ 64 : Int) = ((x / y : Nat) : Int) := by
    rw [Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (Int.natCast_nonneg y)) (by
      have h1 : (x : Int) / (y : Int) ≤ (x : Int) := Int.ediv_le_self (y : Int) hx0
      have h2 : (x : Int) < 2 ^ 64 := by exact_mod_cast hx64
      omega)]
    exact (Int.natCast_ediv x y).symm
  have hyne2 : ¬ ((y : Int) = 0) := by exact_mod_cast hy0
  have hval : Val.arith .u64 .div (.int (x : Int)) (.int (y : Int)) =
      .ok (.int ((x / y : Nat) : Int)) := by
    simp only [Val.arith, Val.ofSigned, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize,
      Bool.false_eq_true, if_false, false_and, hcx, hcy, hyne2, htdiv, hfin]
  rw [show evalExpr env m (.arith .div a b .u64) = (match evalExpr env m a with
      | .error f => .error f
      | .ok va => match evalExpr env m b with
        | .error f => .error f
        | .ok vb => Val.arith .u64 .div va vb) from rfl]
  rw [hx, hy]
  simp [hval]

/-- The lexer's packed return value `k * 16 + c`. -/
private theorem jsonLexAux_eval_k16_add (env : Env) (m : Mem) (k c : Nat)
    (hk : evalExpr env m (.var "k" .u64) = .ok (.int (k : Int)))
    (hk16 : k * 16 < 2 ^ 64) (hs : k * 16 + c < 2 ^ 64) (hc : c < 16) :
    evalExpr env m
        (.arith .add
          (.arith .mul (.var "k" .u64) (.const (.int 16) .u64) .u64)
          (.const (.int c) .u64) .u64) =
      .ok (.int ((k * 16 + c : Nat) : Int)) := by
  have hmul := jsonLexAux_eval_u64_mul env m (.var "k" .u64) (.const (.int 16) .u64) k 16
    hk (by simp [evalExpr]) (by omega) (by decide) hk16
  exact jsonLexAux_eval_u64_add env m _ _ (k * 16) c hmul (by simp [evalExpr])
    (by omega) (by omega) hs

/-! ### Condition evaluation -/

theorem jsonLexAux_zero_cond {env : Env} {m : Mem} {rd : Nat}
    (hr : env "r" = some (.int (rd : Int))) :
    evalCond env m jsonLexAux_zeroCond = .ok (decide (rd = 0)) := by
  simpa [jsonLexAux_zeroCond] using evalCond_eq_const env m "r" rd 0 hr

theorem jsonLexAux_cap_cond_true {env : Env} {m : Mem} {k cap : Nat}
    (hk : env "k" = some (.int (k : Int))) (hcap : env "cap" = some (.int (cap : Int)))
    (hk64 : k + 2 < 2 ^ 64) (hcap64 : cap < 2 ^ 64) (hge : cap ≤ k + 2) :
    evalCond env m jsonLexAux_capCond = .ok true := by
  have hadd : evalExpr env m (.arith .add (.var "k" .u64) (.const (.int 2) .u64) .u64) =
      .ok (.int ((k + 2 : Nat) : Int)) :=
    jsonLexAux_eval_u64_add env m _ _ k 2 (by simp [evalExpr, hk]) (by simp [evalExpr])
      (by omega) (by decide) hk64
  have hcapE : evalExpr env m (.var "cap" .u64) = .ok (.int (cap : Int)) := by
    simp [evalExpr, hcap]
  have hcmp : evalExpr env m jsonLexAux_capCond = .ok (.int 1) := by
    simp only [jsonLexAux_capCond]
    rw [show evalExpr env m
        (.cmp .ge (.arith .add (.var "k" .u64) (.const (.int 2) .u64) .u64)
          (.var "cap" .u64)) =
      (match evalExpr env m (.arith .add (.var "k" .u64) (.const (.int 2) .u64) .u64) with
        | .error f => .error f
        | .ok va => match evalExpr env m (.var "cap" .u64) with
          | .error f => .error f
          | .ok vb => Val.compare .u64 .ge va vb) from rfl]
    rw [hadd, hcapE]
    simp [Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize,
      nat_mod_2_64 (k + 2) hk64, nat_mod_2_64 cap hcap64]
    change (↑k + 2 : Int) % (2 ^ 64 : Int) ≥ (↑cap : Int) % (2 ^ 64 : Int)
    have hcast : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by push_cast; rfl
    rw [← hcast, nat_mod_2_64 (k + 2) hk64, nat_mod_2_64 cap hcap64]
    exact_mod_cast hge
  simp [evalCond, hcmp, Val.truthy]

theorem jsonLexAux_cap_cond_false {env : Env} {m : Mem} {k cap : Nat}
    (hk : env "k" = some (.int (k : Int))) (hcap : env "cap" = some (.int (cap : Int)))
    (hk64 : k + 2 < 2 ^ 64) (hcap64 : cap < 2 ^ 64) (hlt : k + 2 < cap) :
    evalCond env m jsonLexAux_capCond = .ok false := by
  have hadd : evalExpr env m (.arith .add (.var "k" .u64) (.const (.int 2) .u64) .u64) =
      .ok (.int ((k + 2 : Nat) : Int)) :=
    jsonLexAux_eval_u64_add env m _ _ k 2 (by simp [evalExpr, hk]) (by simp [evalExpr])
      (by omega) (by decide) hk64
  have hcapE : evalExpr env m (.var "cap" .u64) = .ok (.int (cap : Int)) := by
    simp [evalExpr, hcap]
  have hcmp : evalExpr env m jsonLexAux_capCond = .ok (.int 0) := by
    simp only [jsonLexAux_capCond]
    rw [show evalExpr env m
        (.cmp .ge (.arith .add (.var "k" .u64) (.const (.int 2) .u64) .u64)
          (.var "cap" .u64)) =
      (match evalExpr env m (.arith .add (.var "k" .u64) (.const (.int 2) .u64) .u64) with
        | .error f => .error f
        | .ok va => match evalExpr env m (.var "cap" .u64) with
          | .error f => .error f
          | .ok vb => Val.compare .u64 .ge va vb) from rfl]
    rw [hadd, hcapE]
    simp [Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize,
      nat_mod_2_64 (k + 2) hk64, nat_mod_2_64 cap hcap64]
    change (↑k + 2 : Int) % (2 ^ 64 : Int) < (↑cap : Int) % (2 ^ 64 : Int)
    have hcast : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by push_cast; rfl
    rw [← hcast, nat_mod_2_64 (k + 2) hk64, nat_mod_2_64 cap hcap64]
    exact_mod_cast hlt
  simp [evalCond, hcmp, Val.truthy]

/-! ### The record word's value -/

private theorem jsonLexAux_record_word_eval {env : Env} {m : Mem} {rd i : Nat}
    {tk : Json.Token}
    (hi : env "i" = some (.int (i : Int))) (hr : env "r" = some (.int (rd : Int)))
    (hmod : rd % 16 = kindTag tk.kind) (hdiv : rd / 16 = tk.stop)
    (hrd64 : rd < 2 ^ 64) (hi8 : i < 2 ^ 30) (hstop8 : tk.stop < 2 ^ 30)
    (hid : i = tk.start) :
    evalExpr env m jsonLexAux_recordWord =
      .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hk16 : kindTag tk.kind < 16 := kindTag_lt tk.kind
  have hmodlt : rd % 16 < 2 ^ 64 := by
    have := Nat.mod_lt rd (by decide : 0 < 16)
    omega
  have himul : i * 16 < 2 ^ 64 := by omega
  have hadd1b : rd % 16 + i * 16 < 2 ^ 64 := by omega
  have hdivB : (rd / 16) * 17179869184 < 2 ^ 64 := by
    rw [hdiv]
    omega
  have hsumB : rd % 16 + i * 16 + (rd / 16) * 17179869184 < 2 ^ 64 := by
    rw [hmod, hdiv]
    omega
  have hvarI : evalExpr env m (.var "i" .u64) = .ok (.int (i : Int)) := by
    simp [evalExpr, hi]
  have hvarR : evalExpr env m (.var "r" .u64) = .ok (.int (rd : Int)) := by
    simp [evalExpr, hr]
  have hc16 : evalExpr env m (.const (.int 16) .u64) = .ok (.int 16) := by simp [evalExpr]
  have hcB : evalExpr env m (.const (.int 17179869184) .u64) =
      .ok (.int 17179869184) := by simp [evalExpr]
  have hmodE : evalExpr env m (.arith .mod (.var "r" .u64) (.const (.int 16) .u64) .u64) =
      .ok (.int ((rd % 16 : Nat) : Int)) :=
    eval_u64_mod16 env m (.var "r" .u64) rd (by simp [evalExpr, hr]) hrd64
  have hmulI : evalExpr env m (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) =
      .ok (.int ((i * 16 : Nat) : Int)) :=
    jsonLexAux_eval_u64_mul env m _ _ i 16 hvarI hc16 hi64 (by decide) himul
  have hadd1 : evalExpr env m
      (.arith .add (.arith .mod (.var "r" .u64) (.const (.int 16) .u64) .u64)
        (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) .u64) =
      .ok (.int (((rd % 16) + i * 16 : Nat) : Int)) :=
    jsonLexAux_eval_u64_add env m _ _ (rd % 16) (i * 16) hmodE hmulI
      hmodlt himul hadd1b
  have hdivE : evalExpr env m (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64) =
      .ok (.int ((rd / 16 : Nat) : Int)) :=
    jsonLexAux_eval_u64_div env m _ _ rd 16 hvarR hc16 hrd64 (by decide) (by decide)
  have hmulB : evalExpr env m
      (.arith .mul (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64)
        (.const (.int 17179869184) .u64) .u64) =
      .ok (.int (((rd / 16) * 17179869184 : Nat) : Int)) :=
    jsonLexAux_eval_u64_mul env m _ _ (rd / 16) 17179869184 hdivE hcB
      (by omega) (by decide) hdivB
  have hsum : evalExpr env m jsonLexAux_recordWord =
      .ok (.int (((rd % 16) + i * 16 + (rd / 16) * 17179869184 : Nat) : Int)) := by
    have h := jsonLexAux_eval_u64_add env m _ _
      ((rd % 16) + i * 16) ((rd / 16) * 17179869184) hadd1 hmulB
      hadd1b hdivB hsumB
    simpa [jsonLexAux_recordWord, Nat.add_assoc] using h
  rw [hsum, hmod, hdiv, hid, ← jsonLexAux_encodeRecord_eq]

/-! ### Single statements of the record pass -/

theorem jsonLexAux_scanCall_steps {db tb : Block} {do' to' : Offset} {j n cap k r : Nat}
    {m : Mem} {bs : Json.Bytes} (K : Cont)
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hj : j ≤ n) (hlen : n = bs.length) (h8 : n < 2 ^ 30) :
    Steps ⟨jsonLexAux_lexEnv db tb do' to' j n cap k r, m,
        jsonLexAux_scanCall, .seq jsonLexAux_afterScan K⟩
      ⟨jsonLexAux_lexEnv db tb do' to' j n cap k (scanTokenWord bs j), m,
        jsonLexAux_afterScan, K⟩ := by
  have hargsE : evalExprs (jsonLexAux_lexEnv db tb do' to' j n cap k r) m
      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] =
      .ok [.ptr db do', .int (j : Int), .int (n : Int)] := by
    simp [evalExprs, evalExpr, jsonLexAux_lexEnv_data, jsonLexAux_lexEnv_i, jsonLexAux_lexEnv_n]
  have hpre : scanTokenPre [.ptr db do', .int (j : Int), .int (n : Int)] m :=
    ⟨db, do', j, n, bs, rfl, hj, hlen, h8, hbytes⟩
  obtain ⟨v, mpost, hpost, hstep⟩ :=
    extern_step_ofContract (f := scanTokenFunc) (c := scanTokenContract)
      (h := scanToken_totalCorrect) (env := jsonLexAux_lexEnv db tb do' to' j n cap k r)
      (m := m) (args := [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64])
      (dest := some "r") (k := .seq jsonLexAux_afterScan K) hargsE hpre
  obtain ⟨b, o, i', n', bs', hargsP, hlenP, hbytesP, hmp, hv⟩ := hpost
  simp only [List.cons.injEq, and_true] at hargsP
  obtain ⟨e1, e2, e3⟩ := hargsP
  injection e1 with hb ho
  injection e2 with hi'
  injection e3 with hn'
  subst hb; subst ho
  have hi'' : j = i' := by exact_mod_cast hi'
  have hn'' : n = n' := by exact_mod_cast hn'
  subst hi''; subst hn''
  have hb' : bs' = bs := (bytes_unique hlen.symm hlenP.symm hbytes hbytesP).symm
  subst hb'
  rw [hmp, hv] at hstep
  refine Steps.step ?_ (Steps.refl _)
  simpa [jsonLexAux_scanCall, scanTokenKernel, finish, bindDest, jsonLexAux_lexEnv_update_r]
    using hstep

theorem jsonLexAux_incK_step {db tb : Block} {do' to' : Offset} {i n cap k r : Nat}
    {m : Mem} {rest : Stmt} {K : Cont} (hk64 : k + 1 < 2 ^ 64) :
    Step ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m, jsonLexAux_incK, .seq rest K⟩
      (.step ⟨jsonLexAux_lexEnv db tb do' to' i n cap (k + 1) r, m, rest, K⟩) := by
  have he : evalExpr (jsonLexAux_lexEnv db tb do' to' i n cap k r) m
      (.arith .add (.var "k" .u64) (.const (.int 1) .u64) .u64) =
      .ok (.int ((k + 1 : Nat) : Int)) :=
    jsonLexAux_eval_u64_add _ m _ _ k 1 (by simp [evalExpr, jsonLexAux_lexEnv_k])
      (by simp [evalExpr]) (by omega) (by decide) hk64
  have h := Step.assignLocal (x := "k") (k := .seq rest K) he (Resume.seq _ _ _ _)
  rw [jsonLexAux_lexEnv_update_k] at h
  exact h

theorem jsonLexAux_setI_step {db tb : Block} {do' to' : Offset} {i n cap k r : Nat}
    {m : Mem} {rest : Stmt} {K : Cont} (hrd64 : r < 2 ^ 64) :
    Step ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m, jsonLexAux_setI, .seq rest K⟩
      (.step ⟨jsonLexAux_lexEnv db tb do' to' (r / 16) n cap k r, m, rest, K⟩) := by
  have hvarR : evalExpr (jsonLexAux_lexEnv db tb do' to' i n cap k r) m (.var "r" .u64) =
      .ok (.int (r : Int)) := by simp [evalExpr, jsonLexAux_lexEnv_r]
  have hc16 : evalExpr (jsonLexAux_lexEnv db tb do' to' i n cap k r) m
      (.const (.int 16) .u64) = .ok (.int 16) := by simp [evalExpr]
  have he : evalExpr (jsonLexAux_lexEnv db tb do' to' i n cap k r) m
      (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64) =
      .ok (.int ((r / 16 : Nat) : Int)) :=
    jsonLexAux_eval_u64_div _ m _ _ r 16 hvarR hc16 hrd64 (by decide) (by decide)
  have h := Step.assignLocal (x := "i") (k := .seq rest K) he (Resume.seq _ _ _ _)
  rw [jsonLexAux_lexEnv_update_i] at h
  exact h

theorem jsonLexAux_storeLValue {db tb : Block} {do' to' : Offset} {j n cap k r : Nat}
    {m : Mem} {blk : Alloc} (hblk : m.blocks tb = some blk)
    (hin : to' + 8 * (2 + k) + 8 ≤ blk.size)
    (h2k64 : 2 + k < 2 ^ 64) (hal : to' % 8 = 0)
    (hw : blk.canWrite (to' + 8 * (2 + k)) 8 = true) {w : Int} (h1 : w < 2 ^ 64) :
    storeLValue (jsonLexAux_lexEnv db tb do' to' j n cap k r) m
      (.index (.var "tape" (.ptr .u64))
        (.arith .add (.const (.int 2) .u64) (.var "k" .u64) .u64) .u64)
      (.int w) = .ok (storedU64 m blk tb (to' + 8 * (2 + k)) w) := by
  have htape : evalExpr (jsonLexAux_lexEnv db tb do' to' j n cap k r) m
      (.var "tape" (.ptr .u64)) = .ok (.ptr tb to') := by
    simp [evalExpr, jsonLexAux_lexEnv_tape]
  have hidx : evalExpr (jsonLexAux_lexEnv db tb do' to' j n cap k r) m
      (.arith .add (.const (.int 2) .u64) (.var "k" .u64) .u64) =
      .ok (.int ((2 + k : Nat) : Int)) :=
    jsonLexAux_eval_u64_add _ m _ _ 2 k (by simp [evalExpr])
      (by simp [evalExpr, jsonLexAux_lexEnv_k]) (by decide) (by omega) (by omega)
  have hint : Ty.interpret .u64 ((2 + k : Nat) : Int) = ((2 + k : Nat) : Int) :=
    interpret_u64_of_lt h2k64
  have hin' : to' + (2 + k) * Ty.sizeOf .u64 ≤ blk.size := by
    rw [show Ty.sizeOf .u64 = 8 from rfl, Nat.mul_comm (2 + k) 8]
    exact Nat.le_trans (Nat.le_add_right (to' + 8 * (2 + k)) 8) hin
  have hq8 : to' + (2 + k) * Ty.sizeOf .u64 = to' + 8 * (2 + k) := by
    rw [show Ty.sizeOf .u64 = 8 from rfl, Nat.mul_comm (2 + k) 8]
  have haddr := evalAddr_index_scale (jsonLexAux_lexEnv db tb do' to' j n cap k r) m
    (.var "tape" (.ptr .u64)) (.arith .add (.const (.int 2) .u64) (.var "k" .u64) .u64) .u64
    tb to' (2 + k) blk htape hidx hint hblk hin'
  rw [hq8] at haddr
  have hal' : (to' + 8 * (2 + k)) % 8 = 0 := by
    rw [Nat.add_mod, hal]
    have h8 : (8 * (2 + k)) % 8 = 0 := Nat.mul_mod_right 8 (2 + k)
    rw [h8]
  simp [storeLValue, haddr, LValue.ty, Chunk.ofTy?, storeU64_eq_stored hblk hin hal' hw]

theorem jsonLexAux_storeStep {db tb : Block} {do' to' : Offset} {j n cap k r w : Nat}
    {m : Mem} {blk : Alloc} {rest : Stmt} {K : Cont}
    (hblk : m.blocks tb = some blk)
    (hin : to' + 8 * (2 + k) + 8 ≤ blk.size)
    (h2k64 : 2 + k < 2 ^ 64) (hal : to' % 8 = 0)
    (hw : blk.canWrite (to' + 8 * (2 + k)) 8 = true)
    (hw64 : (w : Int) < 2 ^ 64)
    (he : evalExpr (jsonLexAux_lexEnv db tb do' to' j n cap k r) m jsonLexAux_recordWord =
      .ok (.int (w : Int))) :
    Step ⟨jsonLexAux_lexEnv db tb do' to' j n cap k r, m, jsonLexAux_recordStore, .seq rest K⟩
      (.step ⟨jsonLexAux_lexEnv db tb do' to' j n cap k r,
        storedU64 m blk tb (to' + 8 * (2 + k)) (w : Int), rest, K⟩) := by
  have hstore := jsonLexAux_storeLValue (db := db) (tb := tb) (do' := do') (to' := to')
    (j := j) (n := n) (cap := cap) (k := k) (r := r) hblk hin h2k64 hal hw hw64
  exact Step.assignHeap he hstore (Resume.seq _ _ _ _)

/-! ## The `json_lex` loop invariant -/

noncomputable def jsonLexAux_inv (db tb : Block) (do' to' : Offset) (n cap : Nat) (m0 : Mem)
    (bs : Json.Bytes) (fuel i k : Nat) (m : Mem) : Prop :=
  i ≤ bs.length ∧
  k ≤ i ∧
  k ≤ (refLex bs).length ∧
  k ≤ fullRefMaxTokens cap ∧
  fuel + k = bs.length + 1 ∧
  refLex bs = (refLex bs).take k ++ refLexAux bs fuel i ∧
  (Assertion.bytes db do' bs).holds m0 ∧
  (Assertion.bytes db do' bs).holds m ∧
  jsonTapeRecordsPre m tb to' cap ∧
  tapeRecords m tb (to' + 16) ((refLex bs).take k) ∧
  jsonFrame m0 m tb (to' + 16) (8 * k) ∧
  (tokenizeFrom bs i = none → Walk.tokenize bs = none) ∧
  (∀ t, tokenizeFrom bs i = some t →
    Walk.tokenize bs = some ((refLex bs).take k ++ t))

/-! ### The loop continuation and the exit shapes -/

noncomputable def jsonLexAux_loopK : Cont :=
  .loop jsonLexAux_outerCond jsonLexAux_scanBody jsonLexAux_lexK

theorem jsonLexAux_ret_halt {env : Env} {m : Mem} {e : Expr} {v : Val} {K : Cont}
    (he : evalExpr env m e = .ok v) (hK : finishRet env m K v = .ret v m) :
    HaltsTo ⟨env, m, .ret (some e), K⟩ (.ret v m) := by
  have hstep : Step ⟨env, m, .ret (some e), K⟩ (.ret v m) := by
    rw [← hK]
    exact Step.retSomeResume he (ResumeRet_finishRet env m K v)
  exact HaltsTo.ret hstep

theorem jsonLexAux_exit_k {db tb : Block} {do' to' : Offset} {i n cap k r : Nat} {m : Mem}
    (hcondF : evalCond (jsonLexAux_lexEnv db tb do' to' i n cap k r) m
      jsonLexAux_outerCond = .ok false) (hk16 : k * 16 < 2 ^ 64) :
    HaltsTo ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m, .skip, jsonLexAux_loopK⟩
      (.ret (.int ((k * 16 : Nat) : Int)) m) := by
  have he : evalExpr (jsonLexAux_lexEnv db tb do' to' i n cap k r) m
      (.arith .mul (.var "k" .u64) (.const (.int 16) .u64) .u64) =
      .ok (.int ((k * 16 : Nat) : Int)) :=
    jsonLexAux_eval_u64_mul _ m _ _ k 16 (by simp [evalExpr, jsonLexAux_lexEnv_k])
      (by simp [evalExpr]) (by omega) (by decide) hk16
  have hret : Step ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
      .ret (some (.arith .mul (.var "k" .u64) (.const (.int 16) .u64) .u64)), .stop⟩
      (.ret (.int ((k * 16 : Nat) : Int)) m) :=
    Step.retSomeResume he (ResumeRet.stop _ _ _)
  have hres : Resume (jsonLexAux_lexEnv db tb do' to' i n cap k r) m jsonLexAux_loopK
      (.step ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
        .ret (some (.arith .mul (.var "k" .u64) (.const (.int 16) .u64) .u64)), .stop⟩) :=
    Resume.loopFalse hcondF (Resume.seq _ _ _ _)
  exact HaltsTo.step (Step.skip hres) (HaltsTo.ret hret)

/-- An `if` whose condition is false runs its else-branch and then `rest`. -/
theorem jsonLexAux_iteFalse_steps {env : Env} {m : Mem} {c : Expr} {t : Stmt}
    {rest : Stmt} {K : Cont} (hcond : evalCond env m c = .ok false) :
    Steps ⟨env, m, .ite c t .skip, .seq rest K⟩ ⟨env, m, rest, K⟩ := by
  refine Steps.step (Step.iteFalse (t := t) (e := .skip) hcond) ?_
  exact Steps.step (Step.skip (Resume.seq _ _ _ _)) (Steps.refl _)

theorem jsonLexAux_setI_token_step {db tb : Block} {do' to' : Offset} {i n cap k rd : Nat}
    {m : Mem} {tk : Json.Token} {rest : Stmt} {K : Cont}
    (hrd64 : rd < 2 ^ 64) (hdiv : rd / 16 = tk.stop) :
    Step ⟨jsonLexAux_lexEnv db tb do' to' i n cap k rd, m, jsonLexAux_setI, .seq rest K⟩
      (.step ⟨jsonLexAux_lexEnv db tb do' to' tk.stop n cap k rd, m, rest, K⟩) := by
  have h := jsonLexAux_setI_step (db := db) (tb := tb) (do' := do') (to' := to')
    (i := i) (n := n) (cap := cap) (k := k) (r := rd) (m := m) (rest := rest) (K := K) hrd64
  rw [hdiv] at h
  exact h

/-! ### The postcondition in each exit case -/

theorem jsonLexAux_post_ok {db tb : Block} {do' to' n cap k : Nat} {m0 m : Mem}
    {bs : Json.Bytes} (hlen : n = bs.length)
    (hbytes : (Assertion.bytes db do' bs).holds m0)
    (hk_len : k ≤ (refLex bs).length)
    (hk_cap : k ≤ fullRefMaxTokens cap)
    (hlexEq : refLex bs = (refLex bs).take k)
    (htape : tapeRecords m tb (to' + 16) ((refLex bs).take k))
    (hframe : jsonFrame m0 m tb (to' + 16) (8 * k))
    (htok : Walk.tokenize bs ≠ none) :
    jsonLexPost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m0
      (.int ((k * 16 : Nat) : Int)) m := by
  have hlenRef : (refLex bs).length = k := by
    rw [hlexEq, List.length_take]
    exact Nat.min_eq_left hk_len
  have hstatus : refLexStatus bs cap = .ok :=
    jsonLexAux_refLexStatus_ok (by rw [hlenRef]; exact Nat.not_lt.mpr hk_cap) htok
  have hcount : refLexCount bs cap = k := jsonLexAux_refLexCount_eq hlenRef hk_cap
  refine ⟨db, tb, do', to', n, cap, bs, rfl, hlen, hbytes, ?_, ?_, ?_⟩
  · rw [hstatus, hcount]
    simp [lexCode, Json.Abi.statusCode]
  · rw [hcount]
    exact htape
  · rw [hcount]
    exact hframe

theorem jsonLexAux_post_invalid {db tb : Block} {do' to' n cap k : Nat} {m0 m : Mem}
    {bs : Json.Bytes} (hlen : n = bs.length)
    (hbytes : (Assertion.bytes db do' bs).holds m0)
    (hk_len : k ≤ (refLex bs).length)
    (hk_cap : k ≤ fullRefMaxTokens cap)
    (hlexEq : refLex bs = (refLex bs).take k)
    (htape : tapeRecords m tb (to' + 16) ((refLex bs).take k))
    (hframe : jsonFrame m0 m tb (to' + 16) (8 * k))
    (htok : Walk.tokenize bs = none) :
    jsonLexPost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m0
      (.int ((k * 16 + 1 : Nat) : Int)) m := by
  have hlenRef : (refLex bs).length = k := by
    rw [hlexEq, List.length_take]
    exact Nat.min_eq_left hk_len
  have hstatus : refLexStatus bs cap = .invalid :=
    jsonLexAux_refLexStatus_invalid (by rw [hlenRef]; exact Nat.not_lt.mpr hk_cap) htok
  have hcount : refLexCount bs cap = k := jsonLexAux_refLexCount_eq hlenRef hk_cap
  refine ⟨db, tb, do', to', n, cap, bs, rfl, hlen, hbytes, ?_, ?_, ?_⟩
  · rw [hstatus, hcount]
    simp [lexCode, Json.Abi.statusCode]
  · rw [hcount]
    exact htape
  · rw [hcount]
    exact hframe

theorem jsonLexAux_post_cap {db tb : Block} {do' to' n cap k : Nat} {m0 m : Mem}
    {bs : Json.Bytes} (hlen : n = bs.length)
    (hbytes : (Assertion.bytes db do' bs).holds m0)
    (hkmax : k = fullRefMaxTokens cap)
    (hlt : fullRefMaxTokens cap < (refLex bs).length)
    (htape : tapeRecords m tb (to' + 16) ((refLex bs).take k))
    (hframe : jsonFrame m0 m tb (to' + 16) (8 * k)) :
    jsonLexPost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m0
      (.int ((k * 16 + 4 : Nat) : Int)) m := by
  have hstatus : refLexStatus bs cap = .outOfCapacity := jsonLexAux_refLexStatus_cap hlt
  have hcount : refLexCount bs cap = k := by
    unfold refLexCount
    rw [hkmax]
    exact Nat.min_eq_right (Nat.le_of_lt hlt)
  refine ⟨db, tb, do', to', n, cap, bs, rfl, hlen, hbytes, ?_, ?_, ?_⟩
  · rw [hstatus, hcount]
    simp [lexCode, Json.Abi.statusCode]
  · rw [hcount]
    exact htape
  · rw [hcount]
    exact hframe

/-! ### The record-pass tails -/

noncomputable def jsonLexAux_capRest : Stmt :=
  .seq jsonLexAux_recordStore (.seq jsonLexAux_incK (.seq jsonLexAux_setI .skip))

noncomputable def jsonLexAux_storeRest : Stmt :=
  .seq jsonLexAux_incK (.seq jsonLexAux_setI .skip)

noncomputable def jsonLexAux_setRest : Stmt := .seq jsonLexAux_setI .skip

noncomputable def jsonLexAux_zeroRest : Stmt := .seq jsonLexAux_capTest jsonLexAux_capRest

theorem jsonLexAux_pass_scan {db tb : Block} {do' to' : Offset} {n cap i k r : Nat}
    {m : Mem} {bs : Json.Bytes}
    (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hi : i ≤ n) (hj : skipWs bs i < n) :
    Steps ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
        jsonLexAux_scanBody, jsonLexAux_loopK⟩
      ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
          (scanTokenWord bs (skipWs bs i)), m, jsonLexAux_afterScan, jsonLexAux_loopK⟩ := by
  have hn64 : n < 2 ^ 64 := by omega
  have hjlen : skipWs bs i < bs.length := by rw [← hlen]; exact hj
  have hj64 : skipWs bs i < 2 ^ 64 := by omega
  have hcondJ : evalCond (jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k r) m
      jsonLexAux_outerCond = .ok true :=
    jsonLexAux_cond_true (db := db) (tb := tb) (do' := do') (to' := to')
      (i := skipWs bs i) (n := n) (cap := cap) (k := k) (r := r) (m := m) hj hj64 hn64
  have hws := jsonLexAux_ws_steps db tb do' to' n cap k r m bs
    (.ite jsonLexAux_outerCond jsonLexAux_scanSeq .skip) jsonLexAux_loopK i hlen h8 hbytes hi
  have hseq : Steps ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
      jsonLexAux_scanBody, jsonLexAux_loopK⟩
      ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
        .while parserWsCond parserWsBody,
        .seq (.ite jsonLexAux_outerCond jsonLexAux_scanSeq .skip) jsonLexAux_loopK⟩ :=
    Steps.step (by
      change Step ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
        .seq (.while parserWsCond parserWsBody)
          (.ite jsonLexAux_outerCond jsonLexAux_scanSeq .skip), jsonLexAux_loopK⟩ _
      exact Step.seq) (Steps.refl _)
  have hite : Steps ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k r, m,
        .ite jsonLexAux_outerCond jsonLexAux_scanSeq .skip, jsonLexAux_loopK⟩
      ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k r, m,
        jsonLexAux_scanSeq, jsonLexAux_loopK⟩ :=
    Steps.step (Step.iteTrue hcondJ) (Steps.refl _)
  have hseqs : Steps ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k r, m,
        jsonLexAux_scanSeq, jsonLexAux_loopK⟩
      ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k r, m,
        jsonLexAux_scanCall, .seq jsonLexAux_afterScan jsonLexAux_loopK⟩ :=
    Steps.step Step.seq (Steps.refl _)
  have hcall := jsonLexAux_scanCall_steps (db := db) (tb := tb) (do' := do') (to' := to')
    (j := skipWs bs i) (n := n) (cap := cap) (k := k) (r := r) (m := m) (bs := bs)
    (K := jsonLexAux_loopK) hbytes (by omega) hlen h8
  exact Steps_trans hseq (Steps_trans hws (Steps_trans hite (Steps_trans hseqs hcall)))

theorem jsonLexAux_body_pass (db tb : Block) (do' to' : Offset) (n cap : Nat) (m0 : Mem)
    (bs : Json.Bytes)
    (hlen : n = bs.length) (h30 : n < 2 ^ 30) (hcap64 : cap < 2 ^ 64)
    (hal : to' % 8 = 0)
    (hdis : db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16) :
    ∀ (fuel' i k r : Nat) (m : Mem),
      jsonLexAux_inv db tb do' to' n cap m0 bs (fuel' + 1) i k m →
      (∃ (i' k' r' : Nat) (m' : Mem),
          jsonLexAux_inv db tb do' to' n cap m0 bs fuel' i' k' m' ∧
          Steps ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m, jsonLexAux_scanBody,
              jsonLexAux_loopK⟩
            ⟨jsonLexAux_lexEnv db tb do' to' i' n cap k' r', m', jsonLexAux_scanBody,
              jsonLexAux_loopK⟩)
      ∨ (∃ v m', HaltsTo ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
            jsonLexAux_scanBody, jsonLexAux_loopK⟩ (.ret v m') ∧
          jsonLexPost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m0 v m') := by
  intro fuel' i k r m hinv
  obtain ⟨hi_le, hki, hk_len, hk_cap, hfuel, hlex, hbytes0, hbytes, hrecm, htape, hframe,
    htok_none, htok_some⟩ := hinv
  have hk_refLe : (refLex bs).length ≤ bs.length := refLex_length_le bs
  have hi64 : i < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hk64 : k < 2 ^ 64 := by omega
  have hfuel_i : bs.length + 1 ≤ (fuel' + 1) + i := by omega
  by_cases hj : skipWs bs i < n
  · have hjlen : skipWs bs i < bs.length := by rw [← hlen]; exact hj
    have hscan := jsonLexAux_pass_scan (db := db) (tb := tb) (do' := do') (to' := to')
      (n := n) (cap := cap) (i := i) (k := k) (r := r) (m := m) (bs := bs)
      hlen h30 hbytes (by omega) hj
    by_cases hword0 : scanTokenWord bs (skipWs bs i) = 0
    · -- no token at the cursor: the invalid return
      have hcondZ : evalCond (jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
          (scanTokenWord bs (skipWs bs i))) m jsonLexAux_zeroCond = .ok true := by
        rw [jsonLexAux_zero_cond (rd := scanTokenWord bs (skipWs bs i)) (jsonLexAux_lexEnv_r ..)]
        simp [hword0]
      have hk16 : k * 16 < 2 ^ 64 := by omega
      have heval16 : evalExpr (jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
          (scanTokenWord bs (skipWs bs i))) m
          (.arith .add
            (.arith .mul (.var "k" .u64) (.const (.int 16) .u64) .u64)
            (.const (.int 1) .u64) .u64) =
          .ok (.int ((k * 16 + 1 : Nat) : Int)) :=
        jsonLexAux_eval_k16_add _ m k 1 (by simp [evalExpr, jsonLexAux_lexEnv_k]) hk16 (by omega)
          (by decide)
      have hK : finishRet (jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
          (scanTokenWord bs (skipWs bs i))) m (.seq jsonLexAux_zeroRest jsonLexAux_loopK)
          (.int ((k * 16 + 1 : Nat) : Int)) = .ret (.int ((k * 16 + 1 : Nat) : Int)) m := by
        simp [finishRet, jsonLexAux_loopK, jsonLexAux_lexK]
      have hhalt : HaltsTo ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i)), m, jsonLexAux_afterScan, jsonLexAux_loopK⟩
          (.ret (.int ((k * 16 + 1 : Nat) : Int)) m) :=
        HaltsTo.step Step.seq
          (HaltsTo.step (Step.iteTrue hcondZ)
            (jsonLexAux_ret_halt heval16 hK))
      have hnoneTk : tokenAt bs (skipWs bs i) = none := (jsonLexAux_scanTokenWord_eq_zero bs (skipWs bs i)).mp hword0
      have hlex0 : refLexAux bs (fuel' + 1) i = [] :=
        jsonLexAux_refLexAux_none bs fuel' i hjlen hnoneTk
      have hlexEq : refLex bs = (refLex bs).take k := by
        calc refLex bs = (refLex bs).take k ++ refLexAux bs (fuel' + 1) i := hlex
          _ = (refLex bs).take k ++ [] := by rw [hlex0]
          _ = (refLex bs).take k := List.append_nil _
      have htok : Walk.tokenize bs = none :=
        htok_none (jsonLexAux_tokenizeFrom_none hjlen hnoneTk)
      exact Or.inr ⟨_, _, Steps.sound hscan hhalt,
        jsonLexAux_post_invalid hlen hbytes0 hk_len hk_cap hlexEq htape hframe htok⟩
    · -- a token at the cursor
      have hcondF : evalCond (jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
          (scanTokenWord bs (skipWs bs i))) m jsonLexAux_zeroCond = .ok false := by
        rw [jsonLexAux_zero_cond (rd := scanTokenWord bs (skipWs bs i)) (jsonLexAux_lexEnv_r ..)]
        simp [hword0]
      obtain ⟨tk, htkSome⟩ : ∃ tk, tokenAt bs (skipWs bs i) = some tk :=
        jsonLexAux_scanTokenWord_pos hword0
      have hstepZero : Steps ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i)), m, jsonLexAux_zeroTest,
            .seq jsonLexAux_zeroRest jsonLexAux_loopK⟩
          ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i)), m, jsonLexAux_capTest,
            .seq jsonLexAux_capRest jsonLexAux_loopK⟩ :=
        Steps_trans (jsonLexAux_iteFalse_steps hcondF) (Steps.step Step.seq (Steps.refl _))
      by_cases hcapLt : k + 2 < cap
      · -- room for the record: store, count, advance
        have hcondCapF : evalCond (jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i))) m jsonLexAux_capCond = .ok false :=
          jsonLexAux_cap_cond_false (jsonLexAux_lexEnv_k ..) (jsonLexAux_lexEnv_cap ..)
            (by omega) hcap64 hcapLt
        have hstepCap : Steps ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
              (scanTokenWord bs (skipWs bs i)), m, jsonLexAux_capTest,
              .seq jsonLexAux_capRest jsonLexAux_loopK⟩
            ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
              (scanTokenWord bs (skipWs bs i)), m, jsonLexAux_recordStore,
              .seq jsonLexAux_storeRest jsonLexAux_loopK⟩ :=
          Steps_trans (jsonLexAux_iteFalse_steps hcondCapF) (Steps.step Step.seq (Steps.refl _))
        obtain ⟨blk, hblk, hbnd⟩ :=
          jsonLexAux_inBounds_bounds (h := (hrecm (2 + k) (by omega) (by omega)).1)
        have hwcan : blk.canWrite (to' + 8 * (2 + k)) 8 = true := by
          have := (hrecm (2 + k) (by omega) (by omega)).2
          simpa [Mem.writable, hblk] using this
        have hspec := tokenAt_spec (by rw [← hlen]; exact h30) htkSome
        have htkStart : tk.start = skipWs bs i := hspec.1
        have hstop8 : tk.stop < 2 ^ 30 := by
          have := hspec.2.2.1
          omega
        have hi8j : skipWs bs i < 2 ^ 30 := by omega
        have hrd64 : scanTokenWord bs (skipWs bs i) < 2 ^ 64 := by
          rw [jsonLexAux_scanTokenWord_some htkSome]
          have := kindTag_lt tk.kind
          omega
        have heRec : evalExpr (jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i))) m jsonLexAux_recordWord =
            .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)) :=
          jsonLexAux_record_word_eval (hi := jsonLexAux_lexEnv_i ..)
            (hr := jsonLexAux_lexEnv_r ..) (jsonLexAux_scanTokenWord_mod16 htkSome)
            (jsonLexAux_scanTokenWord_div16 htkSome) hrd64 hi8j hstop8 htkStart.symm
        have henc64 : (encodeRecord tk.kind tk.start tk.stop : Int) < 2 ^ 64 := by
          have h : encodeRecord tk.kind tk.start tk.stop < 2 ^ 64 :=
            encodeRecord_lt tk.kind (by omega) (by omega)
          exact_mod_cast h
        let m' : Mem := storedU64 m blk tb (to' + 8 * (2 + k))
          (encodeRecord tk.kind tk.start tk.stop : Int)
        have hstepStore : Steps ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
              (scanTokenWord bs (skipWs bs i)), m, jsonLexAux_recordStore,
              .seq jsonLexAux_storeRest jsonLexAux_loopK⟩
            ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
              (scanTokenWord bs (skipWs bs i)), m',
              jsonLexAux_storeRest, jsonLexAux_loopK⟩ :=
          Steps.step (jsonLexAux_storeStep (db := db) (tb := tb) (do' := do') (to' := to')
            (j := skipWs bs i) (n := n) (cap := cap) (k := k)
            (r := scanTokenWord bs (skipWs bs i))
            (w := encodeRecord tk.kind tk.start tk.stop)
            (rest := jsonLexAux_storeRest) (K := jsonLexAux_loopK)
            hblk hbnd (by omega) hal hwcan henc64 heRec) (Steps.refl _)
        have hStoreSeq : Steps ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
              (scanTokenWord bs (skipWs bs i)), m', jsonLexAux_storeRest, jsonLexAux_loopK⟩
            ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
              (scanTokenWord bs (skipWs bs i)), m', jsonLexAux_incK,
              .seq jsonLexAux_setRest jsonLexAux_loopK⟩ :=
          Steps.step Step.seq (Steps.refl _)
        have hIncStep : Steps ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
              (scanTokenWord bs (skipWs bs i)), m', jsonLexAux_incK,
              .seq jsonLexAux_setRest jsonLexAux_loopK⟩
            ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap (k + 1)
              (scanTokenWord bs (skipWs bs i)), m', jsonLexAux_setRest, jsonLexAux_loopK⟩ :=
          Steps.step (jsonLexAux_incK_step (k := k) (hk64 := by omega)) (Steps.refl _)
        have hSetSeq : Steps ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap (k + 1)
              (scanTokenWord bs (skipWs bs i)), m', jsonLexAux_setRest, jsonLexAux_loopK⟩
            ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap (k + 1)
              (scanTokenWord bs (skipWs bs i)), m', jsonLexAux_setI,
              .seq (.skip : Stmt) jsonLexAux_loopK⟩ :=
          Steps.step Step.seq (Steps.refl _)
        have hSetStep : Steps ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap (k + 1)
              (scanTokenWord bs (skipWs bs i)), m', jsonLexAux_setI,
              .seq (.skip : Stmt) jsonLexAux_loopK⟩
            ⟨jsonLexAux_lexEnv db tb do' to' tk.stop n cap (k + 1)
              (scanTokenWord bs (skipWs bs i)), m', .skip, jsonLexAux_loopK⟩ :=
          Steps.step (jsonLexAux_setI_token_step (rd := scanTokenWord bs (skipWs bs i))
            hrd64 (jsonLexAux_scanTokenWord_div16 htkSome)) (Steps.refl _)
        have hsteps : Steps ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
            jsonLexAux_scanBody, jsonLexAux_loopK⟩
            ⟨jsonLexAux_lexEnv db tb do' to' tk.stop n cap (k + 1)
              (scanTokenWord bs (skipWs bs i)), m', .skip, jsonLexAux_loopK⟩ :=
          Steps_trans hscan (Steps_trans (Steps.step Step.seq (Steps.refl _))
            (Steps_trans hstepZero (Steps_trans hstepCap (Steps_trans hstepStore
              (Steps_trans hStoreSeq (Steps_trans hIncStep (Steps_trans hSetSeq hSetStep)))))))
        -- the invariant after the stored record
        have hstopLe : tk.stop ≤ bs.length := hspec.2.2.1
        have hknewI : k + 1 ≤ tk.stop := by
          have hge := skipWs_ge bs i
          have := hspec.2.1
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
        have hbytes' : (Assertion.bytes db do' bs).holds m' :=
          jsonLexAux_bytes_store hbytes hblk hlen hdis (by omega)
        have hrecm' : jsonTapeRecordsPre m' tb to' cap :=
          jsonLexAux_rec_pre_store hrecm hblk
        have hgetk : (refLex bs).get? k = some tk := by
          simp only [List.get?]
          rw [hlexPre, List.getElem?_append_right (l₁ := (refLex bs).take k)
            (l₂ := tk :: refLexAux bs fuel' tk.stop) (i := k)
            (by rw [List.length_take]; exact Nat.min_le_left _ _)]
          rw [List.length_take, Nat.min_eq_left hk_len]
          simp
        have haddr : to' + 16 + 8 * k = to' + 8 * (2 + k) := by
          have h : 8 * (2 + k) = 16 + 8 * k := by
            rw [Nat.mul_add]
          rw [h, Nat.add_assoc]
        have hbnd' : to' + 16 + 8 * k + 8 ≤ blk.size := by
          have h : to' + 16 + 8 * k + 8 = to' + 8 * (2 + k) + 8 := by rw [haddr]
          rw [h]
          exact hbnd
        have hal' : (to' + 16 + 8 * k) % 8 = 0 := by
          rw [haddr, Nat.add_mod, hal]
          have h8 : (8 * (2 + k)) % 8 = 0 := Nat.mul_mod_right 8 (2 + k)
          rw [h8]
        have htape' : tapeRecords m' tb (to' + 16) ((refLex bs).take (k + 1)) := by
          change tapeRecords (storedU64 m blk tb (to' + 8 * (2 + k))
            (encodeRecord tk.kind tk.start tk.stop : Int)) tb (to' + 16)
            ((refLex bs).take (k + 1))
          rw [← haddr]
          exact jsonLexAux_tapeRecords_store (base := to' + 16) (k := k)
            (toks := refLex bs) (tk := tk) (blk := blk)
            (w := (encodeRecord tk.kind tk.start tk.stop : Int))
            htape hgetk hblk hbnd' hal' (Int.natCast_nonneg _) henc64 rfl
        have hframe' : jsonFrame m0 m' tb (to' + 16) (8 * (k + 1)) := by
          change jsonFrame m0 (storedU64 m blk tb (to' + 8 * (2 + k))
            (encodeRecord tk.kind tk.start tk.stop : Int)) tb (to' + 16) (8 * (k + 1))
          rw [← haddr]
          exact jsonLexAux_frame_store_ext (base := to' + 16) (k := k)
            (w := (encodeRecord tk.kind tk.start tk.stop : Int)) hframe hblk
        by_cases hcont : tk.stop < n
        · -- the loop continues
          have hcondT' : evalCond (jsonLexAux_lexEnv db tb do' to' tk.stop n cap (k + 1)
              (scanTokenWord bs (skipWs bs i))) m' jsonLexAux_outerCond = .ok true := by
            have hi64' : tk.stop < 2 ^ 64 := by omega
            exact jsonLexAux_cond_true (db := db) (tb := tb) (do' := do') (to' := to')
              (i := tk.stop) (n := n) (cap := cap) (k := k + 1)
              (r := scanTokenWord bs (skipWs bs i)) (m := m') hcont hi64' hn64
          have hfinalStep : Step ⟨jsonLexAux_lexEnv db tb do' to' tk.stop n cap (k + 1)
                (scanTokenWord bs (skipWs bs i)), m', .skip, jsonLexAux_loopK⟩
              (.step ⟨jsonLexAux_lexEnv db tb do' to' tk.stop n cap (k + 1)
                (scanTokenWord bs (skipWs bs i)), m', jsonLexAux_scanBody, jsonLexAux_loopK⟩) :=
            Step.skip (Resume.loopTrue hcondT')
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
          refine Or.inl ⟨tk.stop, k + 1, scanTokenWord bs (skipWs bs i), m', ?_, ?_⟩
          · exact ⟨hstopLe, hknewI, hknewLen, hknewCap, by omega, hlexNew, hbytes0, hbytes',
              hrecm', htape', hframe', hprefix'.1, hprefix'.2⟩
          · exact Steps_trans hsteps (Steps.step hfinalStep (Steps.refl _))
        · -- the loop ends after the written token
          have hcondF' : evalCond (jsonLexAux_lexEnv db tb do' to' tk.stop n cap (k + 1)
              (scanTokenWord bs (skipWs bs i))) m' jsonLexAux_outerCond = .ok false := by
            have hi64' : tk.stop < 2 ^ 64 := by omega
            exact jsonLexAux_cond_false (db := db) (tb := tb) (do' := do') (to' := to')
              (i := tk.stop) (n := n) (cap := cap) (k := k + 1)
              (r := scanTokenWord bs (skipWs bs i)) (m := m') hcont hi64' hn64
          have hhalt : HaltsTo ⟨jsonLexAux_lexEnv db tb do' to' tk.stop n cap (k + 1)
                (scanTokenWord bs (skipWs bs i)), m', .skip, jsonLexAux_loopK⟩
              (.ret (.int (((k + 1) * 16 : Nat) : Int)) m') :=
            jsonLexAux_exit_k hcondF' (by omega)
          have hstopEq : tk.stop = bs.length := by omega
          have hskipGe : bs.length ≤ skipWs bs tk.stop := by
            have h := skipWs_ge bs tk.stop
            omega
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
              jsonLexAux_tokenizeFrom_all_space (by
                simpa [hstopEq] using hskipGe)
            have htsi : tokenizeFrom bs i = some [tk] := by
              rw [tokenizeFrom_step bs (by rw [← hlen]; exact hj) htkSome, hts]
              rfl
            have := htok_some [tk] htsi
            rw [hnone] at this
            exact absurd this (by simp)
          exact Or.inr ⟨_, _, Steps.sound hsteps hhalt,
            jsonLexAux_post_ok hlen hbytes0 hknewLen hknewCap hlexEq htape' hframe' htok⟩
      · -- the capacity refusal
        have hcapGe : cap ≤ k + 2 := Nat.le_of_not_lt hcapLt
        have hcondCapT : evalCond (jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i))) m jsonLexAux_capCond = .ok true :=
          jsonLexAux_cap_cond_true (jsonLexAux_lexEnv_k ..) (jsonLexAux_lexEnv_cap ..)
            (by omega) hcap64 hcapGe
        have hk16 : k * 16 < 2 ^ 64 := by omega
        have heval64 : evalExpr (jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i))) m
            (.arith .add
              (.arith .mul (.var "k" .u64) (.const (.int 16) .u64) .u64)
              (.const (.int 4) .u64) .u64) =
            .ok (.int ((k * 16 + 4 : Nat) : Int)) :=
          jsonLexAux_eval_k16_add _ m k 4 (by simp [evalExpr, jsonLexAux_lexEnv_k]) hk16 (by omega)
            (by decide)
        have hK : finishRet (jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
            (scanTokenWord bs (skipWs bs i))) m (.seq jsonLexAux_capRest jsonLexAux_loopK)
            (.int ((k * 16 + 4 : Nat) : Int)) = .ret (.int ((k * 16 + 4 : Nat) : Int)) m := by
          simp [finishRet, jsonLexAux_loopK, jsonLexAux_lexK]
        have hhalt : HaltsTo ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
              (scanTokenWord bs (skipWs bs i)), m, jsonLexAux_capTest,
              .seq jsonLexAux_capRest jsonLexAux_loopK⟩
            (.ret (.int ((k * 16 + 4 : Nat) : Int)) m) :=
          HaltsTo.step (Step.iteTrue hcondCapT) (jsonLexAux_ret_halt heval64 hK)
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
        have hsteps : Steps ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
            jsonLexAux_scanBody, jsonLexAux_loopK⟩
            ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k
              (scanTokenWord bs (skipWs bs i)), m, jsonLexAux_capTest,
              .seq jsonLexAux_capRest jsonLexAux_loopK⟩ := by
          refine Steps_trans hscan ?_
          refine Steps_trans (Steps.step Step.seq (Steps.refl _)) ?_
          exact Steps_trans hstepZero (Steps.refl _)
        exact Or.inr ⟨_, _, Steps.sound hsteps hhalt,
          jsonLexAux_post_cap hlen hbytes0 hkmax hlt htape hframe⟩
  · -- the whitespace run reaches the end of the input
    have hn64b : n < 2 ^ 64 := hn64
    have hcondF : evalCond (jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k r) m
        jsonLexAux_outerCond = .ok false := by
      have hj64 : skipWs bs i < 2 ^ 64 := by
        have := jsonLexAux_skipWs_le_length (bs := bs) (i := i) hi_le
        omega
      exact jsonLexAux_cond_false (db := db) (tb := tb) (do' := do') (to' := to')
        (i := skipWs bs i) (n := n) (cap := cap) (k := k) (r := r) (m := m) hj hj64 hn64b
    have hws := jsonLexAux_ws_steps db tb do' to' n cap k r m bs
      (.ite jsonLexAux_outerCond jsonLexAux_scanSeq .skip) jsonLexAux_loopK i hlen h30 hbytes
      (by omega)
    have hseq : Steps ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
        jsonLexAux_scanBody, jsonLexAux_loopK⟩
        ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
          .while parserWsCond parserWsBody,
          .seq (.ite jsonLexAux_outerCond jsonLexAux_scanSeq .skip) jsonLexAux_loopK⟩ :=
      Steps.step (by
        change Step ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
          .seq (.while parserWsCond parserWsBody)
            (.ite jsonLexAux_outerCond jsonLexAux_scanSeq .skip), jsonLexAux_loopK⟩ _
        exact Step.seq) (Steps.refl _)
    have hsteps : Steps ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
        jsonLexAux_scanBody, jsonLexAux_loopK⟩
        ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k r, m,
          .skip, jsonLexAux_loopK⟩ := by
      refine Steps_trans hseq (Steps_trans hws ?_)
      refine Steps_trans (Steps.step (Step.iteFalse hcondF) (Steps.refl _)) ?_
      exact Steps.refl _
    have hhalt : HaltsTo ⟨jsonLexAux_lexEnv db tb do' to' (skipWs bs i) n cap k r, m,
        .skip, jsonLexAux_loopK⟩ (.ret (.int ((k * 16 : Nat) : Int)) m) :=
      jsonLexAux_exit_k hcondF (by omega)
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
    exact Or.inr ⟨_, _, Steps.sound hsteps hhalt,
      jsonLexAux_post_ok hlen hbytes0 hk_len hk_cap hlexEq htape hframe htok⟩

theorem jsonLexAux_body_run (db tb : Block) (do' to' : Offset) (n cap : Nat) (m0 : Mem)
    (bs : Json.Bytes)
    (hlen : n = bs.length) (h30 : n < 2 ^ 30) (hcap64 : cap < 2 ^ 64)
    (hal : to' % 8 = 0)
    (hdis : db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16) :
    ∀ (fuel i k r : Nat) (m : Mem),
      jsonLexAux_inv db tb do' to' n cap m0 bs fuel i k m →
      ∃ v m', HaltsTo ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
          jsonLexAux_scanBody, jsonLexAux_loopK⟩ (.ret v m') ∧
        jsonLexPost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m0 v m' := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro i k r m hinv
    obtain ⟨hi_le, hki, hk_len, hk_cap, hfuel, hlex, hbytes0, hbytes, hrecm, htape, hframe,
      htok_none, htok_some⟩ := hinv
    have hfuelpos : 1 ≤ fuel := by
      have := refLex_length_le bs
      omega
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rcases jsonLexAux_body_pass db tb do' to' n cap m0 bs hlen h30 hcap64 hal hdis
      fuel' i k r m ⟨hi_le, hki, hk_len, hk_cap, hfuel, hlex, hbytes0, hbytes, hrecm, htape,
        hframe, htok_none, htok_some⟩ with ⟨i', k', r', m', hinv', hsteps⟩ |
        ⟨v, m', hhalt, hpost⟩
    · obtain ⟨v, m', hhalt, hpost⟩ := ih fuel' (by omega) i' k' r' m' hinv'
      exact ⟨v, m', Steps.sound hsteps hhalt, hpost⟩
    · exact ⟨v, m', hhalt, hpost⟩

theorem jsonLexAux_head (db tb : Block) (do' to' : Offset) (n cap : Nat) (m0 : Mem)
    (bs : Json.Bytes)
    (hlen : n = bs.length) (h30 : n < 2 ^ 30) (hcap64 : cap < 2 ^ 64)
    (hal : to' % 8 = 0)
    (hdis : db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16) :
    ∀ (fuel i k r : Nat) (m : Mem),
      jsonLexAux_inv db tb do' to' n cap m0 bs fuel i k m →
      ∃ v m', HaltsTo ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
          .while jsonLexAux_outerCond jsonLexAux_scanBody, jsonLexAux_lexK⟩ (.ret v m') ∧
        jsonLexPost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m0 v m' := by
  intro fuel i k r m hinv
  obtain ⟨hi_le, hki, hk_len, hk_cap, hfuel, hlex, hbytes0, hbytes, hrecm, htape, hframe,
    htok_none, htok_some⟩ := hinv
  have hi64 : i < 2 ^ 64 := by
    have := refLex_length_le bs
    omega
  have hn64 : n < 2 ^ 64 := by omega
  by_cases hin : i < n
  · have hcondT : evalCond (jsonLexAux_lexEnv db tb do' to' i n cap k r) m
        jsonLexAux_outerCond = .ok true :=
      jsonLexAux_cond_true (db := db) (tb := tb) (do' := do') (to' := to')
        (i := i) (n := n) (cap := cap) (k := k) (r := r) (m := m) hin hi64 hn64
    obtain ⟨v, m', hh, hp⟩ := jsonLexAux_body_run db tb do' to' n cap m0 bs hlen h30
      hcap64 hal hdis fuel i k r m ⟨hi_le, hki, hk_len, hk_cap, hfuel, hlex, hbytes0,
        hbytes, hrecm, htape, hframe, htok_none, htok_some⟩
    exact ⟨v, m', HaltsTo.step (Step.whileEnter (Resume.loopTrue hcondT)) hh, hp⟩
  · have hcondF : evalCond (jsonLexAux_lexEnv db tb do' to' i n cap k r) m
        jsonLexAux_outerCond = .ok false :=
      jsonLexAux_cond_false (db := db) (tb := tb) (do' := do') (to' := to')
        (i := i) (n := n) (cap := cap) (k := k) (r := r) (m := m) hin hi64 hn64
    have hiEq : i = bs.length := by omega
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
    have hk16 : k * 16 < 2 ^ 64 := by
      have := refLex_length_le bs
      omega
    have he : evalExpr (jsonLexAux_lexEnv db tb do' to' i n cap k r) m
        (.arith .mul (.var "k" .u64) (.const (.int 16) .u64) .u64) =
        .ok (.int ((k * 16 : Nat) : Int)) :=
      jsonLexAux_eval_u64_mul _ m _ _ k 16 (by simp [evalExpr, jsonLexAux_lexEnv_k])
        (by simp [evalExpr]) (by omega) (by decide) hk16
    have hret : Step ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
        .ret (some (.arith .mul (.var "k" .u64) (.const (.int 16) .u64) .u64)), .stop⟩
        (.ret (.int ((k * 16 : Nat) : Int)) m) :=
      Step.retSomeResume he (ResumeRet.stop _ _ _)
    have hres : Resume (jsonLexAux_lexEnv db tb do' to' i n cap k r) m
        (.loop jsonLexAux_outerCond jsonLexAux_scanBody jsonLexAux_lexK)
        (.step ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
          .ret (some (.arith .mul (.var "k" .u64) (.const (.int 16) .u64) .u64)), .stop⟩) :=
      Resume.loopFalse hcondF (Resume.seq _ _ _ _)
    have hhalt : HaltsTo ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
        .while jsonLexAux_outerCond jsonLexAux_scanBody, jsonLexAux_lexK⟩
        (.ret (.int ((k * 16 : Nat) : Int)) m) :=
      HaltsTo.step (Step.whileEnter hres) (HaltsTo.ret hret)
    exact ⟨_, _, hhalt,
      jsonLexAux_post_ok hlen hbytes0 hk_len hk_cap hlexEq htape hframe htok⟩

noncomputable def jsonLexAux_initK : Stmt :=
  .seq (.while jsonLexAux_outerCond jsonLexAux_scanBody)
    (.ret (some (.arith .mul (.var "k" .u64) (.const (.int 16) .u64) .u64)))

noncomputable def jsonLexAux_initR : Stmt :=
  .seq (.assign (.local "r") (.const (.int 0) .u64)) jsonLexAux_initK

noncomputable def jsonLexAux_initKr : Stmt :=
  .seq (.assign (.local "k") (.const (.int 0) .u64)) jsonLexAux_initR

noncomputable def jsonLexAux_initBody : Stmt :=
  .seq (.assign (.local "i") (.const (.int 0) .u64)) jsonLexAux_initKr

theorem jsonLexAux_init_steps (db tb : Block) (do' to' : Offset) (n cap : Nat) (m : Mem) :
    Steps (initState jsonLexFunc [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m)
      ⟨jsonLexAux_lexEnv db tb do' to' 0 n cap 0 0, m,
        .while jsonLexAux_outerCond jsonLexAux_scanBody, jsonLexAux_lexK⟩ := by
  have hbody : jsonLexFunc.body = jsonLexAux_initBody := by
    simp only [jsonLexFunc, jsonLexAux_initBody, jsonLexAux_initKr, jsonLexAux_initR,
      jsonLexAux_initK]
    rfl
  rw [initState, hbody]
  refine Steps.step Step.seq ?_
  refine Steps.step (Step.assignLocal (x := "i") (v := .int 0)
    (k := .seq jsonLexAux_initKr .stop)
    (by simp [evalExpr]) (Resume.seq _ _ _ _)) ?_
  refine Steps.step Step.seq ?_
  refine Steps.step (Step.assignLocal (x := "k") (v := .int 0)
    (k := .seq jsonLexAux_initR .stop)
    (by simp [evalExpr]) (Resume.seq _ _ _ _)) ?_
  refine Steps.step Step.seq ?_
  refine Steps.step (Step.assignLocal (x := "r") (v := .int 0)
    (k := .seq jsonLexAux_initK .stop)
    (by simp [evalExpr]) (Resume.seq _ _ _ _)) ?_
  exact Steps.step Step.seq (Steps.refl _)

/-- Every admitted `json_lex` call terminates, does not fault and meets its
postcondition. -/
theorem jsonLex_totalCorrect :
    SatisfiesTotal jsonLexFunc jsonLexContract := by
  intro args m hpre
  obtain ⟨db, tb, do', to', n, cap, bs, hargs, hlen, h30, hcap, hal, hbytes, hrec,
    hdis⟩ := hpre
  subst hargs
  have hinv : jsonLexAux_inv db tb do' to' n cap m bs (bs.length + 1) 0 0 m := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, hbytes, hbytes, hrec, ?_, ?_,
      ?_, ?_⟩
    · simp [refLex]
    · intro k tk hk
      rw [List.take_zero] at hk
      simp [List.get?] at hk
    · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · intro h
      simpa [Walk.tokenize] using h
    · intro t ht
      simpa [Walk.tokenize, List.take_zero, List.nil_append] using ht
  obtain ⟨v, m', hhalt, hpost⟩ :=
    jsonLexAux_head db tb do' to' n cap m bs hlen h30 hcap hal hdis
      (bs.length + 1) 0 0 0 m hinv
  exact ⟨v, m', Steps.sound (jsonLexAux_init_steps db tb do' to' n cap m) hhalt, hpost⟩

/-- `json_lex` as a verified kernel. -/
noncomputable def jsonLexKernel : VerifiedKernel :=
  Kernel.ofContract jsonLexFunc jsonLexContract jsonLex_totalCorrect

/-- A `json_lex` kernel call is legal under the contract's precondition. -/
theorem jsonLexKernel_pre {db tb : Block} {do' to' : Offset} {n cap : Nat}
    {bs : Json.Bytes} {m : Mem}
    (hlen : n = bs.length) (h30 : n < 2 ^ 30) (hcap : cap < 2 ^ 64)
    (hal : to' % 8 = 0) (hbytes : (Assertion.bytes db do' bs).holds m)
    (hrec : jsonTapeRecordsPre m tb to' cap)
    (hdis : db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16) :
    jsonLexKernel.kernel.pre
      [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m = true := by
  classical
  have hpre : jsonLexPre [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m :=
    ⟨db, tb, do', to', n, cap, bs, rfl, hlen, h30, hcap, hal, hbytes, hrec, hdis⟩
  dsimp only [jsonLexKernel, Kernel.ofContract]
  exact decide_eq_true hpre


/-! ## `json_machine` -/

/-- The machine's precondition: `count + 2 < 2^64` record words from `to' + 16`. -/
def jsonMachinePre (args : List Val) (m : Mem) : Prop :=
  ∃ (tb : Block) (to' : Offset) (count : Nat) (toks : List Json.Token),
    args = [.ptr tb to', .int (count : Int)] ∧
      count = toks.length ∧ count + 2 < 2 ^ 64 ∧ to' % 8 = 0 ∧
      tapeRecords m tb (to' + 16) toks

/-- The machine's postcondition: the packed machine status, the heap unchanged. -/
def jsonMachinePost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (tb : Block) (to' : Offset) (count : Nat) (toks : List Json.Token),
    args = [.ptr tb to', .int (count : Int)] ∧
      count = toks.length ∧ tapeRecords m tb (to' + 16) toks ∧ m' = m ∧
      v = .int (Json.Abi.statusCode (machineStatus toks) : Int)

def jsonMachineContract : Contract where
  pre := jsonMachinePre
  post := jsonMachinePost

/-- `uint64_t json_machine(const uint64_t *tape, uint64_t count)`: the bounded
nine-frame nesting stack over the record words, `0` on acceptance. -/
noncomputable def jsonMachineFunc : Func where
  name := "json_machine"
  params := [{ name := "tape", ty := .ptr .u64 }, { name := "count", ty := .u64 }]
  ret := .u64
  body :=
    let tape : Expr := .var "tape" (.ptr .u64)
    let k : Expr := .var "k" .u64
    let count : Expr := .var "count" .u64
    let stk : Expr := .var "stk" .u64
    let sp : Expr := .var "sp" .u64
    let w : Expr := .var "w" .u64
    let one : Expr := .const (.int 1) .u64
    let two : Expr := .const (.int 2) .u64
    let zero : Expr := .const (.int 0) .u64
    let sixteen : Expr := .const (.int 16) .u64
    let sixtyFour : Expr := .const (.int 64) .u64
    let nine : Expr := .const (.int 9) .u64
    let four : Expr := .const (.int 4) .u64
    let stkBase : Expr := .arith .sub stk (.arith .mod stk sixteen .u64) .u64
    let wDiv4Mod16 : Expr :=
      .arith .mod (.arith .div w four .u64) sixteen .u64
    let wDiv64Mod16 : Expr :=
      .arith .mod (.arith .div w sixtyFour .u64) sixteen .u64
    let wMod4 : Expr := .arith .mod w four .u64
    let stepBody : Stmt :=
      List.foldr Stmt.seq .skip
        [ .extern grammarStepVerified
            [.arith .mod stk sixteen .u64,
             .arith .mod (u64AtIndex tape (.arith .add two k .u64)) sixteen .u64]
            (some "w"),
          .ite (.cmp .eq w zero) (.ret (some one)) .skip,
          .ite (.cmp .eq wMod4 one)
            (.assign (.local "stk") (.arith .add stkBase wDiv4Mod16 .u64))
            (.ite (.cmp .eq wMod4 two)
              (.ite (.cmp .lt sp nine)
                (.seq (.assign (.local "stk")
                    (.arith .add
                      (.arith .mul (.arith .add stkBase wDiv4Mod16 .u64)
                        sixteen .u64) wDiv64Mod16 .u64))
                  (.assign (.local "sp") (.arith .add sp one .u64)))
                (.ret (some (.const (.int 3) .u64))))
              (.seq (.assign (.local "stk") (.arith .div stk sixteen .u64))
                (.assign (.local "sp") (.arith .sub sp one .u64)))),
          .assign (.local "k") (.arith .add k one .u64) ]
    List.foldr Stmt.seq
      (.seq
        (.ite (.andThen (.cmp .eq sp one)
            (.cmp .eq (.arith .mod stk sixteen .u64) one))
          (.ret (some zero)) .skip)
        (.ret (some one)))
      [ .assign (.local "k") zero,
        .assign (.local "stk") zero,
        .assign (.local "sp") one,
        .assign (.local "w") zero,
        .while (.cmp .lt k count) stepBody ]
/-! ## `json_machine`'s body, piece by piece

The body is a straight-line setup, the bounded stack loop and the exit test.
These abbreviations name those pieces so the loop invariant and its refinement
are stated against the same terms the body runs. -/

/-- The loop condition, `k < count`. -/
def jsonMachineCond : Expr := .cmp .lt (.var "k" .u64) (.var "count" .u64)

/-- The exit test: exactly one live frame, and it is `docDone`. -/
def jsonMachineExitCond : Expr :=
  .andThen (.cmp .eq (.var "sp" .u64) (.const (.int 1) .u64))
    (.cmp .eq (.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64)
      (.const (.int 1) .u64))

/-- The exit branch: return `0` when the exit test holds. -/
def jsonMachineExitStmt : Stmt :=
  .ite jsonMachineExitCond (.ret (some (.const (.int 0) .u64))) .skip

/-- The statement after the loop: the exit test, then `1`. -/
def jsonMachineTail : Stmt :=
  .seq jsonMachineExitStmt (.ret (some (.const (.int 1) .u64)))

/-- One loop pass: ask the grammar table for the packed action of the top frame
and the current token, refuse with `1` on a table miss, apply the action to the
packed stack, and advance `k`. -/
def jsonMachineStepBody : Stmt :=
  let tape : Expr := .var "tape" (.ptr .u64)
  let k : Expr := .var "k" .u64
  let stk : Expr := .var "stk" .u64
  let sp : Expr := .var "sp" .u64
  let w : Expr := .var "w" .u64
  let one : Expr := .const (.int 1) .u64
  let two : Expr := .const (.int 2) .u64
  let zero : Expr := .const (.int 0) .u64
  let sixteen : Expr := .const (.int 16) .u64
  let sixtyFour : Expr := .const (.int 64) .u64
  let nine : Expr := .const (.int 9) .u64
  let four : Expr := .const (.int 4) .u64
  let stkBase : Expr := .arith .sub stk (.arith .mod stk sixteen .u64) .u64
  let wDiv4Mod16 : Expr :=
    .arith .mod (.arith .div w four .u64) sixteen .u64
  let wDiv64Mod16 : Expr :=
    .arith .mod (.arith .div w sixtyFour .u64) sixteen .u64
  let wMod4 : Expr := .arith .mod w four .u64
  List.foldr Stmt.seq .skip
    [ .extern grammarStepVerified
        [.arith .mod stk sixteen .u64,
         .arith .mod (u64AtIndex tape (.arith .add two k .u64)) sixteen .u64]
        (some "w"),
      .ite (.cmp .eq w zero) (.ret (some one)) .skip,
      .ite (.cmp .eq wMod4 one)
        (.assign (.local "stk") (.arith .add stkBase wDiv4Mod16 .u64))
        (.ite (.cmp .eq wMod4 two)
          (.ite (.cmp .lt sp nine)
            (.seq (.assign (.local "stk")
                (.arith .add
                  (.arith .mul (.arith .add stkBase wDiv4Mod16 .u64)
                    sixteen .u64) wDiv64Mod16 .u64))
              (.assign (.local "sp") (.arith .add sp one .u64)))
            (.ret (some (.const (.int 3) .u64))))
          (.seq (.assign (.local "stk") (.arith .div stk sixteen .u64))
            (.assign (.local "sp") (.arith .sub sp one .u64)))),
      .assign (.local "k") (.arith .add k one .u64) ]

/-- The loop's continuation inside the body: the exit test, then `1`. -/
def jsonMachineLoopK : Cont := .seq jsonMachineTail .stop

/-- The whole body of `json_machine`. -/
def jsonMachineBody : Stmt :=
  .seq (.assign (.local "k") (.const (.int 0) .u64))
    (.seq (.assign (.local "stk") (.const (.int 0) .u64))
      (.seq (.assign (.local "sp") (.const (.int 1) .u64))
        (.seq (.assign (.local "w") (.const (.int 0) .u64))
          (.seq (.while jsonMachineCond jsonMachineStepBody) jsonMachineTail))))

/-- The body abbreviation is the function's body. -/
theorem jsonMachineBody_eq : jsonMachineFunc.body = jsonMachineBody := rfl

/-! ## The packed stack codec -/

/-- The packed stack: the top frame's state code in the low nibble, deeper
frames above it. Nine frames fit in a `u64`. -/
def jsonMachineAux_encStack : List GState → Nat
  | [] => 0
  | s :: tl => stateCode s + 16 * jsonMachineAux_encStack tl

theorem jsonMachineAux_encStack_cons (s : GState) (tl : List GState) :
    jsonMachineAux_encStack (s :: tl) =
      stateCode s + 16 * jsonMachineAux_encStack tl := rfl

/-- The low nibble of a pack is the top frame's state code. -/
theorem jsonMachineAux_encStack_mod (s : GState) (tl : List GState) :
    jsonMachineAux_encStack (s :: tl) % 16 = stateCode s := by
  rw [jsonMachineAux_encStack_cons, Nat.mul_comm 16, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (stateCode_lt s)]

/-- Shifting a pack down four bits drops the top frame. -/
theorem jsonMachineAux_encStack_div (s : GState) (tl : List GState) :
    jsonMachineAux_encStack (s :: tl) / 16 = jsonMachineAux_encStack tl := by
  rw [jsonMachineAux_encStack_cons, Nat.add_mul_div_left _ _ (by decide : 0 < 16),
    Nat.div_eq_of_lt (stateCode_lt s)]
  exact Nat.zero_add _

/-- Clearing the low nibble leaves the frames below the top. -/
theorem jsonMachineAux_encStack_sub (s : GState) (tl : List GState) :
    jsonMachineAux_encStack (s :: tl) - jsonMachineAux_encStack (s :: tl) % 16 =
      16 * jsonMachineAux_encStack tl := by
  have hm := jsonMachineAux_encStack_mod s tl
  have hd := jsonMachineAux_encStack_cons s tl
  rw [hm]
  omega

/-- A stack of `n` frames packs below `16 ^ n`. -/
theorem jsonMachineAux_encStack_lt_pow (l : List GState) :
    jsonMachineAux_encStack l < 16 ^ l.length := by
  induction l with
  | nil => simp [jsonMachineAux_encStack]
  | cons s tl ih =>
      rw [jsonMachineAux_encStack_cons, List.length_cons, Nat.pow_succ]
      have hc : stateCode s < 16 := stateCode_lt s
      have h3 : jsonMachineAux_encStack tl + 1 ≤ 16 ^ tl.length := by omega
      have h4 : 16 * (jsonMachineAux_encStack tl + 1) ≤ 16 * 16 ^ tl.length :=
        Nat.mul_le_mul_left 16 h3
      have hlt : stateCode s + 16 * jsonMachineAux_encStack tl <
          16 * (jsonMachineAux_encStack tl + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hcomm : 16 ^ tl.length * 16 = 16 * 16 ^ tl.length := Nat.mul_comm _ _
      rw [hcomm]
      exact Nat.lt_of_lt_of_le hlt h4

/-- Nine frames still pack into a `u64`. -/
theorem jsonMachineAux_encStack_lt (l : List GState) (hl : l.length ≤ 9) :
    jsonMachineAux_encStack l < 2 ^ 64 := by
  have h1 := jsonMachineAux_encStack_lt_pow l
  have h2 : 16 ^ l.length ≤ 68719476736 := by
    have h2' : 16 ^ l.length ≤ 16 ^ 9 := Nat.pow_le_pow_right (by decide : 1 ≤ 16) hl
    rwa [show (16 : Nat) ^ 9 = 68719476736 from by decide] at h2'
  have h4 : (68719476736 : Nat) < 2 ^ 64 := by decide
  exact Nat.lt_trans (Nat.lt_of_lt_of_le h1 h2) h4

/-- Nine frames pack far below a `u64`. -/
theorem jsonMachineAux_encStack_lt_small (l : List GState) (h : l.length ≤ 9) :
    jsonMachineAux_encStack l < 68719476736 := by
  have h1 := jsonMachineAux_encStack_lt_pow l
  have h2 : 16 ^ l.length ≤ 68719476736 := by
    have h4 := Nat.pow_le_pow_right (by decide : 1 ≤ 16) h
    rwa [show (16 : Nat) ^ 9 = 68719476736 from by decide] at h4
  omega

/-- A canonical `Nat` is a canonical `Int`. -/
theorem jsonMachineAux_nat_int_lt {a : Nat} (h : a < 2 ^ 64) : (a : Int) < 2 ^ 64 := by
  have h2 : ((2 : Int) ^ 64) = 18446744073709551616 := by decide
  rw [h2]
  have h' : a < 18446744073709551616 := by
    have hh := h
    rw [show (2 : Nat) ^ 64 = 18446744073709551616 from by decide] at hh
    exact hh
  exact Int.ofNat_lt.mpr h'

theorem jsonMachineAux_nat_int_nonneg (a : Nat) : (0 : Int) ≤ (a : Int) :=
  Int.natCast_nonneg a

/-! ## Loads: a successful `u64` load is canonical -/

/-- A `u64` chunk decoding to an integer yields a canonical unsigned word. -/
theorem jsonMachineAux_decode_u64_canonical (cells : List MemVal) (v : Int)
    (h : Chunk.decode .u64 cells = .int v) : 0 ≤ v ∧ v < 2 ^ 64 := by
  simp only [Chunk.decode] at h
  split at h
  · rename_i x _
    injection h with hv
    rw [← hv]
    simp only [Chunk.interpret, Chunk.signed, Chunk.size, Val.normalize]
    exact ⟨Int.emod_nonneg x (by decide : ((2 : Int) ^ 64) ≠ 0),
      Int.emod_lt_of_pos x (by decide : (0 : Int) < 2 ^ 64)⟩
  · simp at h

/-- A successful `u64` load is a canonical unsigned word. -/
theorem jsonMachineAux_load_u64_range {m : Mem} {b : Block} {o : Offset} {v : Int}
    (h : m.load .u64 b o = .ok (.int v)) : 0 ≤ v ∧ v < 2 ^ 64 := by
  cases hb : m.blocks b with
  | none => simp [Mem.load, hb] at h
  | some blk =>
      by_cases hsz : o + 8 > blk.size
      · simp [Mem.load, hb, hsz, Chunk.size] at h
      · by_cases hal : o % 8 ≠ 0
        · simp [Mem.load, hb, hsz, hal, Chunk.size] at h
        · have hload := h
          simp [Mem.load, hb, hsz, hal, Chunk.size] at hload
          split at hload
          · simp at hload
          · rename_i _
            simp at hload
            exact jsonMachineAux_decode_u64_canonical _ v hload

/-! ## Evaluation helpers -/

theorem jsonMachineAux_eval_sub (env : Env) (m : Mem) (a b : Expr) (x y : Int)
    (ha : evalExpr env m a = .ok (.int x)) (hb : evalExpr env m b = .ok (.int y))
    (hx : 0 ≤ x) (hx64 : x < 2 ^ 64) (hy : 0 ≤ y) (hy64 : y < 2 ^ 64) :
    evalExpr env m (.arith .sub a b .u64) = .ok (.int ((x - y) % 2 ^ 64)) := by
  simp [evalExpr, ha, hb, Val.arith, Val.ofSigned, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, Int.emod_eq_of_lt hx hx64, Int.emod_eq_of_lt hy hy64]

theorem jsonMachineAux_eval_mul (env : Env) (m : Mem) (a b : Expr) (x y : Int)
    (ha : evalExpr env m a = .ok (.int x)) (hb : evalExpr env m b = .ok (.int y))
    (hx : 0 ≤ x) (hx64 : x < 2 ^ 64) (hy : 0 ≤ y) (hy64 : y < 2 ^ 64) :
    evalExpr env m (.arith .mul a b .u64) = .ok (.int ((x * y) % 2 ^ 64)) := by
  have hP : (2 : Int) ^ 64 = 18446744073709551616 := by decide
  have hxP : x % 18446744073709551616 = x := by
    rw [← hP]; exact Int.emod_eq_of_lt hx hx64
  have hyP : y % 18446744073709551616 = y := by
    rw [← hP]; exact Int.emod_eq_of_lt hy hy64
  simp [evalExpr, ha, hb, Val.arith, Val.ofSigned, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, Expr.ty, hP, hxP, hyP]

/-- A `u64` division by sixteen stays canonical and reads as the natural quotient. -/
theorem jsonMachineAux_eval_div16 (env : Env) (m : Mem) (x : Expr) (v : Nat)
    (hx : evalExpr env m x = .ok (.int (v : Int))) (hv : v < 2 ^ 64) :
    evalExpr env m (.arith .div x (.const (.int 16) .u64) .u64)
      = .ok (.int ((v / 16 : Nat) : Int)) := by
  have hv0 : (0 : Int) ≤ (v : Int) := jsonMachineAux_nat_int_nonneg v
  have hv64 : (v : Int) < 2 ^ 64 := jsonMachineAux_nat_int_lt hv
  have hcanon : (v : Int) % 2 ^ 64 = (v : Int) := Int.emod_eq_of_lt hv0 hv64
  have h16 : (16 : Int) % 2 ^ 64 = 16 := Int.emod_eq_of_lt (by decide) (by decide)
  have h16ne : ¬ ((16 : Int) = 0) := by decide
  have htdiv : (v : Int).tdiv 16 = (v : Int) / 16 := Int.tdiv_eq_ediv_of_nonneg hv0
  have hfin : ((v : Int) / 16) % 2 ^ 64 = ((v / 16 : Nat) : Int) := by
    rw [Int.emod_eq_of_lt (Int.ediv_nonneg (a := (v : Int)) (b := 16) hv0 (by decide)) (by
      have h1 : (v : Int) / 16 ≤ (v : Int) := Int.ediv_le_self 16 hv0
      omega)]
    exact (Int.natCast_ediv v 16).symm
  simp only [evalExpr, hx, Val.arith, Val.ofSigned, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, Expr.ty, Bool.false_eq_true, if_false, false_and, hcanon, h16, h16ne,
    htdiv, hfin]

/-- The record address `to' + (2 + k) * 8` is `to' + 16 + 8 * k`. -/
theorem jsonMachineAux_addr_eq (to' k : Nat) : to' + (2 + k) * 8 = to' + 16 + 8 * k := by
  omega

theorem jsonMachineAux_addr_le (to' k size : Nat) (h : to' + 16 + 8 * k + 8 ≤ size) :
    to' + (2 + k) * 8 ≤ size := by omega

theorem jsonMachineAux_two_add_lt (k : Nat) (h : k + 2 < 2 ^ 64) : 2 + k < 2 ^ 64 := by
  omega

theorem jsonMachineAux_k_int_lt (k : Nat) (h : k + 2 < 2 ^ 64) : (k : Int) < 2 ^ 64 := by
  have hk : k < 2 ^ 64 := by omega
  exact jsonMachineAux_nat_int_lt hk

theorem jsonMachineAux_two_add_mod (k : Nat) (h : k + 2 < 2 ^ 64) :
    ((2 : Int) + (k : Int)) % 2 ^ 64 = ((2 + k : Nat) : Int) := by
  have h2 : 2 + k < 2 ^ 64 := by omega
  rw [show ((2 : Int) + (k : Int)) = ((2 + k : Nat) : Int) by omega]
  exact nat_mod_2_64 (2 + k) h2

/-- `tapeRecords` reads the `k`-th record word at the tape pointer's block. -/
theorem jsonMachineAux_tape_load (m : Mem) (tb : Block) (to' : Offset) (toks : List Json.Token)
    (hrec : tapeRecords m tb (to' + 16) toks) {k : Nat} {tk : Json.Token}
    (hget : toks.get? k = some tk) :
    m.load .u64 tb (to' + 16 + 8 * k) =
      .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)) :=
  hrec k tk hget

/-- Reading `tape[2 + k]` evaluates to the token's record word. -/
theorem jsonMachineAux_eval_load (env : Env) (m : Mem) (tb : Block) (to' : Offset)
    (toks : List Json.Token) (k : Nat) (tk : Json.Token)
    (hT : env "tape" = some (.ptr tb to')) (hK : env "k" = some (.int (k : Int)))
    (hrec : tapeRecords m tb (to' + 16) toks) (hget : toks.get? k = some tk)
    (hk2 : k + 2 < 2 ^ 64) :
    evalExpr env m
        (u64AtIndex (.var "tape" (.ptr .u64))
          (.arith .add (.const (.int 2) .u64) (.var "k" .u64) .u64)) =
      .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)) := by
  have hload := jsonMachineAux_tape_load m tb to' toks hrec hget
  obtain ⟨blk, hblk, hin⟩ := load_block_bounds hload
  have hin8 : to' + 16 + 8 * k + 8 ≤ blk.size := by simpa [Chunk.size] using hin
  have haddr : to' + (2 + k) * 8 = to' + 16 + 8 * k := jsonMachineAux_addr_eq to' k
  have hin' : to' + (2 + k) * 8 ≤ blk.size := jsonMachineAux_addr_le to' k blk.size hin8
  have hidx : evalExpr env m (.arith .add (.const (.int 2) .u64) (.var "k" .u64) .u64)
      = .ok (.int ((2 + k : Nat) : Int)) := by
    have h := eval_u64_add env m (.const (.int 2) .u64) (.var "k" .u64) 2 (k : Int)
      (by simp [evalExpr]) (by simp [evalExpr, hK]) (by decide) (by decide)
      (jsonMachineAux_nat_int_nonneg k) (jsonMachineAux_k_int_lt k hk2)
    have h' : ((2 : Int) + (k : Int)) % 2 ^ 64 = ((2 + k : Nat) : Int) :=
      jsonMachineAux_two_add_mod k hk2
    rw [h'] at h
    exact h
  have hev := eval_ptr_cell env m blk tb to' "tape"
    (.arith .add (.const (.int 2) .u64) (.var "k" .u64) .u64) (2 + k)
    hT hidx
    (show (Expr.arith .add (.const (.int 2) .u64) (.var "k" .u64) .u64).ty.interpret
        ((2 + k : Nat) : Int) = ((2 + k : Nat) : Int) from
      interpret_u64_of_lt (jsonMachineAux_two_add_lt k hk2))
    hblk hin'
  dsimp only [u64AtIndex]
  rw [hev, haddr]
  exact hload

/-- The loaded record word is canonical. -/
theorem jsonMachineAux_eval_load_canon (env : Env) (m : Mem) (tb : Block) (to' : Offset)
    (toks : List Json.Token) (k : Nat) (tk : Json.Token)
    (hT : env "tape" = some (.ptr tb to')) (hK : env "k" = some (.int (k : Int)))
    (hrec : tapeRecords m tb (to' + 16) toks) (hget : toks.get? k = some tk)
    (hk2 : k + 2 < 2 ^ 64) :
    0 ≤ (encodeRecord tk.kind tk.start tk.stop : Int) ∧
      (encodeRecord tk.kind tk.start tk.stop : Int) < 2 ^ 64 := by
  have hload := jsonMachineAux_tape_load m tb to' toks hrec hget
  exact jsonMachineAux_load_u64_range hload

/-- The tag the extern step receives is the token's `kindTag`. -/
theorem jsonMachineAux_eval_tag (env : Env) (m : Mem) (tb : Block) (to' : Offset)
    (toks : List Json.Token) (k : Nat) (tk : Json.Token)
    (hT : env "tape" = some (.ptr tb to')) (hK : env "k" = some (.int (k : Int)))
    (hrec : tapeRecords m tb (to' + 16) toks) (hget : toks.get? k = some tk)
    (hk2 : k + 2 < 2 ^ 64) :
    evalExpr env m
        (.arith .mod
          (u64AtIndex (.var "tape" (.ptr .u64))
            (.arith .add (.const (.int 2) .u64) (.var "k" .u64) .u64))
          (.const (.int 16) .u64) .u64) =
      .ok (.int (kindTag tk.kind : Int)) := by
  have hload := jsonMachineAux_eval_load env m tb to' toks k tk hT hK hrec hget hk2
  have hcan := jsonMachineAux_eval_load_canon env m tb to' toks k tk hT hK hrec hget hk2
  have henc : encodeRecord tk.kind tk.start tk.stop < 2 ^ 64 := by omega
  have hmod := eval_u64_mod16 env m _ (encodeRecord tk.kind tk.start tk.stop) hload henc
  rw [hmod, encodeRecord_mod]

/-- The top tag the extern step receives is the top frame's `stateCode`. -/
theorem jsonMachineAux_eval_stk_mod (env : Env) (m : Mem) (s : GState) (tl : List GState)
    (hS : env "stk" = some (.int ((jsonMachineAux_encStack (s :: tl) : Nat) : Int)))
    (hlen : (s :: tl).length ≤ 9) :
    evalExpr env m (.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64)
      = .ok (.int (stateCode s : Int)) := by
  have hlt := jsonMachineAux_encStack_lt (s :: tl) hlen
  have hmod := eval_u64_mod16 env m (.var "stk" .u64) (jsonMachineAux_encStack (s :: tl))
    (by simp [evalExpr, hS]) hlt
  rw [hmod, jsonMachineAux_encStack_mod]

/-- The external `grammar_step` call, stepped with its continuation. -/
theorem jsonMachineAux_extern_step (env : Env) (m : Mem) (tb : Block) (to' : Offset)
    (toks : List Json.Token) (k : Nat) (s : GState) (tl : List GState)
    (tk : Json.Token) (rest : Stmt) (kloop : Cont)
    (hT : env "tape" = some (.ptr tb to')) (hK : env "k" = some (.int (k : Int)))
    (hS : env "stk" = some (.int ((jsonMachineAux_encStack (s :: tl) : Nat) : Int)))
    (hrec : tapeRecords m tb (to' + 16) toks) (hget : toks.get? k = some tk)
    (hk2 : k + 2 < 2 ^ 64) (hlen : (s :: tl).length ≤ 9) :
    Step ⟨env, m,
        .extern grammarStepVerified
          [.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64,
           .arith .mod
            (u64AtIndex (.var "tape" (.ptr .u64))
              (.arith .add (.const (.int 2) .u64) (.var "k" .u64) .u64))
            (.const (.int 16) .u64) .u64]
          (some "w"),
        .seq rest kloop⟩
      (.step ⟨env.update "w" (.int (grammarStepWord (stateCode s) (kindTag tk.kind))), m,
        rest, kloop⟩) := by
  have h1 := jsonMachineAux_eval_stk_mod env m s tl hS hlen
  have h2 := jsonMachineAux_eval_tag env m tb to' toks k tk hT hK hrec hget hk2
  have hargs : evalExprs env m
      [.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64,
       .arith .mod
        (u64AtIndex (.var "tape" (.ptr .u64))
          (.arith .add (.const (.int 2) .u64) (.var "k" .u64) .u64))
        (.const (.int 16) .u64) .u64] =
      .ok [.int (stateCode s : Int), .int (kindTag tk.kind : Int)] := by
    simp [evalExprs, h1, h2]
  have hpre : grammarStepVerified.kernel.pre
      [.int (stateCode s : Int), .int (kindTag tk.kind : Int)] m = true := by
    rfl
  refine Step.extern hargs hpre ?_ (Resume.seq _ _ _ _)
  exact grammarStepKernel_exec (stateCode s) (kindTag tk.kind) m

/-! ## Actions in the packed word -/

/-- The packed word of an action, as a kind code plus sixteen times the child
code. -/
theorem jsonMachineAux_packTrans_form (a n c : Nat) :
    packTrans a n c = a + 4 * (n + 16 * c) := by
  unfold packTrans
  omega

/-- The action code is the low two bits of the packed word. -/
theorem jsonMachineAux_packTrans_mod4 (a n c : Nat) :
    packTrans a n c % 4 = a % 4 := by
  rw [jsonMachineAux_packTrans_form, Nat.add_mul_mod_self_left]

/-- Shifting the packed word down two bits leaves the kind code and below. -/
theorem jsonMachineAux_packTrans_div4 (a n c : Nat) :
    packTrans a n c / 4 = a / 4 + (n + 16 * c) := by
  rw [jsonMachineAux_packTrans_form, Nat.add_mul_div_left _ _ (by decide : 0 < 4)]

/-- The kind code is the second nibble of the packed word. -/
theorem jsonMachineAux_packTrans_div4_mod16 (a n c : Nat) (ha : a < 4) (hn : n < 16) :
    packTrans a n c / 4 % 16 = n := by
  rw [jsonMachineAux_packTrans_div4, Nat.div_eq_of_lt ha, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]

/-- The child code is the third nibble of the packed word. -/
theorem jsonMachineAux_packTrans_div64_mod16 (a n c : Nat) (ha : a < 4) (hn : n < 16)
    (hc : c < 16) : packTrans a n c / 64 % 16 = c := by
  have h : packTrans a n c = (a + 4 * n) + 64 * c := by
    unfold packTrans
    omega
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 64),
    Nat.div_eq_of_lt (by omega : a + 4 * n < 64), Nat.zero_add, Nat.mod_eq_of_lt hc]

/-- The action behind a packed word: replace, push, or pop. -/
theorem jsonMachineAux_action_of_map (s : GState) (k : Json.Kind) (a n c : Nat)
    (h : (stepState s k).map packTriple = some (a, n, c)) :
    (a = 1 ∧ ∃ t, stepState s k = some (.replace t) ∧ stateCode t = n ∧ c = 0) ∨
    (a = 2 ∧ ∃ t ch, stepState s k = some (.push t ch) ∧ stateCode t = n ∧
      stateCode ch = c) ∨
    (a = 3 ∧ stepState s k = some .pop ∧ n = 0 ∧ c = 0) := by
  cases hs : stepState s k with
  | none => rw [hs] at h; simp at h
  | some act =>
      rw [hs] at h
      simp only [Option.map_some, Option.some.injEq] at h
      cases act with
      | replace t =>
          injection h with h1 h2
          injection h2 with h2 h3
          exact Or.inl ⟨by omega, t, rfl, by omega, by omega⟩
      | push t ch =>
          injection h with h1 h2
          injection h2 with h2 h3
          exact Or.inr (Or.inl ⟨by omega, t, ch, rfl, by omega, by omega⟩)
      | pop =>
          injection h with h1 h2
          injection h2 with h2 h3
          exact Or.inr (Or.inr ⟨by omega, rfl, by omega, by omega⟩)

/-! ## One abstract step as a drive -/

/-- A replace action drives from the top frame to the new one. -/
theorem jsonMachineAux_drive_replace (s : GState) (tl : List GState) (k : Json.Kind)
    {t : GState} (h : stepState s k = some (.replace t)) :
    drive 9 (s :: tl) [k] = some (t :: tl) := by
  rw [drive_singleton]
  simp [stepStk, h, applyAction]

/-- A push action drives to the new top frame over the parent's frame. -/
theorem jsonMachineAux_drive_push (s : GState) (tl : List GState) (k : Json.Kind)
    {t ch : GState} (h : stepState s k = some (.push t ch))
    (hc : tl.length + 1 < 9) :
    drive 9 (s :: tl) [k] = some (ch :: t :: tl) := by
  rw [drive_singleton]
  simp [stepStk, h, applyAction, hc]

/-- A pop action drives to the frames below the top. -/
theorem jsonMachineAux_drive_pop (s : GState) (tl : List GState) (k : Json.Kind)
    (h : stepState s k = some .pop) :
    drive 9 (s :: tl) [k] = some tl := by
  rw [drive_singleton]
  simp [stepStk, h, applyAction]

/-- A table miss drives nowhere. -/
theorem jsonMachineAux_drive_none (s : GState) (tl : List GState) (k : Json.Kind)
    (h : stepState s k = none) :
    drive 9 (s :: tl) [k] = none := by
  rw [drive_singleton]
  simp [stepStk, h]

/-- Replacing the top frame keeps the pack below it. -/
theorem jsonMachineAux_encStack_replace (s : GState) (tl : List GState) (t : GState) :
    jsonMachineAux_encStack (s :: tl) - jsonMachineAux_encStack (s :: tl) % 16 +
        stateCode t = jsonMachineAux_encStack (t :: tl) := by
  rw [jsonMachineAux_encStack_sub, jsonMachineAux_encStack_cons, Nat.add_comm]

/-- Pushing a frame above the pack shifts the parent up one nibble. -/
theorem jsonMachineAux_encStack_push (s : GState) (tl : List GState) (t ch : GState) :
    (jsonMachineAux_encStack (s :: tl) - jsonMachineAux_encStack (s :: tl) % 16 +
        stateCode t) * 16 + stateCode ch = jsonMachineAux_encStack (ch :: t :: tl) := by
  rw [jsonMachineAux_encStack_sub, jsonMachineAux_encStack_cons,
    jsonMachineAux_encStack_cons]
  omega

/-! ## The loop's statements, invariant and variant -/

/-- The extern that reads the table's packed action word into `w`. -/
def jsonMachineActionStmt : Stmt :=
  .extern grammarStepVerified
    [.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64,
     .arith .mod
      (u64AtIndex (.var "tape" (.ptr .u64))
        (.arith .add (.const (.int 2) .u64) (.var "k" .u64) .u64))
      (.const (.int 16) .u64) .u64]
    (some "w")

/-- Refuse with `1` when the table has no entry for the pair. -/
def jsonMachineRefuseStmt : Stmt :=
  .ite (.cmp .eq (.var "w" .u64) (.const (.int 0) .u64))
    (.ret (some (.const (.int 1) .u64))) .skip

/-- The action dispatch on the packed word's low two bits: replace the top
frame, push the child under the nine-frame cap (or refuse with `3`), or pop. -/
def jsonMachineDispatchStmt : Stmt :=
  .ite
    (.cmp .eq (.arith .mod (.var "w" .u64) (.const (.int 4) .u64) .u64)
      (.const (.int 1) .u64))
    (.assign (.local "stk")
      (.arith .add
        (.arith .sub (.var "stk" .u64)
          (.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64) .u64)
        (.arith .mod
          (.arith .div (.var "w" .u64) (.const (.int 4) .u64) .u64)
          (.const (.int 16) .u64) .u64) .u64))
    (.ite
      (.cmp .eq (.arith .mod (.var "w" .u64) (.const (.int 4) .u64) .u64)
        (.const (.int 2) .u64))
      (.ite (.cmp .lt (.var "sp" .u64) (.const (.int 9) .u64))
        (.seq
          (.assign (.local "stk")
            (.arith .add
              (.arith .mul
                (.arith .add
                  (.arith .sub (.var "stk" .u64)
                    (.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64) .u64)
                  (.arith .mod
                    (.arith .div (.var "w" .u64) (.const (.int 4) .u64) .u64)
                    (.const (.int 16) .u64) .u64) .u64)
                (.const (.int 16) .u64) .u64)
              (.arith .mod
                (.arith .div (.var "w" .u64) (.const (.int 64) .u64) .u64)
                (.const (.int 16) .u64) .u64) .u64))
          (.assign (.local "sp")
            (.arith .add (.var "sp" .u64) (.const (.int 1) .u64) .u64)))
        (.ret (some (.const (.int 3) .u64))))
      (.seq
        (.assign (.local "stk")
          (.arith .div (.var "stk" .u64) (.const (.int 16) .u64) .u64))
        (.assign (.local "sp")
          (.arith .sub (.var "sp" .u64) (.const (.int 1) .u64) .u64))))

/-- Advance the tape cursor. -/
def jsonMachineAdvanceStmt : Stmt :=
  .assign (.local "k")
    (.arith .add (.var "k" .u64) (.const (.int 1) .u64) .u64)

/-- The statements after the extern in one loop pass. -/
def jsonMachineRestStmt : Stmt :=
  .seq jsonMachineRefuseStmt
    (.seq jsonMachineDispatchStmt (.seq jsonMachineAdvanceStmt .skip))

/-- The loop invariant: the packed stack is the list the reference machine
reaches on the token prefix consumed so far; the frame counter, the cursor and
the heap agree with it; and the stack never outgrows the prefix. -/
def jsonMachineInv (tb : Block) (to' : Offset) (toks : List Json.Token) (m₀ : Mem) :
    Env → Mem → Prop :=
  fun env m =>
    m = m₀ ∧
    env "tape" = some (.ptr tb to') ∧
    env "count" = some (.int (toks.length : Int)) ∧
    ∃ (k : Nat) (s : GState) (tl : List GState),
      env "k" = some (.int (k : Int)) ∧
      env "stk" = some (.int ((jsonMachineAux_encStack (s :: tl) : Nat) : Int)) ∧
      env "sp" = some (.int (((s :: tl).length : Nat) : Int)) ∧
      k ≤ toks.length ∧
      (s :: tl).length ≤ k + 1 ∧
      (s :: tl).length ≤ 9 ∧
      drive 9 [.docValue] (tapeKinds (toks.take k)) = some (s :: tl)

/-- The loop's variant: the tokens still to consume. -/
def jsonMachineVariant (env : Env) (m : Mem) : Nat :=
  match env "count", env "k" with
  | some (.int n), some (.int k) => n.toNat - k.toNat
  | _, _ => 0

/-- The environment the loop starts in: the parameters bound, then the four
locals the body initialises. -/
noncomputable def jsonMachineSetupEnv (tb : Block) (to' : Offset) (count : Nat) : Env :=
  ((((bindArgs jsonMachineFunc.params
      [.ptr tb to', .int (count : Int)]).update "k" (.int 0)).update
    "stk" (.int 0)).update "sp" (.int 1)).update "w" (.int 0)

theorem jsonMachineSetupEnv_tape (tb : Block) (to' : Offset) (count : Nat) :
    jsonMachineSetupEnv tb to' count "tape" = some (.ptr tb to') := by
  simp [jsonMachineSetupEnv, Env.update, bindArgs, jsonMachineFunc]

theorem jsonMachineSetupEnv_count (tb : Block) (to' : Offset) (count : Nat) :
    jsonMachineSetupEnv tb to' count "count" = some (.int (count : Int)) := by
  simp [jsonMachineSetupEnv, Env.update, bindArgs, jsonMachineFunc]

theorem jsonMachineSetupEnv_k (tb : Block) (to' : Offset) (count : Nat) :
    jsonMachineSetupEnv tb to' count "k" = some (.int (0 : Int)) := by
  simp [jsonMachineSetupEnv, Env.update]

theorem jsonMachineSetupEnv_stk (tb : Block) (to' : Offset) (count : Nat) :
    jsonMachineSetupEnv tb to' count "stk" = some (.int (0 : Int)) := by
  simp [jsonMachineSetupEnv, Env.update]

theorem jsonMachineSetupEnv_sp (tb : Block) (to' : Offset) (count : Nat) :
    jsonMachineSetupEnv tb to' count "sp" = some (.int (1 : Int)) := by
  simp [jsonMachineSetupEnv, Env.update]

theorem jsonMachineAux_cond_eval (env : Env) (m : Mem) {k n : Nat}
    (hk : env "k" = some (.int (k : Int))) (hn : env "count" = some (.int (n : Int)))
    (hk64 : k < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalCond env m jsonMachineCond = .ok (decide (k < n)) :=
  evalCond_lt_var env m "k" "count" k n hk hn hk64 hn64

/-- The refusal test `w == 0` reads off the natural value. -/
theorem jsonMachineAux_refuse_eval (env : Env) (m : Mem) {v : Nat}
    (hw : env "w" = some (.int (v : Int))) :
    evalCond env m (.cmp .eq (.var "w" .u64) (.const (.int 0) .u64)) =
      .ok (decide (v = 0)) := by
  have h := evalCond_eq_const env m "w" v 0 hw
  simpa using h

theorem jsonMachineAux_cond_ok (env : Env) (m : Mem) {k n : Nat}
    (hk : env "k" = some (.int (k : Int))) (hn : env "count" = some (.int (n : Int))) :
    evalCond env m jsonMachineCond =
      .ok (decide ((k : Int) % 2 ^ 64 < (n : Int) % 2 ^ 64)) := by
  simp [jsonMachineCond, evalCond, evalExpr, hk, hn, Val.compare, Val.truthy, Expr.ty,
    Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize]

theorem jsonMachineVariant_eq (env : Env) (m : Mem) {k n : Nat}
    (hk : env "k" = some (.int (k : Int))) (hn : env "count" = some (.int (n : Int))) :
    jsonMachineVariant env m = n - k := by
  simp [jsonMachineVariant, hk, hn]

/-! ## Conditions and expression values -/

/-- Equality of two `u64` expressions reads off the natural comparison. -/
theorem jsonMachineAux_eval_eq (env : Env) (m : Mem) (e : Expr) (v c : Nat)
    (he : evalExpr env m e = .ok (.int (v : Int))) (hv : v < 2 ^ 64) (hc : c < 2 ^ 64) :
    evalCond env m (.cmp .eq e (.const (.int (c : Int)) .u64)) = .ok (decide (v = c)) := by
  cases hd : decide (v = c) <;>
    simp [evalCond, evalExpr, he, Val.compare, Val.truthy, Expr.ty, hd,
      interpret_u64_of_lt hv, interpret_u64_of_lt hc] <;>
    first
      | exact fun h => of_decide_eq_false hd (by exact_mod_cast h)
      | exact_mod_cast of_decide_eq_true hd

/-- The action code test `w % 4 == 1`. -/
theorem jsonMachineAux_eval_mod4 (env : Env) (m : Mem) {v : Nat}
    (hw : env "w" = some (.int (v : Int))) (hv : v < 2 ^ 64) :
    evalCond env m
        (.cmp .eq (.arith .mod (.var "w" .u64) (.const (.int 4) .u64) .u64)
          (.const (.int 1) .u64)) = .ok (decide (v % 4 = 1)) :=
  jsonMachineAux_eval_eq env m _ (v % 4) 1
    (eval_u64_mod4 env m (.var "w" .u64) v (by simp [evalExpr, hw]) hv)
    (by omega) (by decide)

/-- Casting a natural sum into `Int`. -/
theorem jsonMachineAux_int_nat_add {a b : Nat} :
    ((a : Int) + (b : Int)) = ((a + b : Nat) : Int) := by
  rw [Int.natCast_add]

/-- Casting a natural product into `Int`. -/
theorem jsonMachineAux_int_nat_mul {a b : Nat} :
    ((a : Int) * (b : Int)) = ((a * b : Nat) : Int) := by
  rw [Int.natCast_mul]

/-- Casting a natural successor into `Int`. -/
theorem jsonMachineAux_int_nat_add_one (a : Nat) :
    ((a : Int) + 1) = ((a + 1 : Nat) : Int) :=
  (Int.natCast_add a 1).symm

/-- Casting a natural difference into `Int`. -/
theorem jsonMachineAux_int_nat_sub {a b : Nat} (h : b ≤ a) :
    ((a : Int) - (b : Int)) = ((a - b : Nat) : Int) :=
  (Int.ofNat_sub h).symm

/-- The `w / 4 % 16` field. -/
theorem jsonMachineAux_eval_div4_mod16 (env : Env) (m : Mem) {v : Nat}
    (hw : env "w" = some (.int (v : Int))) (hv : v < 2 ^ 64) :
    evalExpr env m
        (.arith .mod (.arith .div (.var "w" .u64) (.const (.int 4) .u64) .u64)
          (.const (.int 16) .u64) .u64) = .ok (.int ((v / 4 % 16 : Nat) : Int)) :=
  eval_u64_div4_mod16 env m (.var "w" .u64) v (by simp [evalExpr, hw]) hv

/-- The `w / 64 % 16` field. -/
theorem jsonMachineAux_eval_div64_mod16 (env : Env) (m : Mem) {v : Nat}
    (hw : env "w" = some (.int (v : Int))) (hv : v < 2 ^ 64) :
    evalExpr env m
        (.arith .mod (.arith .div (.var "w" .u64) (.const (.int 64) .u64) .u64)
          (.const (.int 16) .u64) .u64) = .ok (.int ((v / 64 % 16 : Nat) : Int)) :=
  eval_u64_mod16 env m _ (v / 64)
    (eval_u64_div64 env m (.var "w" .u64) v (by simp [evalExpr, hw]) hv) (by omega)

/-- `stk - stk % 16` clears the top frame's nibble. -/
theorem jsonMachineAux_eval_stkBase (env : Env) (m : Mem) {v : Nat}
    (hstk : env "stk" = some (.int (v : Int))) (hv : v < 2 ^ 64) :
    evalExpr env m
        (.arith .sub (.var "stk" .u64)
          (.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64) .u64)
      = .ok (.int ((v - v % 16 : Nat) : Int)) := by
  have hmod := eval_u64_mod16 env m (.var "stk" .u64) v (by simp [evalExpr, hstk]) hv
  have h := jsonMachineAux_eval_sub env m (.var "stk" .u64)
    (.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64)
    (v : Int) ((v % 16 : Nat) : Int)
    (by simp [evalExpr, hstk]) hmod
    (jsonMachineAux_nat_int_nonneg v) (jsonMachineAux_nat_int_lt hv)
    (by omega) (by exact_mod_cast (Nat.lt_of_le_of_lt (Nat.mod_le v 16) hv))
  have hval : (((v : Int) - ((v % 16 : Nat) : Int)) % 2 ^ 64) =
      ((v - v % 16 : Nat) : Int) := by
    rw [jsonMachineAux_int_nat_sub (Nat.mod_le v 16), nat_mod_2_64 _ (by omega)]
  rw [hval] at h
  exact h

/-- The replace assignment stores the new top frame's code in the low nibble. -/
theorem jsonMachineAux_eval_replace (env : Env) (m : Mem) (s t : GState) (tl : List GState)
    {a n c : Nat}
    (hstk : env "stk" = some
      (.int ((jsonMachineAux_encStack (s :: tl) : Nat) : Int)))
    (hw : env "w" = some (.int ((packTrans a n c : Nat) : Int)))
    (ha : a < 4) (hn : n < 16) (ht : stateCode t = n)
    (hlen : tl.length + 1 ≤ 9) (hw64 : packTrans a n c < 2 ^ 64) :
    evalExpr env m
        (.arith .add
          (.arith .sub (.var "stk" .u64)
            (.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64) .u64)
          (.arith .mod
            (.arith .div (.var "w" .u64) (.const (.int 4) .u64) .u64)
            (.const (.int 16) .u64) .u64) .u64)
      = .ok (.int ((jsonMachineAux_encStack (t :: tl) : Nat) : Int)) := by
  have hstk64 : jsonMachineAux_encStack (s :: tl) < 2 ^ 64 :=
    jsonMachineAux_encStack_lt _ hlen
  have hsub := jsonMachineAux_eval_stkBase env m hstk hstk64
  have hdivE := jsonMachineAux_eval_div4_mod16 env m hw hw64
  rw [jsonMachineAux_packTrans_div4_mod16 a n c ha hn] at hdivE
  have hA64 : jsonMachineAux_encStack (s :: tl) - jsonMachineAux_encStack (s :: tl) % 16 <
      2 ^ 64 := by
    have := Nat.mod_le (jsonMachineAux_encStack (s :: tl)) 16
    omega
  have hn64 : n < 2 ^ 64 := by omega
  have hadd := eval_u64_add env m _ _ _ _ hsub hdivE
    (by omega) (by exact_mod_cast hA64) (by omega) (by exact_mod_cast hn64)
  have hsum : (jsonMachineAux_encStack (s :: tl) - jsonMachineAux_encStack (s :: tl) % 16) +
      n = jsonMachineAux_encStack (t :: tl) := by
    rw [← ht, jsonMachineAux_encStack_replace]
  have hcast := jsonMachineAux_int_nat_add
    (a := jsonMachineAux_encStack (s :: tl) - jsonMachineAux_encStack (s :: tl) % 16)
    (b := n)
  rw [hcast, hsum] at hadd
  rw [nat_mod_2_64 (jsonMachineAux_encStack (t :: tl))
    (jsonMachineAux_encStack_lt _ (by omega))] at hadd
  exact hadd

/-- The push assignment stores the parent's new code above the child's. -/
theorem jsonMachineAux_eval_pushStk (env : Env) (m : Mem) (s t ch : GState)
    (tl : List GState) {n c : Nat}
    (hstk : env "stk" = some
      (.int ((jsonMachineAux_encStack (s :: tl) : Nat) : Int)))
    (hw : env "w" = some (.int ((packTrans 2 n c : Nat) : Int)))
    (hn : n < 16) (hc : c < 16) (ht : stateCode t = n) (hch : stateCode ch = c)
    (hlen : tl.length + 1 ≤ 8) (hw64 : packTrans 2 n c < 2 ^ 64) :
    evalExpr env m
        (.arith .add
          (.arith .mul
            (.arith .add
              (.arith .sub (.var "stk" .u64)
                (.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64) .u64)
              (.arith .mod
                (.arith .div (.var "w" .u64) (.const (.int 4) .u64) .u64)
                (.const (.int 16) .u64) .u64) .u64)
            (.const (.int 16) .u64) .u64)
          (.arith .mod
            (.arith .div (.var "w" .u64) (.const (.int 64) .u64) .u64)
            (.const (.int 16) .u64) .u64) .u64)
      = .ok (.int ((jsonMachineAux_encStack (ch :: t :: tl) : Nat) : Int)) := by
  have hlen9 : tl.length + 1 ≤ 9 := by omega
  have hstk64 : jsonMachineAux_encStack (s :: tl) < 2 ^ 64 :=
    jsonMachineAux_encStack_lt _ hlen9
  have hlenT : tl.length + 1 ≤ 9 := by omega
  have hbase := jsonMachineAux_eval_replace (env := env) (m := m) (s := s) (t := t) (tl := tl)
    (a := 2) (n := n) (c := c) hstk hw (by decide) hn ht hlen9 hw64
  have hbase64 : jsonMachineAux_encStack (t :: tl) < 2 ^ 64 := by
    exact Nat.lt_of_lt_of_le (jsonMachineAux_encStack_lt_small _ hlenT) (by decide)
  have hmul := jsonMachineAux_eval_mul env m _ (.const (.int 16) .u64)
    ((jsonMachineAux_encStack (t :: tl) : Nat) : Int) ((16 : Nat) : Int) hbase
    (by simp [evalExpr])
    (by omega) (by exact_mod_cast hbase64) (by decide) (by decide)
  have hmul64 : jsonMachineAux_encStack (t :: tl) * 16 < 2 ^ 64 := by
    have h5 : jsonMachineAux_encStack (t :: tl) < 68719476736 :=
      jsonMachineAux_encStack_lt_small _ hlenT
    have h6 : jsonMachineAux_encStack (t :: tl) * 16 < 1099511627776 := by omega
    exact Nat.lt_of_lt_of_le h6 (by decide)
  have hmulE : evalExpr env m
      (.arith .mul
        (.arith .add
          (.arith .sub (.var "stk" .u64)
            (.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64) .u64)
          (.arith .mod
            (.arith .div (.var "w" .u64) (.const (.int 4) .u64) .u64)
            (.const (.int 16) .u64) .u64) .u64)
        (.const (.int 16) .u64) .u64)
      = .ok (.int ((jsonMachineAux_encStack (t :: tl) * 16 : Nat) : Int)) := by
    have hcast : ((jsonMachineAux_encStack (t :: tl) : Nat) : Int) * ((16 : Nat) : Int) =
        ((jsonMachineAux_encStack (t :: tl) * 16 : Nat) : Int) :=
      jsonMachineAux_int_nat_mul
    have hval : (((jsonMachineAux_encStack (t :: tl) : Nat) : Int) *
        ((16 : Nat) : Int)) % 2 ^ 64 = ((jsonMachineAux_encStack (t :: tl) * 16 : Nat) : Int) := by
      rw [hcast, nat_mod_2_64 (jsonMachineAux_encStack (t :: tl) * 16) hmul64]
    rw [hval] at hmul
    exact hmul
  have hdivE := jsonMachineAux_eval_div64_mod16 env m hw hw64
  rw [jsonMachineAux_packTrans_div64_mod16 2 n c (by decide) hn hc] at hdivE
  have hc64 : c < 2 ^ 64 := by omega
  have hadd := eval_u64_add env m _ _ _ _ hmulE hdivE
    (by omega) (by exact_mod_cast hmul64) (by omega) (by exact_mod_cast hc64)
  have hsum : jsonMachineAux_encStack (t :: tl) * 16 + c =
      jsonMachineAux_encStack (ch :: t :: tl) := by
    rw [← hch, ← jsonMachineAux_encStack_replace s tl t]
    exact jsonMachineAux_encStack_push s tl t ch
  have hcast := jsonMachineAux_int_nat_add
    (a := jsonMachineAux_encStack (t :: tl) * 16) (b := c)
  rw [hcast, hsum] at hadd
  have hch9 : tl.length + 2 ≤ 9 := by omega
  rw [nat_mod_2_64 (jsonMachineAux_encStack (ch :: t :: tl))
    (jsonMachineAux_encStack_lt _ hch9)] at hadd
  exact hadd

/-- The push branch's frame counter. -/
theorem jsonMachineAux_eval_pushSp (env : Env) (m : Mem) (s t ch : GState)
    (tl : List GState)
    (hsp : env "sp" = some (.int (((s :: tl).length : Nat) : Int)))
    (hlen : tl.length + 1 ≤ 8) :
    evalExpr env m (.arith .add (.var "sp" .u64) (.const (.int 1) .u64) .u64)
      = .ok (.int (((ch :: t :: tl).length : Nat) : Int)) := by
  have hlen64 : (s :: tl).length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hlen (by decide : (8 : Nat) < 2 ^ 64)
  have h := eval_u64_add env m (.var "sp" .u64) (.const (.int 1) .u64)
    (((s :: tl).length : Nat) : Int) 1
    (by simp [evalExpr, hsp]) (by simp [evalExpr])
    (by omega) (by exact_mod_cast hlen64) (by decide) (by decide)
  have h1 : (((s :: tl).length : Nat) : Int) + 1 =
      (((ch :: t :: tl).length : Nat) : Int) := by
    have heq : (ch :: t :: tl).length = (s :: tl).length + 1 := by
      simp [List.length_cons]
    rw [heq, jsonMachineAux_int_nat_add_one]
  rw [h1] at h
  have hch9 : (ch :: t :: tl).length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega : tl.length + 2 ≤ 9) (by decide : (9 : Nat) < 2 ^ 64)
  rw [nat_mod_2_64 ((ch :: t :: tl).length) hch9] at h
  exact h

/-- The pop branch's packed stack. -/
theorem jsonMachineAux_eval_popStk (env : Env) (m : Mem) (s : GState) (tl : List GState)
    (hstk : env "stk" = some
      (.int ((jsonMachineAux_encStack (s :: tl) : Nat) : Int)))
    (hlen : tl.length + 1 ≤ 9) :
    evalExpr env m (.arith .div (.var "stk" .u64) (.const (.int 16) .u64) .u64)
      = .ok (.int ((jsonMachineAux_encStack tl : Nat) : Int)) := by
  have hstk64 : jsonMachineAux_encStack (s :: tl) < 2 ^ 64 :=
    jsonMachineAux_encStack_lt _ hlen
  have h := jsonMachineAux_eval_div16 env m (.var "stk" .u64)
    (jsonMachineAux_encStack (s :: tl)) (by simp [evalExpr, hstk]) hstk64
  rw [jsonMachineAux_encStack_div] at h
  exact h

/-- The pop branch's frame counter. -/
theorem jsonMachineAux_eval_popSp (env : Env) (m : Mem) (s : GState) (tl : List GState)
    (hsp : env "sp" = some (.int (((s :: tl).length : Nat) : Int)))
    (hlen : tl.length + 1 < 2 ^ 64) :
    evalExpr env m (.arith .sub (.var "sp" .u64) (.const (.int 1) .u64) .u64)
      = .ok (.int ((tl.length : Nat) : Int)) := by
  have h := eval_u64_sub_one env m "sp" ((s :: tl).length) hsp (by simp) hlen
  have h1 : (s :: tl).length - 1 = tl.length := by simp [List.length_cons]
  rw [h1] at h
  exact h

/-- The cursor advance. -/
theorem jsonMachineAux_eval_advance (env : Env) (m : Mem) (k : Nat)
    (hk : env "k" = some (.int (k : Int))) (hk1 : k + 1 < 2 ^ 64) :
    evalExpr env m (.arith .add (.var "k" .u64) (.const (.int 1) .u64) .u64)
      = .ok (.int ((k + 1 : Nat) : Int)) := by
  have hk64 : k < 2 ^ 64 := by omega
  have h := eval_u64_add env m (.var "k" .u64) (.const (.int 1) .u64) (k : Int) 1
    (by simp [evalExpr, hk]) (by simp [evalExpr])
    (by omega) (by exact_mod_cast hk64) (by decide) (by decide)
  have h1 : (k : Int) + 1 = ((k + 1 : Nat) : Int) :=
    jsonMachineAux_int_nat_add_one k
  rw [h1] at h
  rw [nat_mod_2_64 (k + 1) hk1] at h
  exact h

/-- Comparing a natural cast with the integer one is comparing with one. -/
theorem jsonMachineAux_decide_int_eq_one (n : Nat) :
    decide ((n : Int) = 1) = decide (n = 1) := by
  cases h : decide (n = 1) with
  | true =>
      have hn : n = 1 := of_decide_eq_true h
      subst hn
      rfl
  | false =>
      have hne : n ≠ 1 := fun hn => of_decide_eq_false h hn
      have hne' : (n : Int) ≠ 1 := fun hn => hne (Int.ofNat.inj hn)
      rw [decide_eq_false_iff_not]
      exact hne'

/-- The `andThen` of two conditions whose values are `0`/`1` words evaluates as
the conjunction of their booleans. -/
theorem jsonMachineAux_andThen_eval (env : Env) (m : Mem) (a b : Expr) (ba bb : Bool)
    (ha : evalExpr env m a = .ok (.int (if ba then 1 else 0)))
    (hb : evalExpr env m b = .ok (.int (if bb then 1 else 0))) :
    evalCond env m (.andThen a b) = .ok (ba && bb) := by
  unfold evalCond
  simp only [evalExpr]
  rw [ha]
  cases ba <;> cases bb <;> simp [Val.truthy, hb]

set_option maxRecDepth 1000000 in
/-- The exit test reads off the frame counter and the top state code, in the
integer comparisons the evaluator produces. -/
theorem jsonMachineAux_exitCond_eval (env : Env) (m : Mem) {sp stk : Nat}
    (hsp : env "sp" = some (.int (sp : Int)))
    (hstk : env "stk" = some (.int (stk : Int)))
    (hsp64 : sp < 2 ^ 64) (hstk64 : stk < 2 ^ 64) :
    evalCond env m jsonMachineExitCond =
      .ok (decide ((sp : Int) = 1) && decide (((stk % 16 : Nat) : Int) = 1)) := by
  have hspE : evalExpr env m (.var "sp" .u64) = .ok (.int (sp : Int)) := by
    simp [evalExpr, hsp]
  have hmodE := eval_u64_mod16 env m (.var "stk" .u64) stk
    (by simp [evalExpr, hstk]) hstk64
  have hcmp1 : evalExpr env m (.cmp .eq (.var "sp" .u64) (.const (.int 1) .u64))
      = .ok (.int (if decide ((sp : Int) = 1) then 1 else 0)) := by
    simp only [evalExpr]
    rw [hsp]
    simp [Val.compare, Expr.ty, interpret_u64_of_lt hsp64]
  have hcmp2 : evalExpr env m
      (.cmp .eq (.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64)
        (.const (.int 1) .u64))
      = .ok (.int (if decide (((stk % 16 : Nat) : Int) = 1) then 1 else 0)) := by
    have e1 : ((stk : Int) % 18446744073709551616) = (stk : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have e2 : ((stk : Int)).tmod 16 = ((stk : Int) % 16) :=
      Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg stk)
    have e3 : (((stk : Int) % 16)) % 18446744073709551616 = ((stk : Int) % 16) :=
      Int.emod_eq_of_lt (Int.emod_nonneg _ (by decide)) (by
        have h := Int.emod_lt_of_pos (stk : Int) (by decide : (0 : Int) < 16)
        have := Int.natCast_nonneg stk
        omega)
    have hAB : (((stk : Int) % 18446744073709551616).tmod 16 % 18446744073709551616 = 1) ↔
        ((stk : Int) % 16 = 1) := by
      rw [e1, e2, e3]
    simp only [evalExpr]
    rw [hstk]
    simp [Val.compare, Val.arith, Val.ofSigned, Ty.interpret, Ty.isSigned, Ty.bitWidth,
      Val.normalize, Expr.ty, interpret_u64_of_lt hstk64]
    by_cases h : ((stk : Int) % 16 = 1)
    · rw [if_pos (hAB.mpr h), if_pos h]
    · rw [if_neg (fun hv => h (hAB.mp hv)), if_neg h]
  exact jsonMachineAux_andThen_eval env m _ _ _ _ hcmp1 hcmp2

/-! ## Loop exit and the total-correctness proof -/

/-- A drive result is the accepting stack exactly when it is the one-frame
`docDone` stack. -/
theorem jsonMachineAux_drive_done_iff {s : GState} {tl : List GState} :
    (some (s :: tl) = (some [.docDone] : Option (List GState))) ↔
      (s :: tl).length = 1 ∧ stateCode s = 1 := by
  constructor
  · intro h
    have h' : s :: tl = [.docDone] := by injection h
    injection h' with hs ht
    subst hs
    subst ht
    exact ⟨rfl, rfl⟩
  · rintro ⟨hlen, hcode⟩
    have hnil : tl = [] := by
      have h : tl.length = 0 := by
        have h' : tl.length + 1 = 1 := by simpa [List.length_cons] using hlen
        omega
      exact List.eq_nil_of_length_eq_zero h
    have hsl : s :: tl = [s] := by rw [hnil]
    have hdoc : s = .docDone := stateCode_inj (by rw [hcode]; rfl)
    rw [hsl, hdoc]

/-- The machine's terminal outcomes: a return satisfying the contract's
postcondition. -/
def jsonMachineOutcomePost (tb : Block) (to' : Offset) (toks : List Json.Token) (m₀ : Mem)
    (o : Outcome) : Prop :=
  ∃ v m', o = .ret v m' ∧
    jsonMachinePost [.ptr tb to', .int (toks.length : Int)] m₀ v m'

/-- The loop starts with the empty pack, one frame and the whole token list
ahead. -/
theorem jsonMachine_inv_init (tb : Block) (to' : Offset) (toks : List Json.Token) (m : Mem) :
    jsonMachineInv tb to' toks m (jsonMachineSetupEnv tb to' toks.length) m := by
  refine ⟨rfl, jsonMachineSetupEnv_tape tb to' toks.length,
    jsonMachineSetupEnv_count tb to' toks.length, 0, .docValue, [],
    jsonMachineSetupEnv_k tb to' toks.length, ?_, ?_, Nat.zero_le _, ?_, ?_, ?_⟩
  · simpa [jsonMachineAux_encStack, stateCode] using jsonMachineSetupEnv_stk tb to' toks.length
  · simpa using jsonMachineSetupEnv_sp tb to' toks.length
  · simp
  · simp
  · simp [tapeKinds, drive]

/-- A successful run on a non-`docDone` stack reports `invalid`. -/
theorem machineStatus_eq_invalid_of_drive_of_ne {toks : List Json.Token}
    {stk : List GState}
    (hdrive : drive 9 [.docValue] (tapeKinds toks) = some stk)
    (hne : drive 9 [.docValue] (tapeKinds toks) ≠ some [.docDone]) :
    machineStatus toks = .invalid := by
  have hcons := consume_eq_of_drive 9 [.docValue] toks 0 hdrive
  have hstk : stk ≠ [.docDone] := by
    intro h
    exact hne (by rw [hdrive, h])
  rw [machineStatus_eq_of_consume toks (0 + toks.length) stk hcons]
  unfold machineStatusStep
  rw [if_pos (by simp)]
  rw [if_neg hstk]

/-- The accepting exit test returns `0`. -/
theorem jsonMachine_exitTrue (tb : Block) (to' : Offset) (toks : List Json.Token)
    (m₀ : Mem) (env : Env) (m : Mem) (hrec : tapeRecords m₀ tb (to' + 16) toks)
    (hm : m = m₀)
    (hdone : drive 9 [.docValue] (tapeKinds toks) = some [.docDone])
    (hcondT : evalCond env m jsonMachineExitCond = .ok true) :
    ∃ o, jsonMachineOutcomePost tb to' toks m₀ o ∧
      HaltsTo ⟨env, m, jsonMachineTail, .stop⟩ o := by
  have hms : machineStatus toks = .ok := (machineStatus_ok_iff toks).2 hdone
  refine ⟨.ret (.int 0) m, ⟨.int 0, m, rfl, ?_⟩, ?_⟩
  · refine ⟨tb, to', toks.length, toks, rfl, rfl, hrec, hm, ?_⟩
    rw [hms]
    simp [Json.Abi.statusCode]
  · refine HaltsTo.step Step.seq (HaltsTo.step (Step.iteTrue hcondT)
      (HaltsTo.ret (Step.retSomeResume (by simp [evalExpr]) (ResumeRet_finishRet env m _ (.int 0)))))

/-- The refusing exit test returns `1`. -/
theorem jsonMachine_exitFalse (tb : Block) (to' : Offset) (toks : List Json.Token)
    (m₀ : Mem) (env : Env) (m : Mem) (hrec : tapeRecords m₀ tb (to' + 16) toks)
    (hm : m = m₀) {stk : List GState}
    (hdrive : drive 9 [.docValue] (tapeKinds toks) = some stk)
    (hne : drive 9 [.docValue] (tapeKinds toks) ≠ some [.docDone])
    (hcondF : evalCond env m jsonMachineExitCond = .ok false) :
    ∃ o, jsonMachineOutcomePost tb to' toks m₀ o ∧
      HaltsTo ⟨env, m, jsonMachineTail, .stop⟩ o := by
  have hms : machineStatus toks = .invalid :=
    machineStatus_eq_invalid_of_drive_of_ne hdrive hne
  refine ⟨.ret (.int 1) m, ⟨.int 1, m, rfl, ?_⟩, ?_⟩
  · refine ⟨tb, to', toks.length, toks, rfl, rfl, hrec, hm, ?_⟩
    rw [hms]
    simp [Json.Abi.statusCode]
  · refine HaltsTo.step Step.seq (HaltsTo.step (Step.iteFalse hcondF)
      (HaltsTo.step (Step.skip (Resume_finish env m _))
        (HaltsTo.ret (Step.retSomeResume (by simp [evalExpr])
          (ResumeRet_finishRet env m _ (.int 1))))))

/-- After the loop, the exit test decides the status from the packed stack and
the reference run over the whole tape. -/
theorem jsonMachine_exitTail (tb : Block) (to' : Offset) (toks : List Json.Token) (m₀ : Mem)
    (hrec : tapeRecords m₀ tb (to' + 16) toks) (hc2 : toks.length + 2 < 2 ^ 64) :
    ∀ (env : Env) (m : Mem), jsonMachineInv tb to' toks m₀ env m →
      evalCond env m jsonMachineCond = .ok false →
      ∃ o, jsonMachineOutcomePost tb to' toks m₀ o ∧
        HaltsTo ⟨env, m, jsonMachineTail, .stop⟩ o := by
  intro env m hI hcond
  obtain ⟨hm, htape, hcount, k, s, tl, hk, hstk, hsp, hklen, hsplen, hsplen9, hdrive⟩ := hI
  have hrec₀ : tapeRecords m₀ tb (to' + 16) toks := hrec
  rw [← hm] at hrec
  have hk64 : k < 2 ^ 64 := by omega
  have hn64 : toks.length < 2 ^ 64 := by omega
  have hcondE := jsonMachineAux_cond_eval env m hk hcount hk64 hn64
  rw [hcondE] at hcond
  have hkge : ¬ k < toks.length := by
    intro hlt
    rw [decide_eq_true hlt] at hcond
    exact absurd hcond (by simp)
  have hkeq : k = toks.length := by omega
  have htake : toks.take k = toks := by rw [hkeq]; exact List.take_length
  rw [htake] at hdrive
  have hlen9 : tl.length + 1 ≤ 9 := hsplen9
  have hstk64 : jsonMachineAux_encStack (s :: tl) < 2 ^ 64 :=
    jsonMachineAux_encStack_lt _ hlen9
  have hsp64 : (s :: tl).length < 2 ^ 64 := by
    have hh : tl.length + 1 < 2 ^ 64 := by omega
    exact hh
  have hcondExit := jsonMachineAux_exitCond_eval env m hsp hstk hsp64 hstk64
  have hcondExit' : evalCond env m jsonMachineExitCond =
      .ok (decide ((s :: tl).length = 1) &&
        decide (jsonMachineAux_encStack (s :: tl) % 16 = 1)) := by
    rw [hcondExit, jsonMachineAux_decide_int_eq_one ((s :: tl).length),
      jsonMachineAux_decide_int_eq_one (jsonMachineAux_encStack (s :: tl) % 16)]
  cases h1 : decide ((s :: tl).length = 1) with
  | true =>
    cases h2 : decide (jsonMachineAux_encStack (s :: tl) % 16 = 1) with
    | true =>
      have hcondT : evalCond env m jsonMachineExitCond = .ok true := by
        rw [hcondExit', h1, h2] <;> rfl
      have hcode : stateCode s = 1 := by
        rw [← jsonMachineAux_encStack_mod]
        exact of_decide_eq_true h2
      have hdone : drive 9 [.docValue] (tapeKinds toks) = some [.docDone] := by
        rw [hdrive]
        exact jsonMachineAux_drive_done_iff.mpr ⟨of_decide_eq_true h1, hcode⟩
      exact jsonMachine_exitTrue tb to' toks m₀ env m hrec₀ hm hdone hcondT
    | false =>
      have hcondF : evalCond env m jsonMachineExitCond = .ok false := by
        rw [hcondExit', h1, h2] <;> rfl
      have hne : drive 9 [.docValue] (tapeKinds toks) ≠ some [.docDone] := by
        intro h
        rw [h] at hdrive
        obtain ⟨_, hcode⟩ := jsonMachineAux_drive_done_iff.mp hdrive.symm
        exact (of_decide_eq_false h2) (by rw [jsonMachineAux_encStack_mod]; exact hcode)
      exact jsonMachine_exitFalse tb to' toks m₀ env m hrec₀ hm hdrive hne hcondF
  | false =>
    have hcondF : evalCond env m jsonMachineExitCond = .ok false := by
      rw [hcondExit', h1] <;> rfl
    have hne : drive 9 [.docValue] (tapeKinds toks) ≠ some [.docDone] := by
      intro h
      rw [h] at hdrive
      obtain ⟨hlen1, _⟩ := jsonMachineAux_drive_done_iff.mp hdrive.symm
      exact (of_decide_eq_false h1) hlen1
    exact jsonMachine_exitFalse tb to' toks m₀ env m hrec₀ hm hdrive hne hcondF

/-- The loop's exit case for `while_rule`. -/
theorem jsonMachine_hexit (tb : Block) (to' : Offset) (toks : List Json.Token) (m₀ : Mem)
    (hrec : tapeRecords m₀ tb (to' + 16) toks) (hc2 : toks.length + 2 < 2 ^ 64) :
    ∀ (env : Env) (m : Mem), jsonMachineInv tb to' toks m₀ env m →
      evalCond env m jsonMachineCond = .ok false →
      ∃ o, jsonMachineOutcomePost tb to' toks m₀ o ∧
        HaltFrom (finish env m jsonMachineLoopK) o := by
  intro env m hI hcond
  obtain ⟨o, hpost, hhalt⟩ := jsonMachine_exitTail tb to' toks m₀ hrec hc2 env m hI hcond
  have hfin : finish env m jsonMachineLoopK = .step ⟨env, m, jsonMachineTail, .stop⟩ := rfl
  rw [hfin]
  exact ⟨o, hpost, HaltFrom.step hhalt⟩

/-- The loop condition never faults. -/
theorem jsonMachine_hfault (tb : Block) (to' : Offset) (toks : List Json.Token) (m₀ : Mem) :
    ∀ (env : Env) (m : Mem) (f : Fault), jsonMachineInv tb to' toks m₀ env m →
      evalCond env m jsonMachineCond = .error f →
      jsonMachineOutcomePost tb to' toks m₀ (.fault f) := by
  intro env m f hI herr
  obtain ⟨hm, htape, hcount, k, s, tl, hk, hstk, hsp, hklen, hsplen, hdrive⟩ := hI
  have hok := jsonMachineAux_cond_ok env m hk hcount
  rw [hok] at herr
  exact absurd herr (by simp)

/-- The setup statements and the loop entry, as a finite step sequence. -/
theorem jsonMachine_setup (tb : Block) (to' : Offset) (count : Nat) (m : Mem) :
    Steps
      ⟨bindArgs jsonMachineFunc.params [.ptr tb to', .int (count : Int)], m,
        jsonMachineBody, .stop⟩
      ⟨jsonMachineSetupEnv tb to' count, m,
        .while jsonMachineCond jsonMachineStepBody, jsonMachineLoopK⟩ := by
  let env0 : Env := bindArgs jsonMachineFunc.params [.ptr tb to', .int (count : Int)]
  let env1 : Env := env0.update "k" (.int 0)
  let env2 : Env := env1.update "stk" (.int 0)
  let env3 : Env := env2.update "sp" (.int 1)
  let env4 : Env := env3.update "w" (.int 0)
  let a1 : Stmt := .assign (.local "k") (.const (.int 0) .u64)
  let a2 : Stmt := .assign (.local "stk") (.const (.int 0) .u64)
  let a3 : Stmt := .assign (.local "sp") (.const (.int 1) .u64)
  let a4 : Stmt := .assign (.local "w") (.const (.int 0) .u64)
  let R4 : Stmt := .seq (.while jsonMachineCond jsonMachineStepBody) jsonMachineTail
  let R3 : Stmt := .seq a4 R4
  let R2 : Stmt := .seq a3 R3
  let R1 : Stmt := .seq a2 R2
  have h1 : Step ⟨env0, m, jsonMachineBody, .stop⟩ (.step ⟨env0, m, a1, .seq R1 .stop⟩) :=
    Step.seq
  have h2 : Step ⟨env0, m, a1, .seq R1 .stop⟩ (.step ⟨env1, m, R1, .stop⟩) :=
    Step.assignLocal (by simp [evalExpr]) (Resume_finish env1 m (.seq R1 .stop))
  have h3 : Step ⟨env1, m, R1, .stop⟩ (.step ⟨env1, m, a2, .seq R2 .stop⟩) := by
    dsimp only [R1]
    exact Step.seq
  have h4 : Step ⟨env1, m, a2, .seq R2 .stop⟩ (.step ⟨env2, m, R2, .stop⟩) :=
    Step.assignLocal (by simp [evalExpr]) (Resume_finish env2 m (.seq R2 .stop))
  have h5 : Step ⟨env2, m, R2, .stop⟩ (.step ⟨env2, m, a3, .seq R3 .stop⟩) := by
    dsimp only [R2]
    exact Step.seq
  have h6 : Step ⟨env2, m, a3, .seq R3 .stop⟩ (.step ⟨env3, m, R3, .stop⟩) :=
    Step.assignLocal (by simp [evalExpr]) (Resume_finish env3 m (.seq R3 .stop))
  have h7 : Step ⟨env3, m, R3, .stop⟩ (.step ⟨env3, m, a4, .seq R4 .stop⟩) := by
    dsimp only [R3]
    exact Step.seq
  have h8 : Step ⟨env3, m, a4, .seq R4 .stop⟩ (.step ⟨env4, m, R4, .stop⟩) :=
    Step.assignLocal (by simp [evalExpr]) (Resume_finish env4 m (.seq R4 .stop))
  have h9 : Step ⟨env4, m, R4, .stop⟩
      (.step ⟨env4, m, .while jsonMachineCond jsonMachineStepBody, jsonMachineLoopK⟩) := by
    dsimp only [R4, jsonMachineLoopK]
    exact Step.seq
  have hfin : env4 = jsonMachineSetupEnv tb to' count := rfl
  rw [← hfin]
  exact Steps.step h1 (Steps.step h2 (Steps.step h3 (Steps.step h4 (Steps.step h5
    (Steps.step h6 (Steps.step h7 (Steps.step h8 (Steps.step h9 (Steps.refl _)))))))))

/-- One loop pass: the extern, the refusal test, the dispatch and the advance,
with the invariant restored at the next loop head or the exit reached. -/
theorem jsonMachine_pass (tb : Block) (to' : Offset) (toks : List Json.Token) (m₀ : Mem)
    (hrec : tapeRecords m₀ tb (to' + 16) toks) (hc2 : toks.length + 2 < 2 ^ 64) :
    ∀ (env : Env) (m : Mem), jsonMachineInv tb to' toks m₀ env m →
    evalCond env m jsonMachineCond = .ok true →
    (∃ env' m',
        jsonMachineInv tb to' toks m₀ env' m' ∧
        evalCond env' m' jsonMachineCond = .ok true ∧
        jsonMachineVariant env' m' < jsonMachineVariant env m ∧
        Steps ⟨env, m, jsonMachineStepBody,
            .loop jsonMachineCond jsonMachineStepBody jsonMachineLoopK⟩
          ⟨env', m', jsonMachineStepBody,
            .loop jsonMachineCond jsonMachineStepBody jsonMachineLoopK⟩)
    ∨ (∃ o,
        jsonMachineOutcomePost tb to' toks m₀ o ∧
        HaltsTo ⟨env, m, jsonMachineStepBody,
            .loop jsonMachineCond jsonMachineStepBody jsonMachineLoopK⟩ o) := by
  intro env m hI hcond
  obtain ⟨hm, htape, hcount, k, s, tl, hk, hstk, hsp, hklen, hsplen, hsplen9, hdrive⟩ := hI
  have hrec₀ : tapeRecords m₀ tb (to' + 16) toks := hrec
  rw [← hm] at hrec
  have hk64 : k < 2 ^ 64 := by omega
  have hlen64 : toks.length < 2 ^ 64 := by omega
  have hcondE := jsonMachineAux_cond_eval env m hk hcount hk64 hlen64
  rw [hcondE] at hcond
  have hklt : k < toks.length := of_decide_eq_true (Except.ok.inj hcond)
  obtain ⟨tk, hget⟩ : ∃ tk : Json.Token, toks.get? k = some tk := by
    refine ⟨toks[k]'hklt, ?_⟩
    simpa [List.get?] using
      (List.getElem?_eq_some_getElem_iff (xs := toks) (i := k) hklt).mpr trivial
  have hk2 : k + 2 < 2 ^ 64 := by omega
  have hsplen' : tl.length + 1 ≤ k + 1 := hsplen
  have hlen9 : tl.length + 1 ≤ 9 := hsplen9
  let envW : Env := env.update "w" (.int (grammarStepWord (stateCode s) (kindTag tk.kind)))
  let LP : Cont := .loop jsonMachineCond jsonMachineStepBody jsonMachineLoopK
  have hstepExtern : Step
      ⟨env, m, jsonMachineActionStmt, .seq jsonMachineRestStmt LP⟩
      (.step ⟨envW, m, jsonMachineRestStmt, LP⟩) :=
    jsonMachineAux_extern_step env m tb to' toks k s tl tk jsonMachineRestStmt LP
      htape hk hstk hrec hget hk2 hlen9
  have hprefix : Steps ⟨env, m, jsonMachineStepBody, LP⟩
      ⟨envW, m, jsonMachineRefuseStmt,
        .seq (.seq jsonMachineDispatchStmt (.seq jsonMachineAdvanceStmt .skip)) LP⟩ := by
    refine Steps.step Step.seq (Steps.step hstepExtern (Steps.step Step.seq (Steps.refl _)))
  cases hstag : stepTag (stateCode s) (kindTag tk.kind) with
  | none =>
      have hw0 : grammarStepWord (stateCode s) (kindTag tk.kind) = 0 := by
        simp [grammarStepWord, hstag]
      have hstepN : stepState s tk.kind = none := by
        have hmap : (stepState s tk.kind).map packTriple = none := by
          rw [← stepTag_stateCode s tk.kind]
          exact hstag
        cases hst : stepState s tk.kind with
        | none => rfl
        | some act => rw [hst] at hmap; simp at hmap
      have henvW : envW "w" = some (.int (0 : Int)) := by
        dsimp only [envW]
        rw [Env.update_self, hw0]
      have hcondRefT : evalCond envW m
          (.cmp .eq (.var "w" .u64) (.const (.int 0) .u64)) = .ok true := by
        have h := jsonMachineAux_refuse_eval envW m henvW
        simpa using h
      have hdriveStep : drive 9 (s :: tl) [tk.kind] = none :=
        jsonMachineAux_drive_none s tl tk.kind hstepN
      have hdriveK1 : drive 9 [.docValue] (tapeKinds (toks.take (k + 1))) = none := by
        rw [tapeKinds_take_succ hget, drive_append, hdrive]
        simp only [Option.bind_some]
        exact hdriveStep
      have hnoneAll : drive 9 [.docValue] (tapeKinds toks) = none :=
        drive_none_of_take_none (k := k + 1) (n := toks.length) (cap := 9)
          (by omega) rfl hdriveK1
      refine Or.inr ⟨.ret (.int 1) m, ⟨.int 1, m, rfl, ?_⟩, ?_⟩
      · refine ⟨tb, to', toks.length, toks, rfl, rfl, hrec₀, hm, ?_⟩
        have hstepStk : stepStk 9 (s :: tl) tk.kind = none := by
          simp [stepStk, hstepN]
        have hcons := consume_eq_take_of_fail 9 [.docValue] toks k (s :: tl) tk
          hget hdrive hstepStk
        have hms : machineStatus toks = .invalid := by
          rw [machineStatus_eq_of_consume toks k (s :: tl) hcons]
          unfold machineStatusStep
          rw [if_neg (by omega), hget]
          simp [stepStkInf, hstepN]
        rw [hms]
        rfl
      · exact Steps.sound hprefix
          (HaltsTo.step (Step.iteTrue hcondRefT)
            (HaltsTo.ret (Step.retSomeResume (by simp [evalExpr])
              (ResumeRet_finishRet envW m _ (.int 1)))))
  | some p =>
      obtain ⟨a, n, c⟩ := p
      have hwval : grammarStepWord (stateCode s) (kindTag tk.kind) = packTrans a n c := by
        simp [grammarStepWord, hstag]
      have hmap : (stepState s tk.kind).map packTriple = some (a, n, c) := by
        rw [← stepTag_stateCode s tk.kind]
        exact hstag
      have henvW : envW "w" = some (.int ((packTrans a n c : Nat) : Int)) := by
        dsimp only [envW]
        rw [Env.update_self, hwval]
      have ha3 : a = 1 ∨ a = 2 ∨ a = 3 := by
        rcases jsonMachineAux_action_of_map s tk.kind a n c hmap with h | h | h
        · exact Or.inl h.1
        · exact Or.inr (Or.inl h.1)
        · exact Or.inr (Or.inr h.1)
      have hwne : packTrans a n c ≠ 0 := by
        rcases ha3 with rfl | rfl | rfl <;> (unfold packTrans; omega)
      have hcondRefF : evalCond envW m
          (.cmp .eq (.var "w" .u64) (.const (.int 0) .u64)) = .ok false := by
        have h := jsonMachineAux_refuse_eval envW m henvW
        rw [h]
        have hdec : decide (packTrans a n c = 0) = false := by
          rw [decide_eq_false_iff_not]
          exact hwne
        rw [hdec]
      have htoDispatch : Steps ⟨envW, m, jsonMachineRefuseStmt,
            .seq (.seq jsonMachineDispatchStmt (.seq jsonMachineAdvanceStmt .skip)) LP⟩
          ⟨envW, m, jsonMachineDispatchStmt,
            .seq (.seq jsonMachineAdvanceStmt .skip) LP⟩ := by
        refine Steps.step (Step.iteFalse hcondRefF)
          (Steps.step (Step.skip (Resume_finish envW m _))
            (Steps.step Step.seq (Steps.refl _)))
      have hprefix' : Steps ⟨env, m, jsonMachineStepBody, LP⟩
          ⟨envW, m, jsonMachineDispatchStmt,
            .seq (.seq jsonMachineAdvanceStmt .skip) LP⟩ :=
        Steps_trans hprefix htoDispatch
      rcases jsonMachineAux_action_of_map s tk.kind a n c hmap with
        ⟨rfl, t, hstep, hn, hc0⟩ | ⟨rfl, t, ch, hstep, hn, hch⟩ | ⟨rfl, hstep, hn0, hc0⟩
      · -- replace
        subst hc0
        have hnlt : n < 16 := by rw [← hn]; exact stateCode_lt t
        have hw64 : packTrans 1 n 0 < 2 ^ 64 := by unfold packTrans; omega
        have hcond1T : evalCond envW m
            (.cmp .eq (.arith .mod (.var "w" .u64) (.const (.int 4) .u64) .u64)
              (.const (.int 1) .u64)) = .ok true := by
          have h := jsonMachineAux_eval_mod4 envW m henvW hw64
          rw [h]
          have hdec : decide (packTrans 1 n 0 % 4 = 1) = true := by
            rw [jsonMachineAux_packTrans_mod4, Nat.mod_eq_of_lt (by decide : 1 < 4)]
            rfl
          rw [hdec]
        have hEvalR : evalExpr envW m
            (.arith .add
              (.arith .sub (.var "stk" .u64)
                (.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64) .u64)
              (.arith .mod
                (.arith .div (.var "w" .u64) (.const (.int 4) .u64) .u64)
                (.const (.int 16) .u64) .u64) .u64)
            = .ok (.int ((jsonMachineAux_encStack (t :: tl) : Nat) : Int)) :=
          jsonMachineAux_eval_replace envW m s t tl hstk henvW (by decide) hnlt hn hlen9 hw64
        let envR : Env := envW.update "stk"
          (.int ((jsonMachineAux_encStack (t :: tl) : Nat) : Int))
        let envK : Env := envR.update "k" (.int (((k + 1) : Nat) : Int))
        have hkR : envR "k" = some (.int (k : Int)) := by
          dsimp only [envR]
          rw [Env.update_other (by decide)]
          exact hk
        have hAdv : evalExpr envR m
            (.arith .add (.var "k" .u64) (.const (.int 1) .u64) .u64)
            = .ok (.int (((k + 1) : Nat) : Int)) :=
          jsonMachineAux_eval_advance envR m k hkR (by omega)
        have hbody : Steps ⟨envW, m, jsonMachineDispatchStmt,
              .seq (.seq jsonMachineAdvanceStmt .skip) LP⟩
            ⟨envK, m, .skip, LP⟩ := by
          refine Steps.step (Step.iteTrue hcond1T)
            (Steps.step (Step.assignLocal hEvalR (Resume_finish envR m _))
              (Steps.step Step.seq
                (Steps.step (Step.assignLocal hAdv (Resume_finish envK m _)) (Steps.refl _))))
        have hstepsBody : Steps ⟨env, m, jsonMachineStepBody, LP⟩ ⟨envK, m, .skip, LP⟩ :=
          Steps_trans hprefix' hbody
        have htapeK : envK "tape" = some (.ptr tb to') := by
          dsimp only [envK, envR, envW]
          simp [Env.update, htape]
        have hcountK : envK "count" = some (.int (toks.length : Int)) := by
          dsimp only [envK, envR, envW]
          simp [Env.update, hcount]
        have hkK : envK "k" = some (.int ((k + 1 : Nat) : Int)) := by
          dsimp only [envK]
          simp [Env.update]
        have hstkK : envK "stk" = some
            (.int ((jsonMachineAux_encStack (t :: tl) : Nat) : Int)) := by
          dsimp only [envK, envR]
          simp [Env.update]
        have hspK : envK "sp" = some (.int (((t :: tl).length : Nat) : Int)) := by
          dsimp only [envK, envR, envW]
          simp [Env.update, hsp]
        have hdriveK : drive 9 [.docValue] (tapeKinds (toks.take (k + 1))) = some (t :: tl) := by
          rw [tapeKinds_take_succ hget, drive_append, hdrive]
          simp only [Option.bind_some]
          exact jsonMachineAux_drive_replace s tl tk.kind hstep
        have hinvK : jsonMachineInv tb to' toks m₀ envK m := by
          refine ⟨hm, htapeK, hcountK, k + 1, t, tl, hkK, hstkK, hspK, by omega, ?_, (by simpa using hsplen9), hdriveK⟩
          have hh : tl.length + 1 ≤ k + 1 + 1 := by omega
          exact hh
        have hcondNext := jsonMachineAux_cond_eval envK m hkK hcountK (by omega) hlen64
        by_cases hlt : k + 1 < toks.length
        · have hcondT : evalCond envK m jsonMachineCond = .ok true := by
            rw [hcondNext, decide_eq_true hlt]
          refine Or.inl ⟨envK, m, hinvK, hcondT, ?_, ?_⟩
          · rw [jsonMachineVariant_eq envK m hkK hcountK, jsonMachineVariant_eq env m hk hcount]
            omega
          · exact Steps_trans hstepsBody
              (Steps.step (Step.skip (Resume.loopTrue hcondT)) (Steps.refl _))
        · have hcondF : evalCond envK m jsonMachineCond = .ok false := by
            rw [hcondNext]
            have hdec : decide (k + 1 < toks.length) = false := by
              rw [decide_eq_false_iff_not]
              exact hlt
            rw [hdec]
          obtain ⟨o, hpost, hhalt⟩ :=
            jsonMachine_exitTail tb to' toks m₀ hrec₀ hc2 envK m hinvK hcondF
          exact Or.inr ⟨o, hpost, Steps.sound hstepsBody
            (HaltsTo.step (Step.skip (Resume.loopFalse hcondF
              (Resume_finish envK m jsonMachineLoopK))) hhalt)⟩
      · -- push
        have hnlt : n < 16 := by rw [← hn]; exact stateCode_lt t
        have hclt : c < 16 := by rw [← hch]; exact stateCode_lt ch
        have hw64 : packTrans 2 n c < 2 ^ 64 := by unfold packTrans; omega
        have hmod4 : packTrans 2 n c % 4 = 2 := by
          rw [jsonMachineAux_packTrans_mod4, Nat.mod_eq_of_lt (by decide : 2 < 4)]
        have hcond1F : evalCond envW m
            (.cmp .eq (.arith .mod (.var "w" .u64) (.const (.int 4) .u64) .u64)
              (.const (.int 1) .u64)) = .ok false := by
          have h := jsonMachineAux_eval_mod4 envW m henvW hw64
          rw [h, hmod4] <;> rfl
        have hcond2T : evalCond envW m
            (.cmp .eq (.arith .mod (.var "w" .u64) (.const (.int 4) .u64) .u64)
              (.const (.int 2) .u64)) = .ok true := by
          have h : evalCond envW m
              (.cmp .eq (.arith .mod (.var "w" .u64) (.const (.int 4) .u64) .u64)
                (.const (.int 2) .u64)) = .ok (decide (packTrans 2 n c % 4 = 2)) := by
            simpa using jsonMachineAux_eval_eq envW m _ (packTrans 2 n c % 4) 2
              (eval_u64_mod4 envW m (.var "w" .u64) (packTrans 2 n c)
                (by simp [evalExpr, henvW]) hw64) (by omega) (by decide)
          rw [h, hmod4] <;> rfl
        have hspW : envW "sp" = some (.int (((s :: tl).length : Nat) : Int)) := by
          dsimp only [envW]
          rw [Env.update_other (by decide)]
          exact hsp
        by_cases hspLt : (s :: tl).length < 9
        ·
          have hcondSpT : evalCond envW m
              (.cmp .lt (.var "sp" .u64) (.const (.int 9) .u64)) = .ok true := by
            have h : evalCond envW m
                (.cmp .lt (.var "sp" .u64) (.const (.int 9) .u64)) =
                .ok (decide ((s :: tl).length < 9)) := by
              simpa using evalCond_lt_const envW m "sp" ((s :: tl).length) 9 hspW
                (by omega) (by decide)
            rw [h]
            have hdec : decide ((s :: tl).length < 9) = true := by
              rw [decide_eq_true_eq]
              omega
            rw [hdec]
          have hsplen8 : tl.length + 1 ≤ 8 := by
            simp only [List.length_cons] at hspLt
            omega
          have hEvalStk : evalExpr envW m
              (.arith .add
                (.arith .mul
                  (.arith .add
                    (.arith .sub (.var "stk" .u64)
                      (.arith .mod (.var "stk" .u64) (.const (.int 16) .u64) .u64) .u64)
                    (.arith .mod
                      (.arith .div (.var "w" .u64) (.const (.int 4) .u64) .u64)
                      (.const (.int 16) .u64) .u64) .u64)
                  (.const (.int 16) .u64) .u64)
                (.arith .mod
                  (.arith .div (.var "w" .u64) (.const (.int 64) .u64) .u64)
                  (.const (.int 16) .u64) .u64) .u64)
              = .ok (.int ((jsonMachineAux_encStack (ch :: t :: tl) : Nat) : Int)) :=
            jsonMachineAux_eval_pushStk envW m s t ch tl hstk henvW hnlt hclt hn hch
              hsplen8 hw64
          let envR : Env := envW.update "stk"
            (.int ((jsonMachineAux_encStack (ch :: t :: tl) : Nat) : Int))
          let envR2 : Env := envR.update "sp" (.int (((ch :: t :: tl).length : Nat) : Int))
          let envK : Env := envR2.update "k" (.int (((k + 1) : Nat) : Int))
          have hspR : envR "sp" = some (.int (((s :: tl).length : Nat) : Int)) := by
            dsimp only [envR]
            rw [Env.update_other (by decide)]
            exact hspW
          have hEvalSp : evalExpr envR m
              (.arith .add (.var "sp" .u64) (.const (.int 1) .u64) .u64)
              = .ok (.int (((ch :: t :: tl).length : Nat) : Int)) :=
            jsonMachineAux_eval_pushSp envR m s t ch tl hspR hsplen8
          have hkR2 : envR2 "k" = some (.int (k : Int)) := by
            dsimp only [envR2, envR, envW]
            simp [Env.update, hk]
          have hAdv : evalExpr envR2 m
              (.arith .add (.var "k" .u64) (.const (.int 1) .u64) .u64)
              = .ok (.int (((k + 1) : Nat) : Int)) :=
            jsonMachineAux_eval_advance envR2 m k hkR2 (by omega)
          have hbody : Steps ⟨envW, m, jsonMachineDispatchStmt,
                .seq (.seq jsonMachineAdvanceStmt .skip) LP⟩
              ⟨envK, m, .skip, LP⟩ := by
            refine Steps.step (Step.iteFalse hcond1F)
              (Steps.step (Step.iteTrue hcond2T)
                (Steps.step (Step.iteTrue hcondSpT)
                  (Steps.step Step.seq
                    (Steps.step (Step.assignLocal hEvalStk (Resume_finish envR m _))
                      (Steps.step (Step.assignLocal hEvalSp (Resume_finish envR2 m _))
                        (Steps.step Step.seq
                          (Steps.step (Step.assignLocal hAdv (Resume_finish envK m _))
                            (Steps.refl _))))))))
          have hstepsBody : Steps ⟨env, m, jsonMachineStepBody, LP⟩ ⟨envK, m, .skip, LP⟩ :=
            Steps_trans hprefix' hbody
          have htapeK : envK "tape" = some (.ptr tb to') := by
            dsimp only [envK, envR2, envR, envW]
            simp [Env.update, htape]
          have hcountK : envK "count" = some (.int (toks.length : Int)) := by
            dsimp only [envK, envR2, envR, envW]
            simp [Env.update, hcount]
          have hkK : envK "k" = some (.int ((k + 1 : Nat) : Int)) := by
            dsimp only [envK]
            simp [Env.update]
          have hstkK : envK "stk" = some
              (.int ((jsonMachineAux_encStack (ch :: t :: tl) : Nat) : Int)) := by
            dsimp only [envK, envR2, envR]
            simp [Env.update]
          have hspK : envK "sp" = some (.int (((ch :: t :: tl).length : Nat) : Int)) := by
            dsimp only [envK, envR2, envR]
            simp [Env.update]
          have hdriveK : drive 9 [.docValue] (tapeKinds (toks.take (k + 1)))
              = some (ch :: t :: tl) := by
            rw [tapeKinds_take_succ hget, drive_append, hdrive]
            simp only [Option.bind_some]
            exact jsonMachineAux_drive_push s tl tk.kind hstep (by omega)
          have hinvK : jsonMachineInv tb to' toks m₀ envK m := by
            refine ⟨hm, htapeK, hcountK, k + 1, ch, t :: tl, hkK, hstkK, hspK, by omega, ?_, ?_, hdriveK⟩
            · have hh : (ch :: t :: tl).length ≤ k + 1 + 1 := by
                simp only [List.length_cons]
                omega
              exact hh
            · have hh : (ch :: t :: tl).length ≤ 9 := by
                simp only [List.length_cons]
                omega
              exact hh
          have hcondNext := jsonMachineAux_cond_eval envK m hkK hcountK (by omega) hlen64
          by_cases hlt : k + 1 < toks.length
          · have hcondT : evalCond envK m jsonMachineCond = .ok true := by
              rw [hcondNext, decide_eq_true hlt]
            refine Or.inl ⟨envK, m, hinvK, hcondT, ?_, ?_⟩
            · rw [jsonMachineVariant_eq envK m hkK hcountK, jsonMachineVariant_eq env m hk hcount]
              omega
            · exact Steps_trans hstepsBody
                (Steps.step (Step.skip (Resume.loopTrue hcondT)) (Steps.refl _))
          · have hcondF : evalCond envK m jsonMachineCond = .ok false := by
              rw [hcondNext]
              have hdec : decide (k + 1 < toks.length) = false := by
                rw [decide_eq_false_iff_not]
                exact hlt
              rw [hdec]
            obtain ⟨o, hpost, hhalt⟩ :=
              jsonMachine_exitTail tb to' toks m₀ hrec₀ hc2 envK m hinvK hcondF
            exact Or.inr ⟨o, hpost, Steps.sound hstepsBody
              (HaltsTo.step (Step.skip (Resume.loopFalse hcondF
                (Resume_finish envK m jsonMachineLoopK))) hhalt)⟩
        · -- the push is refused: the machine returns 3
          have hge : 9 ≤ tl.length + 1 := by
            simpa using (show 9 ≤ (s :: tl).length from by omega)
          have hnoneFull : stepStk 9 (s :: tl) tk.kind = none := by
            simp only [stepStk, hstep, Option.bind_some, applyAction]
            rw [if_neg (by omega)]
          have hinfSome : (stepStkInf (s :: tl) tk.kind).isSome := by
            simp only [stepStkInf, hstep, Option.bind_some, applyActionInf]
            rfl
          have hms : machineStatus toks = .depthExceeded :=
            machineStatus_depthExceeded_of_witness hklt hget hdrive hnoneFull hinfSome
          have hcondSpF : evalCond envW m
              (.cmp .lt (.var "sp" .u64) (.const (.int 9) .u64)) = .ok false := by
            have h : evalCond envW m
                (.cmp .lt (.var "sp" .u64) (.const (.int 9) .u64)) =
                .ok (decide ((s :: tl).length < 9)) := by
              simpa using evalCond_lt_const envW m "sp" ((s :: tl).length) 9 hspW
                (by omega) (by decide)
            rw [h]
            rw [decide_eq_false_iff_not.mpr hspLt]
          have hstepD : Steps ⟨envW, m, jsonMachineDispatchStmt,
                .seq (.seq jsonMachineAdvanceStmt .skip) LP⟩
              ⟨envW, m, .ret (some (.const (.int 3) .u64)),
                .seq (.seq jsonMachineAdvanceStmt .skip) LP⟩ := by
            refine Steps.step (Step.iteFalse hcond1F)
              (Steps.step (Step.iteTrue hcond2T)
                (Steps.step (Step.iteFalse hcondSpF) (Steps.refl _)))
          have hhalt : HaltsTo ⟨envW, m, .ret (some (.const (.int 3) .u64)),
                .seq (.seq jsonMachineAdvanceStmt .skip) LP⟩ (.ret (.int 3) m) := by
            exact HaltsTo.ret (Step.retSomeResume (v := .int 3) (by simp [evalExpr])
              (ResumeRet.seq (ResumeRet.loop (ResumeRet.seq
                (ResumeRet.stop envW m (.int 3))))))
          refine Or.inr ⟨.ret (.int 3) m, ⟨.int 3, m, rfl, ?_⟩,
            Steps.sound (Steps_trans hprefix' hstepD) hhalt⟩
          refine ⟨tb, to', toks.length, toks, rfl, rfl, hrec₀, hm, ?_⟩
          rw [hms]
          simp [Json.Abi.statusCode]
      · -- pop
        subst hn0
        subst hc0
        have hsaf : SafeStk (s :: tl) := SafeStk_drive hdrive
        cases tl with
        | nil => exact absurd hstep (SafeStk_singleton_no_pop hsaf)
        | cons t' tl' =>
          have hmod4 : packTrans 3 0 0 % 4 = 3 := by
            rw [jsonMachineAux_packTrans_mod4, Nat.mod_eq_of_lt (by decide : 3 < 4)]
          have hw64 : packTrans 3 0 0 < 2 ^ 64 := by unfold packTrans; omega
          have hcond1F : evalCond envW m
              (.cmp .eq (.arith .mod (.var "w" .u64) (.const (.int 4) .u64) .u64)
                (.const (.int 1) .u64)) = .ok false := by
            have h := jsonMachineAux_eval_mod4 envW m henvW hw64
            rw [h, hmod4] <;> rfl
          have hcond2F : evalCond envW m
              (.cmp .eq (.arith .mod (.var "w" .u64) (.const (.int 4) .u64) .u64)
                (.const (.int 2) .u64)) = .ok false := by
            have h : evalCond envW m
                (.cmp .eq (.arith .mod (.var "w" .u64) (.const (.int 4) .u64) .u64)
                  (.const (.int 2) .u64)) = .ok (decide (packTrans 3 0 0 % 4 = 2)) := by
              simpa using jsonMachineAux_eval_eq envW m _ (packTrans 3 0 0 % 4) 2
                (eval_u64_mod4 envW m (.var "w" .u64) (packTrans 3 0 0)
                  (by simp [evalExpr, henvW]) hw64) (by omega) (by decide)
            rw [h, hmod4] <;> rfl
          have hEvalStk : evalExpr envW m
              (.arith .div (.var "stk" .u64) (.const (.int 16) .u64) .u64)
              = .ok (.int ((jsonMachineAux_encStack (t' :: tl') : Nat) : Int)) :=
            jsonMachineAux_eval_popStk envW m s (t' :: tl') hstk hlen9
          let envR : Env := envW.update "stk"
            (.int ((jsonMachineAux_encStack (t' :: tl') : Nat) : Int))
          let envR2 : Env := envR.update "sp" (.int (((t' :: tl').length : Nat) : Int))
          let envK : Env := envR2.update "k" (.int (((k + 1) : Nat) : Int))
          have hspW : envW "sp" = some (.int (((s :: t' :: tl').length : Nat) : Int)) := by
            dsimp only [envW]
            rw [Env.update_other (by decide)]
            exact hsp
          have hspR : envR "sp" = some (.int (((s :: t' :: tl').length : Nat) : Int)) := by
            dsimp only [envR]
            rw [Env.update_other (by decide)]
            exact hspW
          have hspR64 : (t' :: tl').length + 1 < 2 ^ 64 := by omega
          have hEvalSp : evalExpr envR m
              (.arith .sub (.var "sp" .u64) (.const (.int 1) .u64) .u64)
              = .ok (.int (((t' :: tl').length : Nat) : Int)) :=
            jsonMachineAux_eval_popSp envR m s (t' :: tl') hspR hspR64
          have hkR2 : envR2 "k" = some (.int (k : Int)) := by
            dsimp only [envR2, envR, envW]
            simp [Env.update, hk]
          have hAdv : evalExpr envR2 m
              (.arith .add (.var "k" .u64) (.const (.int 1) .u64) .u64)
              = .ok (.int (((k + 1) : Nat) : Int)) :=
            jsonMachineAux_eval_advance envR2 m k hkR2 (by omega)
          have hbody : Steps ⟨envW, m, jsonMachineDispatchStmt,
                .seq (.seq jsonMachineAdvanceStmt .skip) LP⟩
              ⟨envK, m, .skip, LP⟩ := by
            refine Steps.step (Step.iteFalse hcond1F)
              (Steps.step (Step.iteFalse hcond2F)
                (Steps.step Step.seq
                  (Steps.step (Step.assignLocal hEvalStk (Resume_finish envR m _))
                    (Steps.step (Step.assignLocal hEvalSp (Resume_finish envR2 m _))
                      (Steps.step Step.seq
                        (Steps.step (Step.assignLocal hAdv (Resume_finish envK m _))
                          (Steps.refl _)))))))
          have hstepsBody : Steps ⟨env, m, jsonMachineStepBody, LP⟩ ⟨envK, m, .skip, LP⟩ :=
            Steps_trans hprefix' hbody
          have htapeK : envK "tape" = some (.ptr tb to') := by
            dsimp only [envK, envR2, envR, envW]
            simp [Env.update, htape]
          have hcountK : envK "count" = some (.int (toks.length : Int)) := by
            dsimp only [envK, envR2, envR, envW]
            simp [Env.update, hcount]
          have hkK : envK "k" = some (.int ((k + 1 : Nat) : Int)) := by
            dsimp only [envK]
            simp [Env.update]
          have hstkK : envK "stk" = some
              (.int ((jsonMachineAux_encStack (t' :: tl') : Nat) : Int)) := by
            dsimp only [envK, envR2, envR]
            simp [Env.update]
          have hspK : envK "sp" = some (.int (((t' :: tl').length : Nat) : Int)) := by
            dsimp only [envK, envR2, envR]
            simp [Env.update]
          have hdriveK : drive 9 [.docValue] (tapeKinds (toks.take (k + 1)))
              = some (t' :: tl') := by
            rw [tapeKinds_take_succ hget, drive_append, hdrive]
            simp only [Option.bind_some]
            exact jsonMachineAux_drive_pop s (t' :: tl') tk.kind hstep
          have hinvK : jsonMachineInv tb to' toks m₀ envK m := by
            refine ⟨hm, htapeK, hcountK, k + 1, t', tl', hkK, hstkK, hspK, by omega, ?_, (by omega), hdriveK⟩
            have hsplen'' : tl'.length + 2 ≤ k + 1 := hsplen
            have hh : tl'.length + 1 ≤ k + 1 + 1 := by omega
            exact hh
          have hcondNext := jsonMachineAux_cond_eval envK m hkK hcountK (by omega) hlen64
          by_cases hlt : k + 1 < toks.length
          · have hcondT : evalCond envK m jsonMachineCond = .ok true := by
              rw [hcondNext, decide_eq_true hlt]
            refine Or.inl ⟨envK, m, hinvK, hcondT, ?_, ?_⟩
            · rw [jsonMachineVariant_eq envK m hkK hcountK, jsonMachineVariant_eq env m hk hcount]
              omega
            · exact Steps_trans hstepsBody
                (Steps.step (Step.skip (Resume.loopTrue hcondT)) (Steps.refl _))
          · have hcondF : evalCond envK m jsonMachineCond = .ok false := by
              rw [hcondNext]
              have hdec : decide (k + 1 < toks.length) = false := by
                rw [decide_eq_false_iff_not]
                exact hlt
              rw [hdec]
            obtain ⟨o, hpost, hhalt⟩ :=
              jsonMachine_exitTail tb to' toks m₀ hrec₀ hc2 envK m hinvK hcondF
            exact Or.inr ⟨o, hpost, Steps.sound hstepsBody
              (HaltsTo.step (Step.skip (Resume.loopFalse hcondF
                (Resume_finish envK m jsonMachineLoopK))) hhalt)⟩

/-- The loop's total correctness from any invariant state. -/
theorem jsonMachine_loop (tb : Block) (to' : Offset) (toks : List Json.Token) (m₀ : Mem)
    (hrec : tapeRecords m₀ tb (to' + 16) toks) (hc2 : toks.length + 2 < 2 ^ 64) :
    ∀ (env : Env) (m : Mem), jsonMachineInv tb to' toks m₀ env m →
      ∃ o, jsonMachineOutcomePost tb to' toks m₀ o ∧
        HaltsTo ⟨env, m, .while jsonMachineCond jsonMachineStepBody, jsonMachineLoopK⟩ o := by
  intro env m hI
  exact while_rule (c := jsonMachineCond) (body := jsonMachineStepBody) (k := jsonMachineLoopK)
    (jsonMachineInv tb to' toks m₀) (jsonMachineVariant)
    (jsonMachineOutcomePost tb to' toks m₀)
    hI (jsonMachine_pass tb to' toks m₀ hrec hc2)
    (jsonMachine_hexit tb to' toks m₀ hrec hc2) (jsonMachine_hfault tb to' toks m₀)

/-- Every admitted `json_machine` call terminates, does not fault and returns
`0` exactly on the reference's acceptance. -/
theorem jsonMachine_totalCorrect :
    SatisfiesTotal jsonMachineFunc jsonMachineContract := by
  intro args m hpre
  obtain ⟨tb, to', count, toks, hargs, hlen, hc, hal, hrec⟩ := hpre
  subst hargs
  subst hlen
  have hsetup : Steps (initState jsonMachineFunc [.ptr tb to', .int (toks.length : Int)] m)
      ⟨jsonMachineSetupEnv tb to' toks.length, m,
        .while jsonMachineCond jsonMachineStepBody, jsonMachineLoopK⟩ := by
    show Steps ⟨bindArgs jsonMachineFunc.params [.ptr tb to', .int (toks.length : Int)], m,
        jsonMachineFunc.body, .stop⟩
      ⟨jsonMachineSetupEnv tb to' toks.length, m,
        .while jsonMachineCond jsonMachineStepBody, jsonMachineLoopK⟩
    rw [jsonMachineBody_eq]
    exact jsonMachine_setup tb to' toks.length m
  obtain ⟨o, ⟨v, m', ho, hpost⟩, hhalt⟩ :=
    jsonMachine_loop tb to' toks m hrec hc (jsonMachineSetupEnv tb to' toks.length) m
      (jsonMachine_inv_init tb to' toks m)
  refine ⟨v, m', ?_, hpost⟩
  rw [← ho]
  exact Steps.sound hsetup hhalt

/-! ## Non-vacuity witnesses -/

/-- The witness tape block: 24 zeroed, writable bytes. -/
def jsonMachineAux_witnessBlk : Alloc where
  size := 24
  data := fun _ => .byte 0
  writable := fun _ => true

/-- The witness heap: block 1 is the 24-byte tape, nothing else is live. -/
def jsonMachineAux_witnessBase : Mem where
  blocks := fun b => if b = 1 then some jsonMachineAux_witnessBlk else none
  next := 2

/-- The tape holding one `null` record word at byte 16. -/
def jsonMachineAux_witnessNull : Mem :=
  storedU64 jsonMachineAux_witnessBase jsonMachineAux_witnessBlk 1 16
    (encodeRecord .null 0 4 : Int)

/-- The tape holding one `closeBracket` record word at byte 16. -/
def jsonMachineAux_witnessClose : Mem :=
  storedU64 jsonMachineAux_witnessBase jsonMachineAux_witnessBlk 1 16
    (encodeRecord .closeBracket 0 1 : Int)

theorem jsonMachineAux_witnessNull_records :
    tapeRecords jsonMachineAux_witnessNull 1 16 [⟨.null, 0, 4⟩] := by
  intro k tk hget
  have hk : k = 0 := by
    cases k with
    | zero => rfl
    | succ j => simp [List.get?] at hget
  subst hk
  have htk : tk = ⟨.null, 0, 4⟩ := by simpa [List.get?] using hget.symm
  subst htk
  rw [show 16 + 8 * 0 = 16 from rfl]
  exact storedU64_load (m := jsonMachineAux_witnessBase) (blk := jsonMachineAux_witnessBlk)
    (b := 1) (o := 16) (w := (encodeRecord .null 0 4 : Int)) rfl (by decide) (by decide)
    (by decide) (by decide)

theorem jsonMachineAux_witnessClose_records :
    tapeRecords jsonMachineAux_witnessClose 1 16 [⟨.closeBracket, 0, 1⟩] := by
  intro k tk hget
  have hk : k = 0 := by
    cases k with
    | zero => rfl
    | succ j => simp [List.get?] at hget
  subst hk
  have htk : tk = ⟨.closeBracket, 0, 1⟩ := by simpa [List.get?] using hget.symm
  subst htk
  rw [show 16 + 8 * 0 = 16 from rfl]
  exact storedU64_load (m := jsonMachineAux_witnessBase) (blk := jsonMachineAux_witnessBlk)
    (b := 1) (o := 16) (w := (encodeRecord .closeBracket 0 1 : Int)) rfl (by decide)
    (by decide) (by decide) (by decide)

example :
    jsonMachinePre [.ptr 1 0, .int 1] jsonMachineAux_witnessNull :=
  ⟨1, 0, 1, [⟨.null, 0, 4⟩], rfl, rfl, by decide, by decide,
    jsonMachineAux_witnessNull_records⟩

example :
    jsonMachinePre [.ptr 1 0, .int 1] jsonMachineAux_witnessClose :=
  ⟨1, 0, 1, [⟨.closeBracket, 0, 1⟩], rfl, rfl, by decide, by decide,
    jsonMachineAux_witnessClose_records⟩

example :
    HaltsTo (initState jsonMachineFunc [.ptr 1 0, .int 1] jsonMachineAux_witnessNull)
      (.ret (.int 0) jsonMachineAux_witnessNull) :=
  run_sound (n := 64) (by rfl)

example :
    HaltsTo (initState jsonMachineFunc [.ptr 1 0, .int 1] jsonMachineAux_witnessClose)
      (.ret (.int 1) jsonMachineAux_witnessClose) :=
  run_sound (n := 64) (by rfl)



/-- `json_machine` as a verified kernel. -/
noncomputable def jsonMachineKernel : VerifiedKernel :=
  Kernel.ofContract jsonMachineFunc jsonMachineContract jsonMachine_totalCorrect

/-- A `json_machine` kernel call is legal under the contract's precondition. -/
theorem jsonMachineKernel_pre {tb : Block} {to' : Offset} {count : Nat}
    {toks : List Json.Token} {m : Mem}
    (hlen : count = toks.length) (hc : count + 2 < 2 ^ 64) (hal : to' % 8 = 0)
    (hrec : tapeRecords m tb (to' + 16) toks) :
    jsonMachineKernel.kernel.pre [.ptr tb to', .int (count : Int)] m = true := by
  classical
  have hpre : jsonMachinePre [.ptr tb to', .int (count : Int)] m :=
    ⟨tb, to', count, toks, rfl, hlen, hc, hal, hrec⟩
  dsimp only [jsonMachineKernel, Kernel.ofContract]
  exact decide_eq_true hpre


/-! ## The full entry -/

/-- The full entry's precondition: C1's, plus every tape word below `cap`
writable and the input outside the record window `[to' + 16, to' + 8 * cap)`.
The capacity counts 64-bit tape words and must hold the two header words. -/
def jsonFullInputPre (m : Mem) (db : Block) (do' : Offset) (n : Nat) : Prop :=
  n < 2 ^ 30 ∧ m.inBounds db do' n = true ∧ wsReadable m db do' n

def jsonFullPre (args : List Val) (m : Mem) : Prop :=
  ∃ (db tb : Block) (do' to' : Offset) (n cap : Nat),
    args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
      2 ≤ cap ∧
      cap < 2 ^ 64 ∧
      jsonTapePre m tb to' cap ∧ jsonTapeRecordsPre m tb to' cap ∧
      jsonFullInputPre m db do' n ∧
      (db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16)

/-- Two observable header words: the status word at `to'` and the value at
`to' + 8`, which is the committed record count on success and zero on
refusal. -/
def tapeWords (m : Mem) (tb : Block) (to' : Offset) (sw ow : Nat) : Prop :=
  m.load .u64 tb to' = .ok (.int (sw : Int)) ∧
    m.load .u64 tb (to' + 8) = .ok (.int (ow : Int))

/-- The number of records the entry commits on success, zero on refusal. -/
def tapeCountWord (bs : Json.Bytes) (cap : Nat) : Nat :=
  if refStatus bs cap = .ok then refLexCount bs cap else 0

/-- The full entry's postcondition: the reference status, the written record
prefix, the observable status and count words, the framed region, and on `ok`
the decoded observation. -/
def jsonFullPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (db tb : Block) (do' to' : Offset) (n cap : Nat) (bs : Json.Bytes),
    args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
      bs.length = n ∧ bs.length < 2 ^ 30 ∧ (Assertion.bytes db do' bs).holds m ∧
      v = .int (Json.Abi.statusCode (refStatus bs cap) : Int) ∧
      tapeWords m' tb to'
        (Json.Abi.statusWord ⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩)
        (tapeCountWord bs cap) ∧
      tapeRecords m' tb (to' + 16) ((refLex bs).take (refLexCount bs cap)) ∧
      jsonFrame m m' tb to' (16 + 8 * refLexCount bs cap) ∧
      (refStatus bs cap = .ok →
        refLexCount bs cap = (refLex bs).length ∧
        tapeWords m' tb to' (Json.Abi.statusWord okHeader) (refLexCount bs cap) ∧
        ∃ obs, Json.Abi.decodeTape
            (Json.Abi.encodeTape okHeader (refLex bs)) = some obs ∧
          obs.status = .ok ∧ obs.tokens = refLex bs)

def jsonFullContract : Contract where
  pre := jsonFullPre
  post := jsonFullPost

/-- `uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape,
uint64_t cap)`: the lexer, the machine and the header stores. -/
noncomputable def jsonFullFunc : Func where
  name := "json_parse"
  params := jsonParseFunc.params
  ret := .u64
  body :=
    .seq (.assign (.local "r") (.const (.int 0) .u64))
      (.seq (.assign (.local "s") (.const (.int 0) .u64))
        (.seq (.extern jsonLexKernel
            [.var "data" (.ptr .u8), .var "n" .u64,
             .var "tape" (.ptr .u64), .var "cap" .u64] (some "r"))
          (.seq (.assign (.local "s") (.arith .mod (.var "r" .u64)
              (.const (.int 16) .u64) .u64))
            (.seq
              (.ite (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64))
                (.extern jsonMachineKernel
                  [.var "tape" (.ptr .u64),
                   .arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64]
                  (some "s")) .skip)
              (.seq (.assign (parserTapeIdx 0) (.var "s" .u64))
                (.seq
                  (.ite (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64))
                    (.assign (parserTapeIdx 1)
                      (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64))
                    (.assign (parserTapeIdx 1) (.const (.int 0) .u64)))
                  (.ret (some (.var "s" .u64)))))))))

/-! ## Proof helpers for the full entry

These lemmas lift the helper kernels' contracts, track the lexer's written-region
frame, and assemble the entry's step chain.
-/

def jsonFullEnv (db tb : Block) (do' to' : Offset) (n cap : Nat) (rv sv : Int) : Env :=
  ((jsonEnv db tb do' to' n cap).update "r" (.int rv)).update "s" (.int sv)

@[simp] theorem jsonFullEnv_data (db tb : Block) (do' to' : Offset) (n cap : Nat)
    (rv sv : Int) : jsonFullEnv db tb do' to' n cap rv sv "data" = some (.ptr db do') := by
  simp [jsonFullEnv, Env.update, jsonEnv, jsonParseFunc, bindArgs]

@[simp] theorem jsonFullEnv_n (db tb : Block) (do' to' : Offset) (n cap : Nat)
    (rv sv : Int) : jsonFullEnv db tb do' to' n cap rv sv "n" = some (.int (n : Int)) := by
  simp [jsonFullEnv, Env.update, jsonEnv, jsonParseFunc, bindArgs]

@[simp] theorem jsonFullEnv_tape (db tb : Block) (do' to' : Offset) (n cap : Nat)
    (rv sv : Int) : jsonFullEnv db tb do' to' n cap rv sv "tape" = some (.ptr tb to') := by
  simp [jsonFullEnv, Env.update, jsonEnv, jsonParseFunc, bindArgs]

@[simp] theorem jsonFullEnv_cap (db tb : Block) (do' to' : Offset) (n cap : Nat)
    (rv sv : Int) : jsonFullEnv db tb do' to' n cap rv sv "cap" = some (.int (cap : Int)) := by
  simp [jsonFullEnv, Env.update, jsonEnv, jsonParseFunc, bindArgs]

@[simp] theorem jsonFullEnv_r (db tb : Block) (do' to' : Offset) (n cap : Nat)
    (rv sv : Int) : jsonFullEnv db tb do' to' n cap rv sv "r" = some (.int rv) := by
  simp [jsonFullEnv, Env.update]

@[simp] theorem jsonFullEnv_s (db tb : Block) (do' to' : Offset) (n cap : Nat)
    (rv sv : Int) : jsonFullEnv db tb do' to' n cap rv sv "s" = some (.int sv) := by
  simp [jsonFullEnv, Env.update]

/-- Updating the entry's `r` word commutes past the `s` initialiser.
-/
theorem jsonFullEnv_update_r (db tb : Block) (do' to' : Offset) (n cap : Nat)
    (rv sv : Int) (rv' : Int) :
    (jsonFullEnv db tb do' to' n cap rv sv).update "r" (.int rv') =
      jsonFullEnv db tb do' to' n cap rv' sv := by
  funext x
  by_cases hx : x = "r"
  · subst hx
    simp [jsonFullEnv, Env.update]
  · simp [jsonFullEnv, Env.update, hx]

/-- Updating the entry's `s` word gives the environment with that word.
-/
theorem jsonFullEnv_update_s (db tb : Block) (do' to' : Offset) (n cap : Nat)
    (rv sv : Int) (sv' : Int) :
    (jsonFullEnv db tb do' to' n cap rv sv).update "s" (.int sv') =
      jsonFullEnv db tb do' to' n cap rv sv' := by
  funext x
  by_cases hx : x = "s"
  · subst hx
    simp [jsonFullEnv, Env.update]
  · simp [jsonFullEnv, Env.update, hx]

/-- Every fuel-bounded canonical prefix is token-well-formed.
-/
theorem refLexAux_tokensWellFormed (bs : Json.Bytes) (h30 : bs.length < 2 ^ 30) :
    ∀ fuel i, Json.Abi.TokensWellFormed (refLexAux bs fuel i) := by
  intro fuel
  induction fuel with
  | zero => intro i t ht; simp [refLexAux] at ht
  | succ fuel ih =>
      intro i t ht
      have hunf : refLexAux bs (fuel + 1) i =
          (let j := skipWs bs i
           if j < bs.length then
             match tokenAt bs j with
             | none => []
             | some tk => tk :: refLexAux bs fuel tk.stop
           else []) := rfl
      rw [hunf] at ht
      simp only at ht
      by_cases hj : skipWs bs i < bs.length
      · rw [if_pos hj] at ht
        cases htk : tokenAt bs (skipWs bs i) with
        | none =>
            rw [htk] at ht
            exact absurd ht (by simp)
        | some tk =>
            rw [htk] at ht
            simp only [List.mem_cons] at ht
            rcases ht with heq | ht
            · subst t
              obtain ⟨hstart, hlt, hle', -⟩ :=
                tokenAt_spec (bs := bs) (i := skipWs bs i) (tk := tk) (by omega) htk
              exact ⟨by omega, by omega⟩
            · exact ih tk.stop t ht
      · rw [if_neg hj] at ht
        exact absurd ht (by simp)

/-- The canonical prefix of an input below the 30-bit record bound is
token-well-formed. -/
theorem refLex_tokensWellFormed {bs : Json.Bytes} (h30 : bs.length < 2 ^ 30) :
    Json.Abi.TokensWellFormed (refLex bs) :=
  refLexAux_tokensWellFormed bs h30 (bs.length + 1) 0

/-- A successful call of a contract-derived kernel exposes a halting run of
the function and the contract's postcondition.
-/
theorem ofContract_exec_halts {f : Func} {c : Contract} (h : SatisfiesTotal f c)
    {args : List Val} {m : Mem} {v : Val} {m' : Mem}
    (hexec : (Kernel.ofContract f c h).kernel.exec args m = .ok v m') :
    ∃ (hp : c.pre args m), HaltsTo (initState f args m) (.ret v m') ∧
      c.post args m v m' := by
  classical
  by_cases hp : c.pre args m
  · dsimp only [Kernel.ofContract] at hexec
    rw [dif_pos hp] at hexec
    cases hexec
    have hspec := Classical.choose_spec (Classical.choose_spec (h args m hp))
    exact ⟨hp, hspec.1, hspec.2⟩
  · dsimp only [Kernel.ofContract] at hexec
    rw [dif_neg hp] at hexec
    exact absurd hexec (by simp)


/-- A tape word store at a live, in-bounds, writable word produces
`storedU64`.
-/
theorem json_store_word_env (env : Env) (tb : Block) (to' : Offset) (q w : Nat) (m : Mem)
    (blk : Alloc) (hblk : m.blocks tb = some blk)
    (htape : env "tape" = some (.ptr tb to'))
    (hin : to' + 8 * q + 8 ≤ blk.size) (hq : q < 2 ^ 64) (hal : to' % 8 = 0)
    (hw : blk.canWrite (to' + 8 * q) 8 = true) (h1 : (w : Int) < 2 ^ 64) :
    storeLValue env m (parserTapeIdx q) (.int (w : Int)) =
      .ok (storedU64 m blk tb (to' + 8 * q) (w : Int)) := by
  have harr : evalExpr env m (.var "tape" (.ptr .u64)) = .ok (.ptr tb to') := by
    simp [evalExpr, htape]
  have hidx : evalExpr env m (.const (.int (q : Int)) .u64) = .ok (.int (q : Int)) := by
    simp [evalExpr]
  have hint : Ty.interpret .u64 (q : Int) = (q : Int) := by
    simp [Ty.interpret, Ty.isSigned, Val.normalize]
    exact nat_mod_2_64 q hq
  have hin' : to' + q * Ty.sizeOf .u64 ≤ blk.size := by
    have h1 : to' + 8 * q ≤ blk.size := Nat.le_trans (Nat.le_add_right (to' + 8 * q) 8) hin
    have hq8 : q * 8 = 8 * q := Nat.mul_comm q 8
    simpa [Ty.sizeOf, Nat.mul_one, hq8] using h1
  have haddr : evalAddr env m
      (LValue.index (.var "tape" (.ptr .u64)) (.const (.int (q : Int)) .u64) .u64) =
      .ok (tb, to' + 8 * q) := by
    have h := evalAddr_index_scale env m
      (.var "tape" (.ptr .u64)) (.const (.int (q : Int)) .u64) .u64 tb to' q blk
      harr hidx hint hblk hin'
    have hq8 : to' + q * Ty.sizeOf .u64 = to' + 8 * q := by
      rw [show Ty.sizeOf .u64 = 8 from rfl, Nat.mul_comm q 8]
    rw [hq8] at h
    exact h
  have hal' : (to' + 8 * q) % 8 = 0 := by
    have h8 : (8 * q) % 8 = 0 := by omega
    rw [Nat.add_mod, hal, h8]
  simp [storeLValue, parserTapeIdx, haddr, LValue.ty, Chunk.ofTy?,
    storeU64_eq_stored hblk hin hal' hw]

/-- The assignment step that writes one tape word.
-/
theorem json_store_expr_step_env {env : Env} {tb : Block} {to' : Offset} {q w : Nat}
    {m : Mem} {blk : Alloc} {e : Expr} {s : Stmt} {k : Cont}
    (he : evalExpr env m e = .ok (.int (w : Int)))
    (hblk : m.blocks tb = some blk) (htape : env "tape" = some (.ptr tb to'))
    (hin : to' + 8 * q + 8 ≤ blk.size) (hq : q < 2 ^ 64) (hal : to' % 8 = 0)
    (hw : blk.canWrite (to' + 8 * q) 8 = true) (h1 : (w : Int) < 2 ^ 64) :
    Step ⟨env, m, .assign (parserTapeIdx q) e, .seq s k⟩
      (.step ⟨env, storedU64 m blk tb (to' + 8 * q) (w : Int), s, k⟩) := by
  have hstore : storeLValue env m
      (LValue.index (.var "tape" (.ptr .u64)) (.const (.int (q : Int)) .u64) .u64)
      (.int (w : Int)) = .ok (storedU64 m blk tb (to' + 8 * q) (w : Int)) :=
    json_store_word_env env tb to' q w m blk hblk htape hin hq hal hw h1
  have hstep : stepFun ⟨env, m, .assign (parserTapeIdx q) e, .seq s k⟩ =
      .step ⟨env, storedU64 m blk tb (to' + 8 * q) (w : Int), s, k⟩ := by
    unfold stepFun
    simp only [parserTapeIdx]
    rw [he]
    dsimp only
    rw [hstore]
    simp [finish]
  simpa [hstep] using Step_stepFun ⟨env, m, .assign (parserTapeIdx q) e, .seq s k⟩

/-- An unsigned greater-than comparison at a known result.
-/
theorem eval_cmp_gt_int {env : Env} {m : Mem} {a b : Expr} {wa wb : Int}
    (ha : evalExpr env m a = .ok (.int wa))
    (hb : evalExpr env m b = .ok (.int wb))
    (h : Ty.interpret a.ty wa > Ty.interpret a.ty wb) :
    evalExpr env m (.cmp .gt a b) = .ok (.int 1) := by
  rw [show evalExpr env m (.cmp .gt a b) = (match evalExpr env m a with
      | .error f => .error f
      | .ok va => match evalExpr env m b with
        | .error f => .error f
        | .ok vb => Val.compare a.ty .gt va vb) from rfl]
  rw [ha, hb]
  simp [Val.compare, h]

/-- An unsigned greater-than comparison that is false.
-/
theorem eval_cmp_gt_zero {env : Env} {m : Mem} {a b : Expr} {wa wb : Int}
    (ha : evalExpr env m a = .ok (.int wa))
    (hb : evalExpr env m b = .ok (.int wb))
    (h : ¬ Ty.interpret a.ty wa > Ty.interpret a.ty wb) :
    evalExpr env m (.cmp .gt a b) = .ok (.int 0) := by
  rw [show evalExpr env m (.cmp .gt a b) = (match evalExpr env m a with
      | .error f => .error f
      | .ok va => match evalExpr env m b with
        | .error f => .error f
        | .ok vb => Val.compare a.ty .gt va vb) from rfl]
  rw [ha, hb]
  simp [Val.compare, h]

/-- An unsigned equality comparison at a known result.
-/
theorem eval_cmp_eq_int {env : Env} {m : Mem} {a b : Expr} {wa wb : Int}
    (ha : evalExpr env m a = .ok (.int wa))
    (hb : evalExpr env m b = .ok (.int wb))
    (h : wa = wb) :
    evalExpr env m (.cmp .eq a b) = .ok (.int 1) := by
  rw [show evalExpr env m (.cmp .eq a b) = (match evalExpr env m a with
      | .error f => .error f
      | .ok va => match evalExpr env m b with
        | .error f => .error f
        | .ok vb => Val.compare a.ty .eq va vb) from rfl]
  rw [ha, hb]
  simp [Val.compare, h]

/-- An unsigned equality comparison that is false.
-/
theorem eval_cmp_eq_zero {env : Env} {m : Mem} {a b : Expr} {wa wb : Int}
    (ha : evalExpr env m a = .ok (.int wa))
    (hb : evalExpr env m b = .ok (.int wb))
    (h : wa ≠ wb) :
    evalExpr env m (.cmp .eq a b) = .ok (.int 0) := by
  rw [show evalExpr env m (.cmp .eq a b) = (match evalExpr env m a with
      | .error f => .error f
      | .ok va => match evalExpr env m b with
        | .error f => .error f
        | .ok vb => Val.compare a.ty .eq va vb) from rfl]
  rw [ha, hb]
  simp [Val.compare, h]

/-- A condition is true when its integer value is nonzero.
-/
theorem evalCond_true {env : Env} {m : Mem} {e : Expr} {w : Int}
    (h : evalExpr env m e = .ok (.int w)) (hw : w ≠ 0) :
    evalCond env m e = .ok true := by
  simp [evalCond, h, Val.truthy, hw]

/-- A condition is false when its integer value is zero.
-/
theorem evalCond_false {env : Env} {m : Mem} {e : Expr} {w : Int}
    (h : evalExpr env m e = .ok (.int w)) (hw : w = 0) :
    evalCond env m e = .ok false := by
  simp [evalCond, h, Val.truthy, hw]

/-- An unsigned 64-bit division by sixteen of a canonical word.
-/
theorem eval_u64_div16 (env : Env) (m : Mem) (x : Expr) (v : Nat)
    (hx : evalExpr env m x = .ok (.int (v : Int))) (hv : v < 2 ^ 64) :
    evalExpr env m (.arith .div x (.const (.int 16) .u64) .u64)
      = .ok (.int ((v / 16 : Nat) : Int)) := by
  have hv0 : (0 : Int) ≤ (v : Int) := by omega
  have hcanon : (v : Int) % 2 ^ 64 = (v : Int) := Int.emod_eq_of_lt hv0 (by exact_mod_cast hv)
  have h16 : (16 : Int) % 2 ^ 64 = 16 := Int.emod_eq_of_lt (by decide) (by decide)
  have h16ne : ¬ ((16 : Int) = 0) := by decide
  have htdiv : (v : Int).tdiv 16 = (v : Int) / 16 := Int.tdiv_eq_ediv_of_nonneg hv0
  have hfin : ((v : Int) / 16) % 2 ^ 64 = ((v / 16 : Nat) : Int) := by
    rw [Int.emod_eq_of_lt (Int.ediv_nonneg (a := (v : Int)) (b := 16) hv0 (by decide)) (by
      have h1 : (v : Int) / 16 ≤ (v : Int) := Int.ediv_le_self 16 hv0
      omega)]
    exact (Int.natCast_ediv v 16).symm
  simp only [evalExpr, hx, Val.arith, Val.ofSigned, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, Expr.ty, Bool.false_eq_true, if_false, false_and, hcanon, h16, h16ne,
    htdiv, hfin]

/-- The lexer body's statements: no calls, and `scan_token` as the only
extern.
-/
def jsonLexStmtOK : Stmt → Prop
  | .skip => True
  | .seq a b => jsonLexStmtOK a ∧ jsonLexStmtOK b
  | .assign _ _ => True
  | .ite _ t e => jsonLexStmtOK t ∧ jsonLexStmtOK e
  | .while _ body => jsonLexStmtOK body
  | .block s => jsonLexStmtOK s
  | .ret _ => True
  | .break => True
  | .continue => True
  | .call _ _ _ => False
  | .extern kd _ _ => kd = scanTokenKernel

/-- The lexer's continuations, built only from lexer statements.
-/
def jsonLexContOK : Cont → Prop
  | .stop => True
  | .seq b k => jsonLexStmtOK b ∧ jsonLexContOK k
  | .loop _ body k => jsonLexStmtOK body ∧ jsonLexContOK k
  | .block k => jsonLexContOK k
  | .frame _ _ k => jsonLexContOK k

/-- A state reached from the lexer body: a lexer statement and continuation.
-/
def jsonLexStateOK (s : State) : Prop := jsonLexStmtOK s.stmt ∧ jsonLexContOK s.k

/-- The lexer's body satisfies the lexer statement invariant.
-/
theorem jsonLexFunc_body_ok : jsonLexStmtOK jsonLexFunc.body := by
  simp [jsonLexStmtOK, jsonLexFunc, List.foldr]

/-- A successful `Mem.store` leaves every block's in-bounds check unchanged.
-/
theorem Mem.store_inBounds_of_ok {m : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} {m' : Mem} (h : m.store c b o v = .ok m') (b' : Block) (o' : Offset)
    (l : Nat) :
    m'.inBounds b' o' l = m.inBounds b' o' l := by
  unfold Mem.store at h
  cases hb : m.blocks b with
  | none =>
      simp only [hb] at h
      exact absurd h (by simp)
  | some blk =>
      simp only [hb] at h
      split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · split at h
          · exact absurd h (by simp)
          · cases h
            by_cases hbb : b' = b
            · rw [hbb]
              unfold Mem.inBounds
              rw [hb]
              dsimp only
              rw [if_pos (rfl : b = b)]
              dsimp only
              rfl
            · have hbo : (if b' = b then some (blk.writeRange o (Chunk.encode c v))
                  else m.blocks b') = m.blocks b' := by simp [hbb]
              show (match (if b' = b then some (blk.writeRange o (Chunk.encode c v))
                  else m.blocks b') with
                | none => false
                | some blk => decide (o' + l ≤ blk.size)) =
                (match m.blocks b' with
                | none => false
                | some blk => decide (o' + l ≤ blk.size))
              rw [hbo]

/-- A successful `Mem.store` leaves every block's writability unchanged.
-/
theorem Mem.store_writable_of_ok {m : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} {m' : Mem} (h : m.store c b o v = .ok m') (b' : Block) (o' : Offset)
    (l : Nat) :
    m'.writable b' o' l = m.writable b' o' l := by
  unfold Mem.store at h
  cases hb : m.blocks b with
  | none =>
      simp only [hb] at h
      exact absurd h (by simp)
  | some blk =>
      simp only [hb] at h
      split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · split at h
          · exact absurd h (by simp)
          · cases h
            by_cases hbb : b' = b
            · rw [hbb]
              unfold Mem.writable
              rw [hb]
              dsimp only
              rw [if_pos (rfl : b = b)]
              dsimp only
              rfl
            · have hbo : (if b' = b then some (blk.writeRange o (Chunk.encode c v))
                  else m.blocks b') = m.blocks b' := by simp [hbb]
              show (match (if b' = b then some (blk.writeRange o (Chunk.encode c v))
                  else m.blocks b') with
                | none => false
                | some blk => blk.canWrite o' l) =
                (match m.blocks b' with
                | none => false
                | some blk => blk.canWrite o' l)
              rw [hbo]

/-- The tape's header-word invariants survive a store.
-/
theorem jsonTapePre_store {m : Mem} {tb : Block} {to' : Offset} {cap : Nat}
    {c : Chunk} {b : Block} {o : Offset} {v : Val} {m' : Mem}
    (hstore : m.store c b o v = .ok m') (h : jsonTapePre m tb to' cap) :
    jsonTapePre m' tb to' cap := by
  obtain ⟨hal, hin0, hw0, hin1, hw1, hrest⟩ := h
  refine ⟨hal, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Mem.store_inBounds_of_ok hstore]; exact hin0
  · rw [Mem.store_writable_of_ok hstore]; exact hw0
  · rw [Mem.store_inBounds_of_ok hstore]; exact hin1
  · rw [Mem.store_writable_of_ok hstore]; exact hw1
  · intro h3
    obtain ⟨hI, hW⟩ := hrest h3
    exact ⟨by rw [Mem.store_inBounds_of_ok hstore]; exact hI,
      by rw [Mem.store_writable_of_ok hstore]; exact hW⟩

/-- The tape's header-word invariants survive an lvalue store.
-/
theorem jsonTapePre_storeLValue {env : Env} {m : Mem} {lv : LValue} {v : Val}
    {m' : Mem} {tb : Block} {to' : Offset} {cap : Nat}
    (hstore : storeLValue env m lv v = .ok m') (h : jsonTapePre m tb to' cap) :
    jsonTapePre m' tb to' cap := by
  unfold storeLValue at hstore
  split at hstore
  · cases hstore
  · split at hstore
    · cases hstore
    · exact jsonTapePre_store hstore h

/-! ### The computable continuations -/

theorem finish_stateOK_mem {env : Env} {m : Mem} {k : Cont} (hk : jsonLexContOK k) :
    (∀ s', finish env m k = .step s' → s'.mem = m ∧ jsonLexStateOK s') ∧
    (∀ v m', finish env m k = .ret v m' → m' = m) := by
  induction k with
  | stop =>
      refine ⟨?_, ?_⟩
      · intro s' h
        rw [show finish env m .stop = .fault .fellOffEnd from rfl] at h
        cases h
      · intro v m' h
        rw [show finish env m .stop = .fault .fellOffEnd from rfl] at h
        cases h
  | seq b k ih =>
      refine ⟨?_, ?_⟩
      · intro s' h
        rw [show finish env m (.seq b k) = .step ⟨env, m, b, k⟩ from rfl] at h
        cases h
        exact ⟨rfl, hk.1, hk.2⟩
      · intro v m' h
        rw [show finish env m (.seq b k) = .step ⟨env, m, b, k⟩ from rfl] at h
        cases h
  | block k ih =>
      rw [show finish env m (.block k) = finish env m k from rfl]
      exact ih hk
  | loop c body k ih =>
      have hih := ih hk.2
      constructor
      · intro s' h
        dsimp only [finish] at h
        split at h
        · cases h
          exact ⟨rfl, hk.1, hk.1, hk.2⟩
        · exact hih.1 s' h
        · cases h
      · intro v m' h
        dsimp only [finish] at h
        split at h
        · cases h
        · exact hih.2 v m' h
        · cases h
  | frame env' dest k ih =>
      refine ⟨?_, ?_⟩
      · intro s' h
        rw [show finish env m (.frame env' dest k) = .fault .fellOffEnd from rfl] at h
        cases h
      · intro v m' h
        rw [show finish env m (.frame env' dest k) = .fault .fellOffEnd from rfl] at h
        cases h

/-- Resuming a loop continuation yields a lexer state at the same heap, or
returns at the same heap.
-/
theorem finish_stateOK_mem_loop {env : Env} {m : Mem} {c : Expr} {body : Stmt}
    {k : Cont} (hb : jsonLexStmtOK body) (hk : jsonLexContOK k) :
    (∀ s', finish env m (.loop c body k) = .step s' → s'.mem = m ∧ jsonLexStateOK s') ∧
    (∀ v m', finish env m (.loop c body k) = .ret v m' → m' = m) :=
  finish_stateOK_mem ⟨hb, hk⟩

/-- Unwinding a return through a lexer continuation keeps the heap.
-/
theorem finishRet_stateOK_mem {env : Env} {m : Mem} {k : Cont} {v : Val}
    (hk : jsonLexContOK k) :
    (∀ s', finishRet env m k v = .step s' → s'.mem = m ∧ jsonLexStateOK s') ∧
    (∀ v' m', finishRet env m k v = .ret v' m' → m' = m) := by
  induction k generalizing v with
  | stop =>
      refine ⟨?_, ?_⟩
      · intro s' h
        rw [show finishRet env m .stop v = .ret v m from rfl] at h
        cases h
      · intro v' m' h
        rw [show finishRet env m .stop v = .ret v m from rfl] at h
        cases h
        rfl
  | seq b k ih =>
      rw [show finishRet env m (.seq b k) v = finishRet env m k v from rfl]
      exact ih hk.2
  | block k ih =>
      rw [show finishRet env m (.block k) v = finishRet env m k v from rfl]
      exact ih hk
  | loop c body k ih =>
      rw [show finishRet env m (.loop c body k) v = finishRet env m k v from rfl]
      exact ih hk.2
  | frame env' dest k ih =>
      cases dest with
      | none =>
          rw [show finishRet env m (.frame env' none k) v = finish env' m k from rfl]
          exact finish_stateOK_mem hk
      | some x =>
          rw [show finishRet env m (.frame env' (some x) k) v =
            finish (env'.update x v) m k from rfl]
          exact finish_stateOK_mem hk

/-- Unwinding a break through a lexer continuation keeps the heap.
-/
theorem finishBreak_stateOK_mem {env : Env} {m : Mem} {k : Cont}
    (hk : jsonLexContOK k) :
    (∀ s', finishBreak env m k = .step s' → s'.mem = m ∧ jsonLexStateOK s') ∧
    (∀ v m', finishBreak env m k = .ret v m' → m' = m) := by
  induction k with
  | stop =>
      refine ⟨?_, ?_⟩
      · intro s' h
        rw [show finishBreak env m .stop = .fault .breakOutsideLoop from rfl] at h
        cases h
      · intro v m' h
        rw [show finishBreak env m .stop = .fault .breakOutsideLoop from rfl] at h
        cases h
  | seq b k ih =>
      rw [show finishBreak env m (.seq b k) = finishBreak env m k from rfl]
      exact ih hk.2
  | block k ih =>
      rw [show finishBreak env m (.block k) = finishBreak env m k from rfl]
      exact ih hk
  | loop c body k ih =>
      rw [show finishBreak env m (.loop c body k) = finish env m k from rfl]
      exact finish_stateOK_mem hk.2
  | frame env' dest k ih =>
      refine ⟨?_, ?_⟩
      · intro s' h
        rw [show finishBreak env m (.frame env' dest k) = .fault .breakOutsideLoop from rfl] at h
        cases h
      · intro v m' h
        rw [show finishBreak env m (.frame env' dest k) = .fault .breakOutsideLoop from rfl] at h
        cases h

/-- Unwinding a continue through a lexer continuation keeps the heap.
-/
theorem finishContinue_stateOK_mem {env : Env} {m : Mem} {k : Cont}
    (hk : jsonLexContOK k) :
    (∀ s', finishContinue env m k = .step s' → s'.mem = m ∧ jsonLexStateOK s') ∧
    (∀ v m', finishContinue env m k = .ret v m' → m' = m) := by
  induction k with
  | stop =>
      refine ⟨?_, ?_⟩
      · intro s' h
        rw [show finishContinue env m .stop = .fault .continueOutsideLoop from rfl] at h
        cases h
      · intro v m' h
        rw [show finishContinue env m .stop = .fault .continueOutsideLoop from rfl] at h
        cases h
  | seq b k ih =>
      rw [show finishContinue env m (.seq b k) = finishContinue env m k from rfl]
      exact ih hk.2
  | block k ih =>
      rw [show finishContinue env m (.block k) = finishContinue env m k from rfl]
      exact ih hk
  | loop c body k ih =>
      rw [show finishContinue env m (.loop c body k) = finish env m (.loop c body k) from rfl]
      exact finish_stateOK_mem hk
  | frame env' dest k ih =>
      refine ⟨?_, ?_⟩
      · intro s' h
        rw [show finishContinue env m (.frame env' dest k) = .fault .continueOutsideLoop from rfl] at h
        cases h
      · intro v m' h
        rw [show finishContinue env m (.frame env' dest k) = .fault .continueOutsideLoop from rfl] at h
        cases h

/-- The recogniser kernel leaves the heap unchanged.
-/
theorem scanTokenKernel_exec_heap {args : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : scanTokenKernel.kernel.exec args m = .ok v m') : m' = m := by
  classical
  by_cases hp : scanTokenPre args m
  · dsimp only [scanTokenKernel, Kernel.ofContract] at h
    rw [dif_pos (show scanTokenContract.pre args m from hp)] at h
    cases h
    obtain ⟨b, o, i, n, bs, -, -, -, hm', -⟩ :=
      (Classical.choose_spec (Classical.choose_spec (scanToken_totalCorrect args m hp))).2
    exact hm'
  · dsimp only [scanTokenKernel, Kernel.ofContract] at h
    rw [dif_neg (show ¬ scanTokenContract.pre args m from hp)] at h
    exact absurd h (by simp)

/-- A continuation outcome that resums at an unchanged heap preserves the
tape invariants.
-/
theorem stepW_of_resume {m : Mem} {tb : Block} {to' : Offset} {cap : Nat}
    {o : Outcome} (hW : jsonTapePre m tb to' cap)
    (hstep : ∀ s', o = .step s' → s'.mem = m ∧ jsonLexStateOK s')
    (hret : ∀ v m', o = .ret v m' → m' = m) :
    (∀ s', o = .step s' → jsonTapePre s'.mem tb to' cap ∧ jsonLexStateOK s') ∧
    (∀ v m', o = .ret v m' → jsonTapePre m' tb to' cap) := by
  refine ⟨?_, ?_⟩
  · intro s' he
    obtain ⟨hmem, hok⟩ := hstep s' he
    exact ⟨hmem.symm ▸ hW, hok⟩
  · intro v m' he
    obtain hmem := hret v m' he
    exact hmem.symm ▸ hW

/-- One lexer step preserves the tape invariants and the lexer state shape.
-/
theorem Step_W_stateOK {tb : Block} {to' : Offset} {cap : Nat} {s : State}
    {o : Outcome} (hW : jsonTapePre s.mem tb to' cap) (hOK : jsonLexStateOK s)
    (h : Step s o) :
    (∀ s', o = .step s' → jsonTapePre s'.mem tb to' cap ∧ jsonLexStateOK s') ∧
    (∀ v m', o = .ret v m' → jsonTapePre m' tb to' cap) := by
  cases h with
  | skip hres =>
      rw [← Resume_eq_finish hres]
      exact stepW_of_resume hW (finish_stateOK_mem hOK.2).1 (finish_stateOK_mem hOK.2).2
  | seq =>
      refine ⟨?_, ?_⟩
      · intro s' he
        cases he
        exact ⟨hW, ⟨hOK.1.1, ⟨hOK.1.2, hOK.2⟩⟩⟩
      · intro v m' he; cases he
  | assignLocal he hres =>
      rw [← Resume_eq_finish hres]
      exact stepW_of_resume hW (finish_stateOK_mem hOK.2).1 (finish_stateOK_mem hOK.2).2
  | assignLocalFault he =>
      refine ⟨?_, ?_⟩
      · intro s' h; cases h
      · intro v m' h; cases h
  | assignHeap he hstore hres hlv =>
      rw [← Resume_eq_finish hres]
      exact stepW_of_resume (jsonTapePre_storeLValue hstore hW)
        (finish_stateOK_mem hOK.2).1 (finish_stateOK_mem hOK.2).2
  | assignHeapEvalFault he hlv =>
      refine ⟨?_, ?_⟩
      · intro s' h; cases h
      · intro v m' h; cases h
  | assignHeapStoreFault he hstore hlv =>
      refine ⟨?_, ?_⟩
      · intro s' h; cases h
      · intro v m' h; cases h
  | iteTrue he =>
      refine ⟨?_, ?_⟩
      · intro s' h; cases h
        exact ⟨hW, ⟨hOK.1.1, hOK.2⟩⟩
      · intro v m' h; cases h
  | iteFalse he =>
      refine ⟨?_, ?_⟩
      · intro s' h; cases h
        exact ⟨hW, ⟨hOK.1.2, hOK.2⟩⟩
      · intro v m' h; cases h
  | iteFault he =>
      refine ⟨?_, ?_⟩
      · intro s' h; cases h
      · intro v m' h; cases h
  | whileEnter hres =>
      rename_i wenv wm wc wbody wk
      have hb : jsonLexStmtOK wbody := hOK.1
      have hk : jsonLexContOK wk := hOK.2
      have hfl := finish_stateOK_mem_loop (env := wenv) (m := wm) (c := wc) hb hk
      rw [← Resume_eq_finish hres]
      exact stepW_of_resume hW hfl.1 hfl.2
  | blockEnter =>
      refine ⟨?_, ?_⟩
      · intro s' h; cases h
        exact ⟨hW, ⟨hOK.1, hOK.2⟩⟩
      · intro v m' h; cases h
  | retNoneResume hres =>
      rw [← ResumeRet_eq_finishRet hres]
      exact stepW_of_resume hW (finishRet_stateOK_mem hOK.2 (v := .undef)).1
        (finishRet_stateOK_mem hOK.2 (v := .undef)).2
  | retSomeResume he hres =>
      rw [← ResumeRet_eq_finishRet hres]
      exact stepW_of_resume hW (finishRet_stateOK_mem hOK.2).1
        (finishRet_stateOK_mem hOK.2).2
  | retFault he =>
      refine ⟨?_, ?_⟩
      · intro s' h; cases h
      · intro v m' h; cases h
  | call hargs => exact False.elim (by simpa [jsonLexStmtOK] using hOK.1)
  | callFault hargs =>
      refine ⟨?_, ?_⟩
      · intro s' h; cases h
      · intro v m' h; cases h
  | breakStep hres =>
      rw [← ResumeBreak_eq_finish hres]
      exact stepW_of_resume hW (finishBreak_stateOK_mem hOK.2).1
        (finishBreak_stateOK_mem hOK.2).2
  | continueStep hres =>
      rw [← ResumeContinue_eq_finish hres]
      exact stepW_of_resume hW (finishContinue_stateOK_mem hOK.2).1
        (finishContinue_stateOK_mem hOK.2).2
  | extern hargs hpre hexec hres =>
      have hkd : _ = scanTokenKernel := hOK.1
      rw [hkd] at hexec
      rw [← Resume_eq_finish hres]
      refine ⟨?_, ?_⟩
      · intro s' he
        obtain ⟨hmem, hok⟩ := (finish_stateOK_mem hOK.2).1 s' he
        refine ⟨?_, hok⟩
        rw [hmem, scanTokenKernel_exec_heap hexec]
        exact hW
      · intro v' m'' he
        obtain hmem := (finish_stateOK_mem hOK.2).2 v' m'' he
        rw [hmem, scanTokenKernel_exec_heap hexec]
        exact hW
  | externOutOfContract hargs hpre hexec hres =>
      have hkd : _ = scanTokenKernel := hOK.1
      rw [hkd] at hexec
      rw [← Resume_eq_finish hres]
      refine ⟨?_, ?_⟩
      · intro s' he
        obtain ⟨hmem, hok⟩ := (finish_stateOK_mem hOK.2).1 s' he
        refine ⟨?_, hok⟩
        rw [hmem, scanTokenKernel_exec_heap hexec]
        exact hW
      · intro v' m'' he
        obtain hmem := (finish_stateOK_mem hOK.2).2 v' m'' he
        rw [hmem, scanTokenKernel_exec_heap hexec]
        exact hW
  | externOutOfContractFault hargs hpre hexec =>
      refine ⟨?_, ?_⟩
      · intro s' h; cases h
      · intro v m' h; cases h
  | externArgFault hargs =>
      refine ⟨?_, ?_⟩
      · intro s' h; cases h
      · intro v m' h; cases h

/-- A halting lexer run from a lexer state preserves the tape's header-word
invariants.
-/
theorem HaltsTo_jsonTapePre {tb : Block} {to' : Offset} {cap : Nat} {s : State}
    {o : Outcome} (h : HaltsTo s o) :
    jsonTapePre s.mem tb to' cap → jsonLexStateOK s →
      (∀ v m', o = .ret v m' → jsonTapePre m' tb to' cap) := by
  induction h with
  | ret hstep =>
      intro hW hOK v m' he
      exact (Step_W_stateOK hW hOK hstep).2 v m' he
  | fault hstep =>
      intro hW hOK v m' he
      cases he
  | step hstep ht ih =>
      intro hW hOK v m' he
      obtain ⟨hW', hOK'⟩ := (Step_W_stateOK hW hOK hstep).1 _ rfl
      exact ih hW' hOK' v m' he

theorem jsonLex_writable_frame {db tb : Block} {do' to' : Offset} {n cap : Nat}
    {m m' : Mem} {v : Val}
    (hhalts : HaltsTo (initState jsonLexFunc
      [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m) (.ret v m'))
    (htape : jsonTapePre m tb to' cap) :
    jsonTapePre m' tb to' cap :=
  HaltsTo_jsonTapePre hhalts htape ⟨jsonLexFunc_body_ok, trivial⟩ v m' rfl

/-- The record words after the first token.
-/
theorem tapeRecords_tail {m : Mem} {tb : Block} {base : Offset} {tk : Json.Token}
    {rest : List Json.Token} (h : tapeRecords m tb base (tk :: rest)) :
    tapeRecords m tb (base + 8) rest := by
  intro k t hk
  have hget : (tk :: rest).get? (k + 1) = some t := by
    simpa [List.get?] using hk
  have h' := h (k + 1) t hget
  have heq : base + 8 * (k + 1) = base + 8 + 8 * k := by
    rw [Nat.mul_succ]; ac_rfl
  rwa [heq] at h'

/-- Equal-length token lists whose record words read back from one heap have
the same kind list.
-/
theorem tapeKinds_eq_of_tapeRecords {m : Mem} {tb : Block} {base : Offset}
    {toks toks' : List Json.Token}
    (h₁ : tapeRecords m tb base toks) (h₂ : tapeRecords m tb base toks')
    (hlen : toks.length = toks'.length) : tapeKinds toks = tapeKinds toks' := by
  induction toks generalizing toks' base with
  | nil =>
      cases toks' with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons tk rest ih =>
      cases toks' with
      | nil => simp at hlen
      | cons tk' rest' =>
          have hlen' : rest.length = rest'.length := by simpa using hlen
          have hkind : tk.kind = tk'.kind := by
            have a1 := h₁ 0 tk (by simp [List.get?])
            have a2 := h₂ 0 tk' (by simp [List.get?])
            have heq : encodeRecord tk.kind tk.start tk.stop =
                encodeRecord tk'.kind tk'.start tk'.stop := by
              rw [a1] at a2
              injection a2 with h
              injection h with h'
              exact_mod_cast h'
            have hm := congrArg (fun z => z % 16) heq
            rw [encodeRecord_mod, encodeRecord_mod] at hm
            have htag := congrArg kindOfTag? hm
            rw [kindOfTag?_kindTag, kindOfTag?_kindTag] at htag
            exact Option.some.inj htag
          rw [tapeKinds, tapeKinds]
          simp only [List.map_cons, hkind]
          simpa [tapeKinds] using
            ih (tapeRecords_tail h₁) (tapeRecords_tail h₂) hlen'

/-- A tape store below the record base leaves the record words unchanged.
-/
theorem tapeRecords_storedU64 {m : Mem} {blk : Alloc} {tb : Block} {base : Offset}
    {o : Offset} {toks : List Json.Token} {w : Int}
    (h : tapeRecords m tb base toks) (hblk : m.blocks tb = some blk)
    (ho : o + 8 ≤ base) :
    tapeRecords (storedU64 m blk tb o w) tb base toks := by
  intro k tk hk
  rw [storedU64_load_disjoint hblk
    (Or.inr (Nat.le_trans ho (Nat.le_add_right base (8 * k))))]
  exact h k tk hk

/-- Decoding the encoded ok header and prefix returns the reference
observation.
-/
theorem full_decode_ok {bs : Json.Bytes} (h30 : bs.length < 2 ^ 30) :
    ∃ obs, Json.Abi.decodeTape (Json.Abi.encodeTape okHeader (refLex bs)) = some obs ∧
      obs.status = .ok ∧ obs.tokens = refLex bs := by
  have hwf : Json.Abi.WellFormed okHeader (refLex bs) :=
    ⟨okHeader_wellFormed, refLex_tokensWellFormed (by omega)⟩
  refine ⟨_, Json.Abi.decodeTape_encodeTape okHeader (refLex bs) hwf, ?_, ?_⟩
  · simp [okHeader, Json.Abi.Header.observation]
  · simp [okHeader, Json.Abi.Header.observation]

/-- An admitted lexer kernel call returns its postcondition and keeps the
header words writable.
-/
theorem jsonLexKernel_exec_full {db tb : Block} {do' to' : Offset} {n cap : Nat}
    {bs : Json.Bytes} {m : Mem}
    (hlen : n = bs.length) (h30 : n < 2 ^ 30) (hcap : cap < 2 ^ 64)
    (hal : to' % 8 = 0) (hbytes : (Assertion.bytes db do' bs).holds m)
    (hrec : jsonTapeRecordsPre m tb to' cap)
    (hdis : db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16)
    (htape : jsonTapePre m tb to' cap) :
    ∃ v m', jsonLexKernel.kernel.exec
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m = .ok v m' ∧
      jsonLexPost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m v m' ∧
      jsonTapePre m' tb to' cap := by
  have hpre := jsonLexKernel_pre hlen h30 hcap hal hbytes hrec hdis
  obtain ⟨v, m', hexec, hpost⟩ := jsonLexKernel.sound _ _ hpre
  obtain ⟨-, hhalts, -⟩ := ofContract_exec_halts jsonLex_totalCorrect hexec
  exact ⟨v, m', hexec, hpost, jsonLex_writable_frame hhalts htape⟩

/-- An admitted machine kernel call returns the packed machine status and
leaves the heap unchanged.
-/
theorem jsonMachineKernel_exec {tb : Block} {to' : Offset} {count : Nat}
    {toks : List Json.Token} {m : Mem}
    (hlen : count = toks.length) (hc : count + 2 < 2 ^ 64) (hal : to' % 8 = 0)
    (hrec : tapeRecords m tb (to' + 16) toks) :
    ∃ b : Nat, jsonMachineKernel.kernel.exec [.ptr tb to', .int (count : Int)] m =
        .ok (.int (b : Int)) m ∧
      b = Json.Abi.statusCode (machineStatus toks) := by
  have hpre := jsonMachineKernel_pre hlen hc hal hrec
  obtain ⟨v, m', hexec, hpost⟩ := jsonMachineKernel.sound _ _ hpre
  obtain ⟨tb', to'', count', toks', hargs, hlen', hrec', hm, hv⟩ := hpost
  obtain ⟨⟨rfl, rfl⟩, hcountI⟩ := hargs
  rw [hm] at hexec
  have hkinds : tapeKinds toks = tapeKinds toks' :=
    tapeKinds_eq_of_tapeRecords hrec hrec' (by omega)
  have hlenEq : toks.length = toks'.length := by omega
  have hms := machineStatus_eq_of_tapeKinds hkinds hlenEq
  refine ⟨Json.Abi.statusCode (machineStatus toks), ?_, rfl⟩
  rw [hexec]
  simp only [KernelOutcome.ok.injEq]
  rw [hv, hms]
  simp




/-! ### Frame and status helpers for the entry composition -/

theorem jsonFrame_refl_mem (m : Mem) (tb : Block) (to' : Offset) (len : Nat) :
    jsonFrame m m tb to' len :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Re-basing a written-region frame by a fixed offset.
-/
theorem jsonFrame_shift {m m' : Mem} {tb : Block} {to' : Offset} {k len : Nat}
    (h : jsonFrame m m' tb (to' + k) len) :
    jsonFrame m m' tb to' (k + len) := by
  refine ⟨h.1, ?_⟩
  intro j hj
  apply h.2 j
  intro hmem
  exact hj ⟨Nat.le_trans (Nat.le_add_right to' k) hmem.1, by omega⟩

/-- Lengthening a written-region frame.
-/
theorem jsonFrame_mono {m m' : Mem} {tb : Block} {to' : Offset} {len : Nat}
    (h : jsonFrame m m' tb to' len) {len' : Nat} (hle : len ≤ len') :
    jsonFrame m m' tb to' len' := by
  refine ⟨h.1, ?_⟩
  intro j hj
  apply h.2 j
  intro hmem
  exact hj ⟨hmem.1, Nat.lt_of_lt_of_le hmem.2 (Nat.add_le_add_left hle to')⟩

/-- The lexer's status is one of `ok`, `invalid` and `outOfCapacity`. -/
theorem refLexStatus_cases (bs : Json.Bytes) (cap : Nat) :
    refLexStatus bs cap = .ok ∨ refLexStatus bs cap = .invalid ∨
      refLexStatus bs cap = .outOfCapacity := by
  unfold refLexStatus
  by_cases hc : fullRefMaxTokens cap < (refLex bs).length
  · simp [hc]
  · by_cases ht : Walk.tokenize bs = none
    · simp [hc, ht]
    · simp [hc, ht]

/-- The reference status agrees with the lexer's when the lexer runs out of
capacity. -/
theorem refStatus_eq_outOfCapacity_of_refLexStatus {bs : Json.Bytes} {cap : Nat}
    (h30 : bs.length < 2 ^ 30) (h : refLexStatus bs cap = .outOfCapacity) :
    refStatus bs cap = .outOfCapacity := by
  unfold refLexStatus at h
  by_cases hcap : fullRefMaxTokens cap < (refLex bs).length
  · unfold refStatus
    rw [if_neg (by omega), if_pos hcap]
  · rw [if_neg hcap] at h
    by_cases ht : Walk.tokenize bs = none
    · rw [if_pos ht] at h; exact absurd h (by decide)
    · rw [if_neg ht] at h; exact absurd h (by decide)

/-- The reference status agrees with the lexer's when the lexer's tokenizer
refuses the input. -/
theorem refStatus_eq_invalid_of_refLexStatus {bs : Json.Bytes} {cap : Nat}
    (h30 : bs.length < 2 ^ 30) (h : refLexStatus bs cap = .invalid) :
    refStatus bs cap = .invalid := by
  unfold refLexStatus at h
  by_cases hcap : fullRefMaxTokens cap < (refLex bs).length
  · rw [if_pos hcap] at h; exact absurd h (by decide)
  · rw [if_neg hcap] at h
    by_cases ht : Walk.tokenize bs = none
    · unfold refStatus
      rw [if_neg (by omega), if_neg hcap, if_pos ht]
    · rw [if_neg ht] at h; exact absurd h (by decide)

/-- The entry's tail after the machine: store the status word, store the
committed record count on success (zero on refusal), and return the status. -/
noncomputable def fullTailBody : Stmt :=
  .seq (.assign (parserTapeIdx 0) (.var "s" .u64))
    (.seq
      (.ite (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64))
        (.assign (parserTapeIdx 1)
          (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64))
        (.assign (parserTapeIdx 1) (.const (.int 0) .u64)))
      (.ret (some (.var "s" .u64))))

/-- The entry's machine step: on a zero lexer status, fold in the structural
verdict; otherwise keep the status. -/
noncomputable def fullMachineBody : Stmt :=
  .ite (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64))
    (.extern jsonMachineKernel [.var "tape" (.ptr .u64),
      .arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64] (some "s")) .skip

/-- The entry's continuation after the lexer call. -/
noncomputable def fullAfterLexBody : Stmt :=
  .seq (.assign (.local "s")
      (.arith .mod (.var "r" .u64) (.const (.int 16) .u64) .u64))
    (.seq fullMachineBody fullTailBody)

/-- The lexer call and the rest of the entry. -/
noncomputable def fullLexStmt : Stmt :=
  .seq (.extern jsonLexKernel [.var "data" (.ptr .u8), .var "n" .u64,
    .var "tape" (.ptr .u64), .var "cap" .u64] (some "r")) fullAfterLexBody

/-- The rest of the entry. -/
noncomputable def fullRestBody : Stmt := fullLexStmt

/-- The entry body after the status initialisers. -/
noncomputable def fullInnerBody : Stmt :=
  .seq (.assign (.local "s") (.const (.int 0) .u64)) fullRestBody

/-- The shared tail of the entry: two header stores and the return, from a
writable tape. -/
theorem jsonFull_tail_halts {env : Env} {tb : Block} {to' : Offset} {m : Mem}
    {blk : Alloc} {s : Json.Status} {w rv : Nat}
    (hblk : m.blocks tb = some blk) (htape : env "tape" = some (.ptr tb to'))
    (hs : env "s" = some (.int (w : Int))) (hw : w = Json.Abi.statusCode s)
    (hr : env "r" = some (.int (rv : Int))) (hrv64 : rv < 2 ^ 64)
    (hin0 : m.inBounds tb to' 8 = true) (hwr0 : m.writable tb to' 8 = true)
    (hin1 : m.inBounds tb (to' + 8) 8 = true) (hwr1 : m.writable tb (to' + 8) 8 = true)
    (hal : to' % 8 = 0) :
    HaltsTo ⟨env, m, fullTailBody, .stop⟩
      (.ret (.int (w : Int)) (storedU64 (storedU64 m blk tb to' (w : Int))
        (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int)))) tb (to' + 8)
        ((if s = .ok then rv / 16 else 0 : Nat) : Int))) ∧
      tapeWords (storedU64 (storedU64 m blk tb to' (w : Int))
        (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int)))) tb (to' + 8)
        ((if s = .ok then rv / 16 else 0 : Nat) : Int)) tb to'
        (Json.Abi.statusWord ⟨s, some ⟨0, 0, 0, 0⟩⟩)
        (if s = .ok then rv / 16 else 0) := by
  have hw0 : (0 : Int) ≤ (w : Int) := by
    rw [hw]; cases s <;> decide
  have hw64 : (w : Int) < 2 ^ 64 := by
    rw [hw]; cases s <;> decide
  have hk64 : (((if s = .ok then rv / 16 else 0 : Nat)) : Int) < 2 ^ 64 := by
    by_cases h : s = .ok
    · simp only [if_pos h]
      have hle : rv / 16 ≤ rv := Nat.div_le_self rv 16
      omega
    · simp only [if_neg h]; decide
  have hb0 : to' + 8 ≤ blk.size := by simpa [Mem.inBounds, hblk] using hin0
  have hc0 : blk.canWrite to' 8 = true := by simpa [Mem.writable, hblk] using hwr0
  have hb1 : to' + 8 * 1 + 8 ≤ blk.size := by
    simpa only [Nat.mul_one] using (show (to' + 8) + 8 ≤ blk.size from by
      simpa [Mem.inBounds, hblk] using hin1)
  have hc1 : blk.canWrite (to' + 8 * 1) 8 = true := by
    simpa only [Nat.mul_one] using (show blk.canWrite (to' + 8) 8 = true from by
      simpa [Mem.writable, hblk] using hwr1)
  have hstep1 : Step ⟨env, m, fullTailBody, .stop⟩
      (.step ⟨env, m, .assign (parserTapeIdx 0) (.var "s" .u64),
        Cont.seq
          (.seq (.ite (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64))
              (.assign (parserTapeIdx 1)
                (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64))
              (.assign (parserTapeIdx 1) (.const (.int 0) .u64)))
            (.ret (some (.var "s" .u64))))
          .stop⟩) := Step.seq
  have hstep2 : Step ⟨env, m, .assign (parserTapeIdx 0) (.var "s" .u64),
        Cont.seq
          (.seq (.ite (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64))
              (.assign (parserTapeIdx 1)
                (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64))
              (.assign (parserTapeIdx 1) (.const (.int 0) .u64)))
            (.ret (some (.var "s" .u64))))
          .stop⟩
      (.step ⟨env, storedU64 m blk tb to' (w : Int),
        .seq (.ite (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64))
            (.assign (parserTapeIdx 1)
              (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64))
            (.assign (parserTapeIdx 1) (.const (.int 0) .u64)))
          (.ret (some (.var "s" .u64))), .stop⟩) :=
    json_store_expr_step_env (env := env) (tb := tb) (to' := to') (q := 0) (w := w)
      (m := m) (blk := blk) (e := .var "s" .u64)
      (s := .seq (.ite (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64))
            (.assign (parserTapeIdx 1)
              (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64))
            (.assign (parserTapeIdx 1) (.const (.int 0) .u64)))
          (.ret (some (.var "s" .u64)))) (k := .stop)
      (by simp [evalExpr, hs]) hblk htape (by simpa using hb0) (by decide) hal hc0 hw64
  have hm2blk : (storedU64 m blk tb to' (w : Int)).blocks tb =
      some (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int)))) :=
    storedU64_blocks_same
  have hb1q : to' + 8 * 1 + 8 ≤
      (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int)))).size := by
    simpa [Alloc.writeRange_size] using hb1
  have hc1q : (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int)))).canWrite
      (to' + 8 * 1) 8 = true := by
    simpa [Alloc.canWrite_writeRange] using hc1
  have hal1 : (to' + 8 * 1) % 8 = 0 := by simp [Nat.add_mod, hal]
  have hstep3 : Step ⟨env, storedU64 m blk tb to' (w : Int),
        .seq (.ite (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64))
            (.assign (parserTapeIdx 1)
              (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64))
            (.assign (parserTapeIdx 1) (.const (.int 0) .u64)))
          (.ret (some (.var "s" .u64))), .stop⟩
      (.step ⟨env, storedU64 m blk tb to' (w : Int),
        .ite (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64))
          (.assign (parserTapeIdx 1)
            (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64))
          (.assign (parserTapeIdx 1) (.const (.int 0) .u64)),
        Cont.seq (.ret (some (.var "s" .u64))) .stop⟩) := Step.seq
  have heS : evalExpr env (storedU64 m blk tb to' (w : Int)) (.var "s" .u64) =
      .ok (.int (w : Int)) := by simp [evalExpr, hs]
  by_cases hsok : s = .ok
  · have hw0' : (w : Int) = 0 := by rw [hw, hsok]; rfl
    have hcondT : evalCond env (storedU64 m blk tb to' (w : Int))
        (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64)) = .ok true :=
      evalCond_true (eval_cmp_eq_int heS (by rfl) (by exact hw0'))
        (by decide : (1 : Int) ≠ 0)
    have hiteT : Step ⟨env, storedU64 m blk tb to' (w : Int),
          .ite (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64))
            (.assign (parserTapeIdx 1)
              (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64))
            (.assign (parserTapeIdx 1) (.const (.int 0) .u64)),
          .seq (.ret (some (.var "s" .u64))) .stop⟩
        (.step ⟨env, storedU64 m blk tb to' (w : Int),
          .assign (parserTapeIdx 1)
            (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64),
          .seq (.ret (some (.var "s" .u64))) .stop⟩) := Step.iteTrue hcondT
    have hdiv : evalExpr env (storedU64 m blk tb to' (w : Int))
        (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64) =
        .ok (.int ((rv / 16 : Nat) : Int)) :=
      eval_u64_div16 env (storedU64 m blk tb to' (w : Int)) (.var "r" .u64) rv
        (by simp [evalExpr, hr]) hrv64
    have hstep4T : Step ⟨env, storedU64 m blk tb to' (w : Int),
          .assign (parserTapeIdx 1)
            (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64),
          .seq (.ret (some (.var "s" .u64))) .stop⟩
        (.step ⟨env,
          storedU64 (storedU64 m blk tb to' (w : Int))
            (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
            tb (to' + 8 * 1) ((rv / 16 : Nat) : Int),
          .ret (some (.var "s" .u64)), .stop⟩) :=
      json_store_expr_step_env (env := env) (tb := tb) (to' := to') (q := 1)
        (w := rv / 16)
        (m := storedU64 m blk tb to' (w : Int))
        (blk := blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
        (e := .arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64)
        (s := .ret (some (.var "s" .u64))) (k := .stop)
        hdiv hm2blk htape hb1q (by decide) hal hc1q (by
          have hle : rv / 16 ≤ rv := Nat.div_le_self rv 16
          omega)
    have hstep5T : Step ⟨env,
          storedU64 (storedU64 m blk tb to' (w : Int))
            (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
            tb (to' + 8 * 1) ((rv / 16 : Nat) : Int),
          .ret (some (.var "s" .u64)), .stop⟩
        (.ret (.int (w : Int)) (storedU64 (storedU64 m blk tb to' (w : Int))
          (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
          tb (to' + 8 * 1) ((rv / 16 : Nat) : Int))) :=
      Step.retSomeResume (by simp [evalExpr, hs]) (ResumeRet.stop _ _ (.int (w : Int)))
    have htail := HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
      (HaltsTo.step hiteT (HaltsTo.step hstep4T (HaltsTo.ret hstep5T)))))
    refine ⟨by simpa [if_pos hsok] using htail, ?_, ?_⟩
    · have hm2load : (storedU64 m blk tb to' (w : Int)).load .u64 tb to' =
          .ok (.int (w : Int)) :=
        storedU64_load (m := m) (blk := blk) (b := tb) (o := to') (w := (w : Int))
          hblk hb0 hal hw0 hw64
      have hm3load : (storedU64 (storedU64 m blk tb to' (w : Int))
            (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
            tb (to' + 8 * 1) ((rv / 16 : Nat) : Int)).load .u64 tb to' =
          .ok (.int (w : Int)) := by
        rw [storedU64_load_disjoint (m := storedU64 m blk tb to' (w : Int))
          (blk := blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
          (b := tb) (o := to' + 8 * 1) (w := ((rv / 16 : Nat) : Int))
          (c := .u64) (o' := to') hm2blk (Or.inl (by simp [Chunk.size]))]
        exact hm2load
      simpa [tapeWords, Json.Abi.statusWord, hw, if_pos hsok] using hm3load
    · have hm3load1 : (storedU64 (storedU64 m blk tb to' (w : Int))
          (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
          tb (to' + 8 * 1) ((rv / 16 : Nat) : Int)).load .u64 tb (to' + 8) =
          .ok (.int ((rv / 16 : Nat) : Int)) :=
        storedU64_load (m := storedU64 m blk tb to' (w : Int))
          (blk := blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
          (b := tb) (o := to' + 8 * 1) (w := ((rv / 16 : Nat) : Int))
          hm2blk hb1q hal1 (by omega) (by
            have hle : rv / 16 ≤ rv := Nat.div_le_self rv 16
            omega)
      simpa [tapeWords, if_pos hsok] using hm3load1
  · have hcondF : evalCond env (storedU64 m blk tb to' (w : Int))
        (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64)) = .ok false := by
      have hwne : (w : Int) ≠ 0 := by
        rw [hw]
        cases s with
        | ok => exact absurd rfl hsok
        | invalid => decide
        | inputTooLong => decide
        | depthExceeded => decide
        | outOfCapacity => decide
      exact evalCond_false (eval_cmp_eq_zero heS (by rfl) (by exact hwne))
        (by decide : (0 : Int) = 0)
    have hiteF : Step ⟨env, storedU64 m blk tb to' (w : Int),
          .ite (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64))
            (.assign (parserTapeIdx 1)
              (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64))
            (.assign (parserTapeIdx 1) (.const (.int 0) .u64)),
          .seq (.ret (some (.var "s" .u64))) .stop⟩
        (.step ⟨env, storedU64 m blk tb to' (w : Int),
          .assign (parserTapeIdx 1) (.const (.int 0) .u64),
          .seq (.ret (some (.var "s" .u64))) .stop⟩) := Step.iteFalse hcondF
    have hstep4F : Step ⟨env, storedU64 m blk tb to' (w : Int),
          .assign (parserTapeIdx 1) (.const (.int 0) .u64),
          .seq (.ret (some (.var "s" .u64))) .stop⟩
        (.step ⟨env,
          storedU64 (storedU64 m blk tb to' (w : Int))
            (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
            tb (to' + 8 * 1) 0,
          .ret (some (.var "s" .u64)), .stop⟩) :=
      json_store_expr_step_env (env := env) (tb := tb) (to' := to') (q := 1) (w := 0)
        (m := storedU64 m blk tb to' (w : Int))
        (blk := blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
        (e := .const (.int 0) .u64) (s := .ret (some (.var "s" .u64))) (k := .stop)
        (by simp [evalExpr]) hm2blk htape hb1q (by decide) hal hc1q (by decide)
    have hstep5F : Step ⟨env,
          storedU64 (storedU64 m blk tb to' (w : Int))
            (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
            tb (to' + 8 * 1) 0,
          .ret (some (.var "s" .u64)), .stop⟩
        (.ret (.int (w : Int)) (storedU64 (storedU64 m blk tb to' (w : Int))
          (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
          tb (to' + 8 * 1) 0)) :=
      Step.retSomeResume (by simp [evalExpr, hs]) (ResumeRet.stop _ _ (.int (w : Int)))
    have htail := HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
      (HaltsTo.step hiteF (HaltsTo.step hstep4F (HaltsTo.ret hstep5F)))))
    refine ⟨by simpa [if_neg hsok] using htail, ?_, ?_⟩
    · have hm2load : (storedU64 m blk tb to' (w : Int)).load .u64 tb to' =
          .ok (.int (w : Int)) :=
        storedU64_load (m := m) (blk := blk) (b := tb) (o := to') (w := (w : Int))
          hblk hb0 hal hw0 hw64
      have hm3load : (storedU64 (storedU64 m blk tb to' (w : Int))
            (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
            tb (to' + 8 * 1) 0).load .u64 tb to' = .ok (.int (w : Int)) := by
        rw [storedU64_load_disjoint (m := storedU64 m blk tb to' (w : Int))
          (blk := blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
          (b := tb) (o := to' + 8 * 1) (w := 0) (c := .u64) (o' := to') hm2blk
          (Or.inl (by simp [Chunk.size]))]
        exact hm2load
      simpa [tapeWords, Json.Abi.statusWord, hw, if_neg hsok] using hm3load
    · have hm3load1 : (storedU64 (storedU64 m blk tb to' (w : Int))
          (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
          tb (to' + 8 * 1) 0).load .u64 tb (to' + 8) = .ok (.int 0) :=
        storedU64_load (m := storedU64 m blk tb to' (w : Int))
          (blk := blk.writeRange to' (Chunk.encode .u64 (.int (w : Int))))
          (b := tb) (o := to' + 8 * 1) (w := 0) hm2blk hb1q hal1 (by decide) (by decide)
      simpa [tapeWords, if_neg hsok] using hm3load1

/-- The two header stores leave the record words below the header untouched. -/
theorem jsonFull_tail_records {tb : Block} {to' : Offset} {m : Mem} {blk : Alloc}
    {toks : List Json.Token} {w k : Nat}
    (hrec : tapeRecords m tb (to' + 16) toks) (hblk : m.blocks tb = some blk) :
    tapeRecords (storedU64 (storedU64 m blk tb to' (w : Int))
      (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int)))) tb (to' + 8) (k : Int))
      tb (to' + 16) toks := by
  have h1 : tapeRecords (storedU64 m blk tb to' (w : Int)) tb (to' + 16) toks :=
    tapeRecords_storedU64 hrec hblk (o := to')
      (Nat.add_le_add_left (by decide : 8 ≤ 16) to')
  have hblk2 : (storedU64 m blk tb to' (w : Int)).blocks tb =
      some (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int)))) :=
    storedU64_blocks_same
  exact tapeRecords_storedU64 h1 hblk2 (o := to' + 8)
    (by rw [Nat.add_assoc]; exact Nat.le_refl _)

/-- The two header stores keep the written-region frame. -/
theorem jsonFull_tail_frame {m m₁ : Mem} {tb : Block} {to' : Offset} {blk : Alloc}
    {len : Nat} {w k : Nat}
    (hfr : jsonFrame m m₁ tb to' len) (hblk : m₁.blocks tb = some blk)
    (hlen : 16 ≤ len) :
    jsonFrame m (storedU64 (storedU64 m₁ blk tb to' (w : Int))
      (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int)))) tb (to' + 8) (k : Int))
      tb to' len := by
  have h1 : jsonFrame m (storedU64 m₁ blk tb to' (w : Int)) tb to' len :=
    jsonFrame_store (o := to') (len := len) (w := (w : Int)) hfr hblk
      ⟨Nat.le_refl _,
        Nat.add_le_add_left (Nat.le_trans (by decide : 8 ≤ 16) hlen) to'⟩
  have hblk2 : (storedU64 m₁ blk tb to' (w : Int)).blocks tb =
      some (blk.writeRange to' (Chunk.encode .u64 (.int (w : Int)))) :=
    storedU64_blocks_same
  exact jsonFrame_store (o := to' + 8) (len := len) (w := (k : Int)) h1 hblk2
    ⟨Nat.le_add_right to' 8,
      Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.le_refl _)
        (Nat.add_le_add_left hlen to')⟩

/-- The entry's postcondition from a completed tail. -/
theorem jsonFull_post_of_frame {db tb : Block} {do' to' : Offset} {n cap : Nat}
    {m m' : Mem} {bs : Json.Bytes} {s : Json.Status} {w : Nat}
    (hbslen : bs.length = n) (h30 : bs.length < 2 ^ 30)
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hstatus : refStatus bs cap = s) (hw : w = Json.Abi.statusCode s)
    (hwords : tapeWords m' tb to'
      (Json.Abi.statusWord ⟨s, some ⟨0, 0, 0, 0⟩⟩) (tapeCountWord bs cap))
    (hrec : tapeRecords m' tb (to' + 16) ((refLex bs).take (refLexCount bs cap)))
    (hfr : jsonFrame m m' tb to' (16 + 8 * refLexCount bs cap))
    (hok : s = .ok → refLexCount bs cap = (refLex bs).length ∧
      tapeWords m' tb to' (Json.Abi.statusWord okHeader) (refLexCount bs cap) ∧
      ∃ obs, Json.Abi.decodeTape (Json.Abi.encodeTape okHeader (refLex bs)) = some obs ∧
        obs.status = .ok ∧ obs.tokens = refLex bs) :
    jsonFullPost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m
      (.int (w : Int)) m' := by
  refine ⟨db, tb, do', to', n, cap, bs, rfl, hbslen, h30, hbytes, ?_, ?_,
    hrec, hfr, ?_⟩
  · rw [hstatus, hw]
  · rw [hstatus]
    exact hwords
  · intro hst
    have hs : s = .ok := by rw [← hstatus]; exact hst
    exact hok hs

/-! ### Entry totality -/

/-- Every admitted `json_parse` call terminates, does not fault and meets the
full postcondition. -/
theorem jsonFull_totalCorrect :
    SatisfiesTotal jsonFullFunc jsonFullContract := by
  intro args m hpre
  obtain ⟨db, tb, do', to', n, cap, hargs, h2, hcap64, htape, hrecpre, hinp, hdis⟩ := hpre
  subst hargs
  obtain ⟨h30, hinb, hread⟩ := hinp
  obtain ⟨hal, hin0, hwr0, hin1, hwr1, hrest⟩ := htape
  have htape0 : jsonTapePre m tb to' cap := ⟨hal, hin0, hwr0, hin1, hwr1, hrest⟩
  obtain ⟨bs, hbslen, hbytes⟩ := input_bytes_of_readable hread
  let E0 : Env := jsonEnv db tb do' to' n cap
  let E1 : Env := E0.update "r" (.int 0)
  let E2 : Env := jsonFullEnv db tb do' to' n cap 0 0
  have s1 : Step ⟨E0, m, jsonFullFunc.body, .stop⟩
      (.step ⟨E0, m, .assign (.local "r") (.const (.int 0) .u64), .seq fullInnerBody .stop⟩) := by
    change Step ⟨E0, m,
      .seq (.assign (.local "r") (.const (.int 0) .u64)) fullInnerBody, .stop⟩ _
    exact Step.seq
  have s2 : Step ⟨E0, m, .assign (.local "r") (.const (.int 0) .u64),
        .seq fullInnerBody .stop⟩
      (.step ⟨E1, m, fullInnerBody, .stop⟩) :=
    Step.assignLocal (by simp [evalExpr]) (Resume.seq (E0.update "r" (.int 0)) m fullInnerBody .stop)
  have s3 : Step ⟨E1, m, fullInnerBody, .stop⟩
      (.step ⟨E1, m, .assign (.local "s") (.const (.int 0) .u64), .seq fullRestBody .stop⟩) := by
    change Step ⟨E1, m, .seq (.assign (.local "s") (.const (.int 0) .u64)) fullRestBody, .stop⟩ _
    exact Step.seq
  have s4 : Step ⟨E1, m, .assign (.local "s") (.const (.int 0) .u64),
        .seq fullRestBody .stop⟩
      (.step ⟨E2, m, fullRestBody, .stop⟩) :=
    Step.assignLocal (by simp [evalExpr])
      (Resume.seq (E1.update "s" (.int 0)) m fullRestBody .stop)
  have s5 : Step ⟨E2, m, fullRestBody, .stop⟩
      (.step ⟨E2, m, .extern jsonLexKernel
        [.var "data" (.ptr .u8), .var "n" .u64, .var "tape" (.ptr .u64), .var "cap" .u64]
        (some "r"), .seq fullAfterLexBody .stop⟩) := by
    change Step ⟨E2, m, .seq (.extern jsonLexKernel
        [.var "data" (.ptr .u8), .var "n" .u64, .var "tape" (.ptr .u64), .var "cap" .u64]
        (some "r")) fullAfterLexBody, .stop⟩ _
    exact Step.seq
  have hhargsLex : evalExprs E2 m
      [.var "data" (.ptr .u8), .var "n" .u64, .var "tape" (.ptr .u64), .var "cap" .u64] =
      .ok [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] := by
    simp [evalExprs, evalExpr, E2]
  have hpreLex : jsonLexKernel.kernel.pre
      [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m = true :=
    jsonLexKernel_pre hbslen.symm h30 hcap64 hal hbytes hrecpre hdis
  obtain ⟨v₁, m₁, hexecLex, hlexpost, htape₁⟩ :=
    jsonLexKernel_exec_full hbslen.symm h30 hcap64 hal hbytes hrecpre hdis htape0
  obtain ⟨db', tb', do₂, to₂, n', cap', bs', hargs', hn', hbytes', hv, hrec', hframe'⟩ := hlexpost
  cases hargs'
  have hbs'eq : bs = bs' := bytes_unique hbslen hn'.symm hbytes hbytes'
  subst bs'
  let stc : Nat := Json.Abi.statusCode (refLexStatus bs cap)
  let cnt : Nat := refLexCount bs cap
  let rv : Int := ((cnt * 16 + stc : Nat) : Int)
  have hv1 : v₁ = .int rv := by
    simpa [lexCode, rv, stc, cnt] using hv
  have hcnt_le : cnt ≤ (refLex bs).length := refLexCount_le_length bs cap
  have hcnt64 : cnt + 2 < 2 ^ 64 := by
    have := refLex_length_le bs
    omega
  have hstc_lt : stc < 16 := by
    unfold stc
    cases refLexStatus bs cap <;> decide
  have hrv64 : cnt * 16 + stc < 2 ^ 64 := by
    have h1 : cnt * 16 ≤ 17179869168 := by
      have h2 : cnt ≤ 1073741823 := by
        have h3 := refLex_length_le bs
        have h4 : cnt ≤ (refLex bs).length := refLexCount_le_length bs cap
        omega
      calc cnt * 16 ≤ 1073741823 * 16 := Nat.mul_le_mul_right 16 h2
        _ = 17179869168 := by decide
    have h2 : stc ≤ 15 := by omega
    omega
  have hstc0_iff : stc = 0 ↔ refLexStatus bs cap = .ok := by
    unfold stc
    cases refLexStatus bs cap <;> simp [Json.Abi.statusCode]
  let E3 : Env := jsonFullEnv db tb do' to' n cap rv 0
  let E4 : Env := jsonFullEnv db tb do' to' n cap rv (stc : Int)
  have hE3 : E2.update "r" (.int rv) = E3 := jsonFullEnv_update_r db tb do' to' n cap 0 0 rv
  have hevalMod : evalExpr E3 m₁
      (.arith .mod (.var "r" .u64) (.const (.int 16) .u64) .u64) =
      .ok (.int (stc : Int)) := by
    have h := eval_u64_mod16 E3 m₁ (.var "r" .u64) (cnt * 16 + stc)
      (by simp [evalExpr, E3, rv]) hrv64
    simpa [show (cnt * 16 + stc) % 16 = stc from by omega] using h
  have hE4 : E3.update "s" (.int (stc : Int)) = E4 :=
    jsonFullEnv_update_s db tb do' to' n cap rv 0 (stc : Int)
  have s6 : Step ⟨E2, m, .extern jsonLexKernel
        [.var "data" (.ptr .u8), .var "n" .u64, .var "tape" (.ptr .u64), .var "cap" .u64]
        (some "r"), .seq fullAfterLexBody .stop⟩
      (.step ⟨E3, m₁, fullAfterLexBody, .stop⟩) := by
    have h := Step.extern (env := E2) (m := m) (kd := jsonLexKernel)
      (args := [.var "data" (.ptr .u8), .var "n" .u64, .var "tape" (.ptr .u64),
        .var "cap" .u64]) (dest := some "r") (k := .seq fullAfterLexBody .stop)
      hhargsLex hpreLex (by simpa [hv1] using hexecLex) (Resume.seq _ _ _ _)
    simpa [bindDest, hE3] using h
  have s7 : Step ⟨E3, m₁, fullAfterLexBody, .stop⟩
      (.step ⟨E3, m₁,
        .assign (.local "s") (.arith .mod (.var "r" .u64) (.const (.int 16) .u64) .u64),
        .seq (.seq fullMachineBody fullTailBody) .stop⟩) := by
    change Step ⟨E3, m₁, .seq
      (.assign (.local "s") (.arith .mod (.var "r" .u64) (.const (.int 16) .u64) .u64))
      (.seq fullMachineBody fullTailBody), .stop⟩ _
    exact Step.seq
  have s8 : Step ⟨E3, m₁,
        .assign (.local "s") (.arith .mod (.var "r" .u64) (.const (.int 16) .u64) .u64),
        .seq (.seq fullMachineBody fullTailBody) .stop⟩
      (.step ⟨E4, m₁, .seq fullMachineBody fullTailBody, .stop⟩) := by
    have hs := Step.assignLocal hevalMod
      (Resume.seq (E3.update "s" (.int (stc : Int))) m₁
        (.seq fullMachineBody fullTailBody) .stop)
    simpa [hE4] using hs
  have s9 : Step ⟨E4, m₁, .seq fullMachineBody fullTailBody, .stop⟩
      (.step ⟨E4, m₁, fullMachineBody, .seq fullTailBody .stop⟩) := Step.seq
  have hpref : ∀ {s' : State} {o : Outcome},
      Step ⟨E4, m₁, fullMachineBody, .seq fullTailBody .stop⟩ (.step s') →
      HaltsTo s' o → HaltsTo ⟨E0, m, jsonFullFunc.body, .stop⟩ o := by
    intro s' o hstep hrest
    exact HaltsTo.step s1 (HaltsTo.step s2 (HaltsTo.step s3 (HaltsTo.step s4
      (HaltsTo.step s5 (HaltsTo.step s6 (HaltsTo.step s7 (HaltsTo.step s8
        (HaltsTo.step s9 (HaltsTo.step hstep hrest)))))))))
  by_cases hstc0 : stc = 0
  · -- the lexer accepted: the machine decides
    have hok : refLexStatus bs cap = .ok := hstc0_iff.mp hstc0
    have hcntlen : cnt = (refLex bs).length := refLexCount_eq_length hok
    have htake_full : (refLex bs).take cnt = refLex bs := by
      rw [hcntlen]; exact List.take_length
    have hnotCap : ¬ fullRefMaxTokens cap < (refLex bs).length := by
      intro hc
      unfold refLexStatus at hok
      rw [if_pos hc] at hok
      exact absurd hok (by decide)
    have hlexne : Walk.tokenize bs ≠ none := by
      intro ht
      unfold refLexStatus at hok
      rw [if_neg hnotCap, if_pos ht] at hok
      exact absurd hok (by decide)
    have hrefStat : refStatus bs cap = machineStatus (refLex bs) :=
      refStatus_eq_machineStatus (by omega) hnotCap hlexne
    let smach : Nat := Json.Abi.statusCode (machineStatus (refLex bs))
    have hsw : smach = Json.Abi.statusCode (refStatus bs cap) := by
      simp [smach, hrefStat]
    have hcondT : evalCond E4 m₁
        (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64)) = .ok true := by
      refine evalCond_true ?_ (by decide : (1 : Int) ≠ 0)
      exact eval_cmp_eq_int (wa := (stc : Int)) (wb := 0)
        (by simp [evalExpr, E4]) (by simp [evalExpr]) (by simp [hstc0])
    have hcntTake : cnt = ((refLex bs).take cnt).length := by
      rw [List.length_take]; omega
    have hmachPre : jsonMachineKernel.kernel.pre [.ptr tb to', .int (cnt : Int)] m₁ = true :=
      jsonMachineKernel_pre hcntTake hcnt64 htape₁.1 hrec'
    have htapeEval : evalExpr E4 m₁ (.var "tape" (.ptr .u64)) = .ok (.ptr tb to') := by
      simp [evalExpr, E4]
    have hdivExpr : evalExpr E4 m₁
        (.arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64) =
        .ok (.int (cnt : Int)) := by
      have h := eval_u64_div16 E4 m₁ (.var "r" .u64) (cnt * 16 + stc)
        (by simp [evalExpr, E4, rv]) hrv64
      simpa [show (cnt * 16 + stc) / 16 = cnt from by omega] using h
    have hmachArgs : evalExprs E4 m₁
        [.var "tape" (.ptr .u64),
         .arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64] =
        .ok [.ptr tb to', .int (cnt : Int)] := by
      simp [evalExprs, htapeEval, hdivExpr]
    have hmachExec : jsonMachineKernel.kernel.exec [.ptr tb to', .int (cnt : Int)] m₁ =
        .ok (.int (Json.Abi.statusCode (machineStatus (refLex bs)) : Int)) m₁ := by
      obtain ⟨b, hexec, hb⟩ := jsonMachineKernel_exec hcntTake hcnt64 htape₁.1 hrec'
      rw [hb, htake_full] at hexec
      exact hexec
    let E5 : Env := jsonFullEnv db tb do' to' n cap rv (smach : Int)
    have hE5 : E4.update "s" (.int (smach : Int)) = E5 :=
      jsonFullEnv_update_s db tb do' to' n cap rv (stc : Int) (smach : Int)
    have hstepM1 : Step ⟨E4, m₁, fullMachineBody, .seq fullTailBody .stop⟩
        (.step ⟨E4, m₁, .extern jsonMachineKernel [.var "tape" (.ptr .u64),
          .arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64] (some "s"),
          .seq fullTailBody .stop⟩) := by
      change Step ⟨E4, m₁, .ite
        (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64))
        (.extern jsonMachineKernel [.var "tape" (.ptr .u64),
          .arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64] (some "s")) .skip,
        .seq fullTailBody .stop⟩ _
      exact Step.iteTrue hcondT
    have hstepM2 : Step ⟨E4, m₁, .extern jsonMachineKernel
          [.var "tape" (.ptr .u64),
           .arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64] (some "s"),
          .seq fullTailBody .stop⟩
        (.step ⟨E5, m₁, fullTailBody, .stop⟩) := by
      have h := Step.extern (env := E4) (m := m₁) (kd := jsonMachineKernel)
        (args := [.var "tape" (.ptr .u64),
          .arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64])
        (dest := some "s") (k := .seq fullTailBody .stop)
        hmachArgs hmachPre hmachExec (Resume.seq _ _ _ _)
      simpa [bindDest, hE5, smach] using h
    cases htb₁ : m₁.blocks tb with
    | none =>
      have hin := htape₁.2.1
      rw [Mem.inBounds, htb₁] at hin
      exact absurd hin (by simp)
    | some tblk =>
      have hblk := htb₁
      have hsw' : smach = Json.Abi.statusCode (refStatus bs cap) := hsw
      obtain ⟨htail, hwords⟩ :=
        jsonFull_tail_halts (env := E5) (tb := tb) (to' := to') (m := m₁)
          (blk := tblk) (s := refStatus bs cap) (w := Json.Abi.statusCode (refStatus bs cap))
          (rv := cnt * 16 + stc)
          hblk (by simp [E5]) (by simp [E5, hsw']) (by rfl)
          (by simp [E5, rv]) hrv64
          htape₁.2.1 htape₁.2.2.1 htape₁.2.2.2.1 htape₁.2.2.2.2.1 hal
      have hkw : (if refStatus bs cap = .ok then (cnt * 16 + stc) / 16 else 0) =
          tapeCountWord bs cap := by
        unfold tapeCountWord
        by_cases hr : refStatus bs cap = .ok
        · rw [if_pos hr, if_pos hr, hcntlen]
          omega
        · rw [if_neg hr, if_neg hr]
      let mfin : Mem := storedU64 (storedU64 m₁ tblk tb to'
          (Json.Abi.statusCode (refStatus bs cap) : Int))
        (tblk.writeRange to' (Chunk.encode .u64
          (.int (Json.Abi.statusCode (refStatus bs cap) : Int)))) tb (to' + 8)
        (((if refStatus bs cap = .ok then (cnt * 16 + stc) / 16 else 0 : Nat)) : Int)
      have hwords' : tapeWords mfin tb to'
          (Json.Abi.statusWord ⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩)
          (tapeCountWord bs cap) := by
        simpa [mfin, hkw] using hwords
      have hrecFin : tapeRecords mfin tb (to' + 16) ((refLex bs).take (refLexCount bs cap)) :=
        jsonFull_tail_records hrec' hblk
      have hframeFin : jsonFrame m mfin tb to' (16 + 8 * refLexCount bs cap) :=
        jsonFull_tail_frame (jsonFrame_shift (k := 16) hframe') hblk (by omega)
      refine ⟨.int (Json.Abi.statusCode (refStatus bs cap)),
        mfin, ?_, ?_⟩
      · exact hpref hstepM1 (HaltsTo.step hstepM2 htail)
      · exact jsonFull_post_of_frame (db := db) (tb := tb) (do' := do') (to' := to')
          (n := n) (cap := cap) (m := m) (m' := mfin) (bs := bs)
          (s := refStatus bs cap) (w := Json.Abi.statusCode (refStatus bs cap))
          hbslen (by omega) hbytes rfl rfl hwords' hrecFin hframeFin
          (fun hs => by
            refine ⟨hcntlen, ?_, full_decode_ok (by omega)⟩
            have hc : tapeCountWord bs cap = refLexCount bs cap := by
              unfold tapeCountWord
              rw [hs]
              rfl
            have hz : Json.Abi.statusWord
                (⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩ : Json.Abi.Header) = 0 := by
              rw [hs]
              rfl
            refine ⟨?_, ?_⟩
            · have hw0 := hwords'.1
              rw [hz] at hw0
              simpa [okHeader, Json.Abi.statusWord, Json.Abi.statusCode] using hw0
            · simpa [hc] using hwords'.2)
  · -- the lexer refused: its packed status stands
    have hstatEq : refStatus bs cap = refLexStatus bs cap := by
      rcases refLexStatus_cases bs cap with h | h | h
      · exact absurd (hstc0_iff.mpr h) hstc0
      · exact (refStatus_eq_invalid_of_refLexStatus (by omega) h).trans h.symm
      · exact (refStatus_eq_outOfCapacity_of_refLexStatus (by omega) h).trans h.symm
    have hstcw : stc = Json.Abi.statusCode (refStatus bs cap) := by
      rw [hstatEq]
    have hcondF : evalCond E4 m₁
        (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64)) = .ok false := by
      refine evalCond_false ?_ (by decide : (0 : Int) = 0)
      exact eval_cmp_eq_zero (wa := (stc : Int)) (wb := 0)
        (by simp [evalExpr, E4]) (by simp [evalExpr]) (by simp [hstc0])
    have hstepM1 : Step ⟨E4, m₁, fullMachineBody, .seq fullTailBody .stop⟩
        (.step ⟨E4, m₁, .skip, .seq fullTailBody .stop⟩) := by
      change Step ⟨E4, m₁, .ite
        (.cmp .eq (.var "s" .u64) (.const (.int 0) .u64))
        (.extern jsonMachineKernel [.var "tape" (.ptr .u64),
          .arith .div (.var "r" .u64) (.const (.int 16) .u64) .u64] (some "s")) .skip,
        .seq fullTailBody .stop⟩ _
      exact Step.iteFalse hcondF
    have hstepM2 : Step ⟨E4, m₁, .skip, .seq fullTailBody .stop⟩
        (.step ⟨E4, m₁, fullTailBody, .stop⟩) := Step.skip (Resume.seq _ _ _ _)
    cases htb₁ : m₁.blocks tb with
    | none =>
      have hin := htape₁.2.1
      rw [Mem.inBounds, htb₁] at hin
      exact absurd hin (by simp)
    | some tblk =>
      have hblk := htb₁
      obtain ⟨htail, hwords⟩ :=
        jsonFull_tail_halts (env := E4) (tb := tb) (to' := to') (m := m₁)
          (blk := tblk) (s := refStatus bs cap) (w := Json.Abi.statusCode (refStatus bs cap))
          (rv := cnt * 16 + stc)
          hblk (by simp [E4]) (by simp [E4, hstcw]) (by rfl)
          (by simp [E4, rv]) hrv64
          htape₁.2.1 htape₁.2.2.1 htape₁.2.2.2.1 htape₁.2.2.2.2.1 hal
      have hne : refStatus bs cap ≠ .ok := by
        intro h
        have h1 : refLexStatus bs cap = .ok := by
          rw [← hstatEq]; exact h
        exact hstc0 (hstc0_iff.mpr h1)
      have hkw : (if refStatus bs cap = .ok then (cnt * 16 + stc) / 16 else 0) =
          tapeCountWord bs cap := by
        unfold tapeCountWord
        rw [if_neg hne, if_neg hne]
      let mfin : Mem := storedU64 (storedU64 m₁ tblk tb to'
          (Json.Abi.statusCode (refStatus bs cap) : Int))
        (tblk.writeRange to' (Chunk.encode .u64
          (.int (Json.Abi.statusCode (refStatus bs cap) : Int)))) tb (to' + 8)
        (((if refStatus bs cap = .ok then (cnt * 16 + stc) / 16 else 0 : Nat)) : Int)
      have hwords' : tapeWords mfin tb to'
          (Json.Abi.statusWord ⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩)
          (tapeCountWord bs cap) := by
        simpa [mfin, hkw] using hwords
      have hrecFin : tapeRecords mfin tb (to' + 16) ((refLex bs).take (refLexCount bs cap)) :=
        jsonFull_tail_records hrec' hblk
      have hframeFin : jsonFrame m mfin tb to' (16 + 8 * refLexCount bs cap) :=
        jsonFull_tail_frame (jsonFrame_shift (k := 16) hframe') hblk (by omega)
      refine ⟨.int (Json.Abi.statusCode (refStatus bs cap)),
        mfin, ?_, ?_⟩
      · exact hpref hstepM1 (HaltsTo.step hstepM2 htail)
      · exact jsonFull_post_of_frame (db := db) (tb := tb) (do' := do') (to' := to')
          (n := n) (cap := cap) (m := m) (m' := mfin) (bs := bs)
          (s := refStatus bs cap) (w := Json.Abi.statusCode (refStatus bs cap))
          hbslen (by omega) hbytes rfl rfl hwords' hrecFin hframeFin
          (fun h => absurd (hstcw.trans (by rw [h]; rfl)) hstc0)

theorem jsonFull_verified : Verified jsonFullFunc jsonFullContract := by
  exact satisfiesTotal_verified jsonFull_totalCorrect

/-- The full entry is fault free. -/
theorem jsonFull_faultFree : FaultFree jsonFullFunc jsonFullContract := by
  exact (satisfiesTotal_verified jsonFull_totalCorrect).2

/-! ## The source binding of the shipped entry -/

def fullSource : String := include_str "../../c/json_parser.c"
def fullHeader : String := include_str "../../c/json_parser.h"
def fullSourceLines : List String := fullSource.splitOn "\n"
def fullHeaderLines : List String := fullHeader.splitOn "\n"
def fullBodyLines : List String :=
  [ "#include \"json_parser.h\"",
    "static uint64_t scan_number(const uint8_t *data, uint64_t n, uint64_t i) {",
    "  while (i < n && 48 <= data[i] && data[i] <= 57) { i = i + 1; }",
    "  return i;",
    "}",
    "static uint64_t scan_token(const uint8_t *p, uint64_t i, uint64_t n) {",
    "  uint64_t r = 0;",
    "  if (i < n && p[i] == 91) { r = (i + 1) * 16; }",
    "  else if (i < n && p[i] == 93) { r = (i + 1) * 16 + 1; }",
    "  else if (i < n && p[i] == 123) { r = (i + 1) * 16 + 2; }",
    "  else if (i < n && p[i] == 125) { r = (i + 1) * 16 + 3; }",
    "  else if (i < n && p[i] == 44) { r = (i + 1) * 16 + 4; }",
    "  else if (i < n && p[i] == 58) { r = (i + 1) * 16 + 5; }",
    "  else if (i < n && p[i] == 34) {",
    "    r = scan_string(p, i, n);",
    "    if (r != 0) { r = r * 16 + 10; }",
    "  }",
    "  else if (i < n && (p[i] == 110 || p[i] == 116 || p[i] == 102)) {",
    "    r = literal(p, i, n);",
    "    if (r != 0 && (r == n || p[r] == 34 || p[r] == 44 || p[r] == 58 ||",
    "        p[r] == 91 || p[r] == 93 || p[r] == 123 || p[r] == 125 ||",
    "        p[r] == 32 || p[r] == 9 || p[r] == 10 || p[r] == 13)) {",
    "      r = r * 16 + 6 + (p[i] != 110) * (1 + (p[i] == 102));",
    "    } else { r = 0; }",
    "  }",
    "  else if (i < n && (p[i] == 45 || (48 <= p[i] && p[i] <= 57))) {",
    "    r = rfc_number(p, i, n);",
    "    if (r != 0) { r = r * 16 + 9; }",
    "  }",
    "  return r;",
    "}",
    "static uint64_t grammar_step(uint64_t st, uint64_t tag) {",
    "  uint64_t r = 0;",
    "  if (st == 0) {",
    "    if (6 <= tag && tag <= 10) { r = 1 + 4 * 1; }",
    "    else if (tag == 0) { r = 2 + 4 * 1 + 64 * 2; }",
    "    else if (tag == 2) { r = 2 + 4 * 1 + 64 * 5; }",
    "  } else if (st == 2) {",
    "    if (6 <= tag && tag <= 10) { r = 1 + 4 * 4; }",
    "    else if (tag == 0) { r = 2 + 4 * 4 + 64 * 2; }",
    "    else if (tag == 2) { r = 2 + 4 * 4 + 64 * 5; }",
    "    else if (tag == 1) { r = 3; }",
    "  } else if (st == 3) {",
    "    if (6 <= tag && tag <= 10) { r = 1 + 4 * 4; }",
    "    else if (tag == 0) { r = 2 + 4 * 4 + 64 * 2; }",
    "    else if (tag == 2) { r = 2 + 4 * 4 + 64 * 5; }",
    "  } else if (st == 4) {",
    "    if (tag == 4) { r = 1 + 4 * 3; }",
    "    else if (tag == 1) { r = 3; }",
    "  } else if (st == 5) {",
    "    if (tag == 10) { r = 1 + 4 * 7; }",
    "    else if (tag == 3) { r = 3; }",
    "  } else if (st == 6) {",
    "    if (tag == 10) { r = 1 + 4 * 7; }",
    "  } else if (st == 7) {",
    "    if (tag == 5) { r = 1 + 4 * 8; }",
    "  } else if (st == 8) {",
    "    if (6 <= tag && tag <= 10) { r = 1 + 4 * 9; }",
    "    else if (tag == 0) { r = 2 + 4 * 9 + 64 * 2; }",
    "    else if (tag == 2) { r = 2 + 4 * 9 + 64 * 5; }",
    "  } else if (st == 9) {",
    "    if (tag == 4) { r = 1 + 4 * 6; }",
    "    else if (tag == 3) { r = 3; }",
    "  }",
    "  return r;",
    "}",
    "static uint64_t json_lex(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {",
    "  uint64_t i = 0;",
    "  uint64_t k = 0;",
    "  uint64_t r = 0;",
    "  while (i < n) {",
    "    while (i < n && (data[i] == 32 || data[i] == 9 || data[i] == 10 || data[i] == 13)) { i = i + 1; }",
    "    if (i < n) {",
    "      r = scan_token(data, i, n);",
    "      if (r == 0) { return k * 16 + 1; }",
    "      if (k + 2 >= cap) { return k * 16 + 4; }",
    "      tape[2 + k] = r % 16 + i * 16 + (r / 16) * 17179869184;",
    "      k = k + 1;",
    "      i = r / 16;",
    "    }",
    "  }",
    "  return k * 16;",
    "}",
    "static uint64_t json_machine(const uint64_t *tape, uint64_t count) {",
    "  uint64_t k = 0;",
    "  uint64_t stk = 0;",
    "  uint64_t sp = 1;",
    "  uint64_t w = 0;",
    "  while (k < count) {",
    "    w = grammar_step(stk % 16, tape[2 + k] % 16);",
    "    if (w == 0) { return 1; }",
    "    if (w % 4 == 1) { stk = stk - stk % 16 + (w / 4) % 16; }",
    "    else if (w % 4 == 2) {",
    "      if (sp < 9) { stk = (stk - stk % 16 + (w / 4) % 16) * 16 + (w / 64) % 16; sp = sp + 1; }",
    "      else { return 3; }",
    "    } else { stk = stk / 16; sp = sp - 1; }",
    "    k = k + 1;",
    "  }",
    "  if (sp == 1 && stk % 16 == 1) { return 0; }",
    "  return 1;",
    "}",
    "uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {",
    "  uint64_t r = 0;",
    "  uint64_t s = 0;",
    "  r = json_lex(data, n, tape, cap);",
    "  s = r % 16;",
    "  if (s == 0) { s = json_machine(tape, r / 16); }",
    "  tape[0] = s;",
    "  tape[1] = s == 0 ? r / 16 : 0;",
    "  return s;",
    "}" ]

def fullHeaderPins : List String := parserHeaderPins

def fullEntryDefinition : String :=
  "uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {"
def fullEntryDeclaration : String :=
  "uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap);"

#guard fullBodyLines.all fullSourceLines.contains
#guard fullSourceLines.contains fullEntryDefinition
#guard fullHeaderPins.all fullHeaderLines.contains
#guard fullHeaderLines.contains fullEntryDeclaration

set_option maxRecDepth 100000 in
theorem fullBodyLines_nonempty :
    fullBodyLines.all (fun l => l.length != 0) = true := by
  decide

/-! ## The witness heap and its runs -/

/-- A witness heap: block 1 holds `bytes`, block 2 is a `8 * cap`-byte tape. -/
def fullWitnessMem (bytes : Json.Bytes) (cap : Nat) : Mem where
  blocks := fun x =>
    if x = 1 then
      some { size := bytes.length,
             data := fun j => if h : j < bytes.length then .byte (bytes[j]'h) else .undef,
             writable := fun _ => true }
    else if x = 2 then
      some { size := 8 * cap, data := fun _ => .byte 0, writable := fun _ => true }
    else none
  next := 3

/-- A witness call is admitted. -/
private theorem fullWitness_load_u8 {m : Mem} {b : Block} {o : Offset} {c : UInt8}
    (h : m.cell? b o = some (.byte c)) :
    m.load .u8 b o = .ok (.int (c.toNat : Int)) := by
  have hlt256 : (c.toNat : Int) < 256 := Int.ofNat_lt.mpr c.toNat_lt
  have hmod : (c.toNat : Int) % 256 = (c.toNat : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt256
  unfold Mem.cell? at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some blk =>
    by_cases hosz : o < blk.size
    · have hdata : blk.data o = .byte c := by simpa [hb, hosz] using h
      have hnot : ¬ blk.size < o + 1 := Nat.not_lt.mpr (Nat.succ_le_of_lt hosz)
      simp [Mem.load, hb, hnot, Nat.mod_one, hdata, Chunk.size, Chunk.signed, Chunk.decode,
        Chunk.decodeBytes, Chunk.interpret, Val.normalize]
      exact hmod
    · simp [hb, hosz] at h

theorem fullWitnessPre (bytes : Json.Bytes) (cap : Nat)
    (h30 : bytes.length < 2 ^ 30) (h2 : 2 ≤ cap) (hcap : cap < 2 ^ 64) :
    jsonFullPre [.ptr 1 0, .int (bytes.length : Int), .ptr 2 0, .int (cap : Int)]
      (fullWitnessMem bytes cap) := by
  have hblk1 : (fullWitnessMem bytes cap).blocks 1 =
      some { size := bytes.length,
             data := fun j => if h : j < bytes.length then .byte (bytes[j]'h) else .undef,
             writable := fun _ => true } := by
    simp [fullWitnessMem]
  have hblk2 : (fullWitnessMem bytes cap).blocks 2 =
      some { size := 8 * cap, data := fun _ => .byte 0, writable := fun _ => true } := by
    simp [fullWitnessMem]
  refine ⟨1, 2, 0, 0, bytes.length, cap, rfl, h2, hcap, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
    · have h : 0 + 8 ≤ 8 * cap := by omega
      simp [Mem.inBounds, hblk2, h]
    · simp [Mem.writable, hblk2, Alloc.canWrite, List.all_eq_true]
    · have h : 0 + 8 + 8 ≤ 8 * cap := by omega
      simp [Mem.inBounds, hblk2, h]
    · simp [Mem.writable, hblk2, Alloc.canWrite, List.all_eq_true]
    · intro _
      exact ⟨by
                have h : 0 + 16 + 8 ≤ 8 * cap := by omega
                simp [Mem.inBounds, hblk2, h],
             by simp [Mem.writable, hblk2, Alloc.canWrite, List.all_eq_true]⟩
  · intro w hw2 hwcap
    have hw : w + 1 ≤ cap := by omega
    have hmul : 8 * w + 8 ≤ 8 * cap := by
      have := Nat.mul_le_mul_left 8 hw
      simpa [Nat.mul_add, Nat.mul_one] using this
    have h : 0 + 8 * w + 8 ≤ 8 * cap := by simpa using hmul
    refine ⟨?_, ?_⟩
    · show (fullWitnessMem bytes cap).inBounds 2 (0 + 8 * w) 8 = true
      unfold Mem.inBounds
      rw [hblk2]
      show decide (0 + 8 * w + 8 ≤ 8 * cap) = true
      rw [decide_eq_true_eq]
      exact h
    · simp [Mem.writable, hblk2, Alloc.canWrite, List.all_eq_true]
  · refine ⟨h30, ?_, ?_⟩
    · show (fullWitnessMem bytes cap).inBounds 1 0 bytes.length = true
      unfold Mem.inBounds
      rw [hblk1]
      show decide (0 + bytes.length ≤ bytes.length) = true
      rw [decide_eq_true_eq]
      omega
    · intro k hk
      have hcell : (fullWitnessMem bytes cap).cell? 1 (0 + k) =
          some (.byte (bytes[0 + k]'(by omega))) := by
        simp [Mem.cell?, hblk1, hk]
      exact ⟨_, fullWitness_load_u8 hcell⟩
  · exact Or.inl (by decide)

/-- Two byte lists with the same length that both read back from the witness
heap are equal. -/
theorem fullWitness_bytes_eq {bytes : Json.Bytes} {cap : Nat} {bs : Json.Bytes}
    (hlen : bs.length = bytes.length)
    (h : (Assertion.bytes 1 0 bs).holds (fullWitnessMem bytes cap)) :
    bs = bytes := by
  refine List.ext_getElem (l₁ := bs) (l₂ := bytes) hlen ?_
  intro i hiB hiY
  have hc := h i (by rw [hlen]; exact hiY)
  have hcell : (fullWitnessMem bytes cap).cell? 1 (0 + i) = some (.byte (bytes[i]'hiY)) := by
    simp [fullWitnessMem, Mem.cell?, hiY, Nat.zero_add]
  rw [hcell] at hc
  exact (MemVal.byte.inj (Option.some.inj hc)).symm

private theorem jsonTokenize_null_four :
    tokenize [0x6E, 0x75, 0x6C, 0x6C] = some [⟨.null, 0, 4⟩] := by
  have h0 : tokenizeFrom [0x6E, 0x75, 0x6C, 0x6C] 0 =
      (tokenizeFrom [0x6E, 0x75, 0x6C, 0x6C] 4).map
        (fun rest => ⟨.null, 0, 4⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x6E, 0x75, 0x6C, 0x6C]) (i := 0) (tk := ⟨.null, 0, 4⟩)
      (by decide) (by decide)
  have h4 : tokenizeFrom [0x6E, 0x75, 0x6C, 0x6C] 4 = some [] :=
    tokenizeFrom_end [0x6E, 0x75, 0x6C, 0x6C] (i := 4) (by decide)
  rw [tokenize, h0, h4]
  rfl

private theorem jsonTokenize_array_three :
    tokenize [0x5B, 0x31, 0x5D] =
      some [⟨.openBracket, 0, 1⟩, ⟨.number, 1, 2⟩, ⟨.closeBracket, 2, 3⟩] := by
  have h0 : tokenizeFrom [0x5B, 0x31, 0x5D] 0 =
      (tokenizeFrom [0x5B, 0x31, 0x5D] 1).map
        (fun rest => ⟨.openBracket, 0, 1⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x31, 0x5D]) (i := 0) (tk := ⟨.openBracket, 0, 1⟩)
      (by decide) (by decide)
  have h1 : tokenizeFrom [0x5B, 0x31, 0x5D] 1 =
      (tokenizeFrom [0x5B, 0x31, 0x5D] 2).map
        (fun rest => ⟨.number, 1, 2⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x31, 0x5D]) (i := 1) (tk := ⟨.number, 1, 2⟩)
      (by decide) (by decide)
  have h2 : tokenizeFrom [0x5B, 0x31, 0x5D] 2 =
      (tokenizeFrom [0x5B, 0x31, 0x5D] 3).map
        (fun rest => ⟨.closeBracket, 2, 3⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x31, 0x5D]) (i := 2) (tk := ⟨.closeBracket, 2, 3⟩)
      (by decide) (by decide)
  have h3 : tokenizeFrom [0x5B, 0x31, 0x5D] 3 = some [] :=
    tokenizeFrom_end [0x5B, 0x31, 0x5D] (i := 3) (by decide)
  rw [tokenize, h0, h1, h2, h3]
  rfl

private theorem jsonTokenize_spaced_two :
    tokenize [0x31, 0x20, 0x32] =
      some [⟨.number, 0, 1⟩, ⟨.number, 2, 3⟩] := by
  have h0 : tokenizeFrom [0x31, 0x20, 0x32] 0 =
      (tokenizeFrom [0x31, 0x20, 0x32] 1).map
        (fun rest => ⟨.number, 0, 1⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x31, 0x20, 0x32]) (i := 0) (tk := ⟨.number, 0, 1⟩)
      (by decide) (by decide)
  have h1 : tokenizeFrom [0x31, 0x20, 0x32] 1 =
      (tokenizeFrom [0x31, 0x20, 0x32] 3).map
        (fun rest => ⟨.number, 2, 3⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x31, 0x20, 0x32]) (i := 1) (tk := ⟨.number, 2, 3⟩)
      (by decide) (by decide)
  have h3 : tokenizeFrom [0x31, 0x20, 0x32] 3 = some [] :=
    tokenizeFrom_end [0x31, 0x20, 0x32] (i := 3) (by decide)
  rw [tokenize, h0, h1, h3]
  rfl

private theorem jsonTokenize_array_nine :
    Walk.tokenize [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] =
      some [⟨.openBracket, 0, 1⟩, ⟨.number, 1, 2⟩, ⟨.comma, 2, 3⟩, ⟨.number, 3, 4⟩, ⟨.comma, 4, 5⟩, ⟨.number, 5, 8⟩, ⟨.closeBracket, 8, 9⟩] := by
  have h0 : tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 0 =
      (tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 1).map
        (fun rest => ⟨.openBracket, 0, 1⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D]) (i := 0) (tk := ⟨.openBracket, 0, 1⟩)
      (by decide) (by decide)
  have h1 : tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 1 =
      (tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 2).map
        (fun rest => ⟨.number, 1, 2⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D]) (i := 1) (tk := ⟨.number, 1, 2⟩)
      (by decide) (by decide)
  have h2 : tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 2 =
      (tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 3).map
        (fun rest => ⟨.comma, 2, 3⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D]) (i := 2) (tk := ⟨.comma, 2, 3⟩)
      (by decide) (by decide)
  have h3 : tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 3 =
      (tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 4).map
        (fun rest => ⟨.number, 3, 4⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D]) (i := 3) (tk := ⟨.number, 3, 4⟩)
      (by decide) (by decide)
  have h4 : tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 4 =
      (tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 5).map
        (fun rest => ⟨.comma, 4, 5⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D]) (i := 4) (tk := ⟨.comma, 4, 5⟩)
      (by decide) (by decide)
  have h5 : tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 5 =
      (tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 8).map
        (fun rest => ⟨.number, 5, 8⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D]) (i := 5) (tk := ⟨.number, 5, 8⟩)
      (by decide) (by decide)
  have h6 : tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 8 =
      (tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 9).map
        (fun rest => ⟨.closeBracket, 8, 9⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D]) (i := 8) (tk := ⟨.closeBracket, 8, 9⟩)
      (by decide) (by decide)
  have h7 : tokenizeFrom [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 9 = some [] :=
    tokenizeFrom_end [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] (i := 9) (by decide)
  rw [Walk.tokenize, h0, h1, h2, h3, h4, h5, h6, h7]
  rfl

private theorem jsonTokenize_longNumber :
    Walk.tokenize [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31] =
      some [⟨.number, 0, 21⟩] := by
  have h0 : tokenizeFrom [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31] 0 =
      (tokenizeFrom [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31] 21).map
        (fun rest => ⟨.number, 0, 21⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31]) (i := 0) (tk := ⟨.number, 0, 21⟩)
      (by decide) (by decide)
  have h1 : tokenizeFrom [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31] 21 = some [] :=
    tokenizeFrom_end [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31] (i := 21) (by decide)
  rw [Walk.tokenize, h0, h1]
  rfl

private theorem jsonTokenize_depth19 :
    Walk.tokenize [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] =
      some [⟨.openBracket, 0, 1⟩, ⟨.openBracket, 1, 2⟩, ⟨.openBracket, 2, 3⟩, ⟨.openBracket, 3, 4⟩, ⟨.openBracket, 4, 5⟩, ⟨.openBracket, 5, 6⟩, ⟨.openBracket, 6, 7⟩, ⟨.openBracket, 7, 8⟩, ⟨.openBracket, 8, 9⟩, ⟨.number, 9, 10⟩, ⟨.closeBracket, 10, 11⟩, ⟨.closeBracket, 11, 12⟩, ⟨.closeBracket, 12, 13⟩, ⟨.closeBracket, 13, 14⟩, ⟨.closeBracket, 14, 15⟩, ⟨.closeBracket, 15, 16⟩, ⟨.closeBracket, 16, 17⟩, ⟨.closeBracket, 17, 18⟩, ⟨.closeBracket, 18, 19⟩] := by
  have h0 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 0 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 1).map
        (fun rest => ⟨.openBracket, 0, 1⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 0) (tk := ⟨.openBracket, 0, 1⟩)
      (by decide) (by decide)
  have h1 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 1 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 2).map
        (fun rest => ⟨.openBracket, 1, 2⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 1) (tk := ⟨.openBracket, 1, 2⟩)
      (by decide) (by decide)
  have h2 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 2 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 3).map
        (fun rest => ⟨.openBracket, 2, 3⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 2) (tk := ⟨.openBracket, 2, 3⟩)
      (by decide) (by decide)
  have h3 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 3 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 4).map
        (fun rest => ⟨.openBracket, 3, 4⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 3) (tk := ⟨.openBracket, 3, 4⟩)
      (by decide) (by decide)
  have h4 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 4 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 5).map
        (fun rest => ⟨.openBracket, 4, 5⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 4) (tk := ⟨.openBracket, 4, 5⟩)
      (by decide) (by decide)
  have h5 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 5 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 6).map
        (fun rest => ⟨.openBracket, 5, 6⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 5) (tk := ⟨.openBracket, 5, 6⟩)
      (by decide) (by decide)
  have h6 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 6 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 7).map
        (fun rest => ⟨.openBracket, 6, 7⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 6) (tk := ⟨.openBracket, 6, 7⟩)
      (by decide) (by decide)
  have h7 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 7 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 8).map
        (fun rest => ⟨.openBracket, 7, 8⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 7) (tk := ⟨.openBracket, 7, 8⟩)
      (by decide) (by decide)
  have h8 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 8 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 9).map
        (fun rest => ⟨.openBracket, 8, 9⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 8) (tk := ⟨.openBracket, 8, 9⟩)
      (by decide) (by decide)
  have h9 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 9 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 10).map
        (fun rest => ⟨.number, 9, 10⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 9) (tk := ⟨.number, 9, 10⟩)
      (by decide) (by decide)
  have h10 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 10 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 11).map
        (fun rest => ⟨.closeBracket, 10, 11⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 10) (tk := ⟨.closeBracket, 10, 11⟩)
      (by decide) (by decide)
  have h11 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 11 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 12).map
        (fun rest => ⟨.closeBracket, 11, 12⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 11) (tk := ⟨.closeBracket, 11, 12⟩)
      (by decide) (by decide)
  have h12 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 12 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 13).map
        (fun rest => ⟨.closeBracket, 12, 13⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 12) (tk := ⟨.closeBracket, 12, 13⟩)
      (by decide) (by decide)
  have h13 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 13 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 14).map
        (fun rest => ⟨.closeBracket, 13, 14⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 13) (tk := ⟨.closeBracket, 13, 14⟩)
      (by decide) (by decide)
  have h14 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 14 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 15).map
        (fun rest => ⟨.closeBracket, 14, 15⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 14) (tk := ⟨.closeBracket, 14, 15⟩)
      (by decide) (by decide)
  have h15 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 15 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 16).map
        (fun rest => ⟨.closeBracket, 15, 16⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 15) (tk := ⟨.closeBracket, 15, 16⟩)
      (by decide) (by decide)
  have h16 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 16 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 17).map
        (fun rest => ⟨.closeBracket, 16, 17⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 16) (tk := ⟨.closeBracket, 16, 17⟩)
      (by decide) (by decide)
  have h17 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 17 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 18).map
        (fun rest => ⟨.closeBracket, 17, 18⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 17) (tk := ⟨.closeBracket, 17, 18⟩)
      (by decide) (by decide)
  have h18 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 18 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 19).map
        (fun rest => ⟨.closeBracket, 18, 19⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]) (i := 18) (tk := ⟨.closeBracket, 18, 19⟩)
      (by decide) (by decide)
  have h19 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 19 = some [] :=
    tokenizeFrom_end [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] (i := 19) (by decide)
  rw [Walk.tokenize, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
  rfl

private theorem jsonTokenize_noDoc :
    Walk.tokenize [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] =
      some [⟨.openBracket, 0, 1⟩, ⟨.openBracket, 1, 2⟩, ⟨.openBracket, 2, 3⟩, ⟨.openBracket, 3, 4⟩, ⟨.openBracket, 4, 5⟩, ⟨.openBracket, 5, 6⟩, ⟨.openBracket, 6, 7⟩, ⟨.openBracket, 7, 8⟩, ⟨.openBracket, 8, 9⟩, ⟨.number, 9, 10⟩, ⟨.closeBracket, 10, 11⟩, ⟨.closeBracket, 11, 12⟩, ⟨.closeBracket, 12, 13⟩, ⟨.closeBracket, 13, 14⟩, ⟨.closeBracket, 14, 15⟩, ⟨.closeBracket, 15, 16⟩, ⟨.closeBracket, 16, 17⟩, ⟨.closeBracket, 17, 18⟩, ⟨.closeBracket, 18, 19⟩, ⟨.number, 20, 21⟩] := by
  have h0 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 0 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 1).map
        (fun rest => ⟨.openBracket, 0, 1⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 0) (tk := ⟨.openBracket, 0, 1⟩)
      (by decide) (by decide)
  have h1 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 1 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 2).map
        (fun rest => ⟨.openBracket, 1, 2⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 1) (tk := ⟨.openBracket, 1, 2⟩)
      (by decide) (by decide)
  have h2 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 2 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 3).map
        (fun rest => ⟨.openBracket, 2, 3⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 2) (tk := ⟨.openBracket, 2, 3⟩)
      (by decide) (by decide)
  have h3 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 3 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 4).map
        (fun rest => ⟨.openBracket, 3, 4⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 3) (tk := ⟨.openBracket, 3, 4⟩)
      (by decide) (by decide)
  have h4 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 4 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 5).map
        (fun rest => ⟨.openBracket, 4, 5⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 4) (tk := ⟨.openBracket, 4, 5⟩)
      (by decide) (by decide)
  have h5 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 5 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 6).map
        (fun rest => ⟨.openBracket, 5, 6⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 5) (tk := ⟨.openBracket, 5, 6⟩)
      (by decide) (by decide)
  have h6 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 6 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 7).map
        (fun rest => ⟨.openBracket, 6, 7⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 6) (tk := ⟨.openBracket, 6, 7⟩)
      (by decide) (by decide)
  have h7 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 7 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 8).map
        (fun rest => ⟨.openBracket, 7, 8⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 7) (tk := ⟨.openBracket, 7, 8⟩)
      (by decide) (by decide)
  have h8 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 8 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 9).map
        (fun rest => ⟨.openBracket, 8, 9⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 8) (tk := ⟨.openBracket, 8, 9⟩)
      (by decide) (by decide)
  have h9 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 9 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 10).map
        (fun rest => ⟨.number, 9, 10⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 9) (tk := ⟨.number, 9, 10⟩)
      (by decide) (by decide)
  have h10 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 10 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 11).map
        (fun rest => ⟨.closeBracket, 10, 11⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 10) (tk := ⟨.closeBracket, 10, 11⟩)
      (by decide) (by decide)
  have h11 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 11 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 12).map
        (fun rest => ⟨.closeBracket, 11, 12⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 11) (tk := ⟨.closeBracket, 11, 12⟩)
      (by decide) (by decide)
  have h12 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 12 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 13).map
        (fun rest => ⟨.closeBracket, 12, 13⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 12) (tk := ⟨.closeBracket, 12, 13⟩)
      (by decide) (by decide)
  have h13 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 13 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 14).map
        (fun rest => ⟨.closeBracket, 13, 14⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 13) (tk := ⟨.closeBracket, 13, 14⟩)
      (by decide) (by decide)
  have h14 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 14 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 15).map
        (fun rest => ⟨.closeBracket, 14, 15⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 14) (tk := ⟨.closeBracket, 14, 15⟩)
      (by decide) (by decide)
  have h15 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 15 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 16).map
        (fun rest => ⟨.closeBracket, 15, 16⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 15) (tk := ⟨.closeBracket, 15, 16⟩)
      (by decide) (by decide)
  have h16 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 16 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 17).map
        (fun rest => ⟨.closeBracket, 16, 17⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 16) (tk := ⟨.closeBracket, 16, 17⟩)
      (by decide) (by decide)
  have h17 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 17 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 18).map
        (fun rest => ⟨.closeBracket, 17, 18⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 17) (tk := ⟨.closeBracket, 17, 18⟩)
      (by decide) (by decide)
  have h18 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 18 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 19).map
        (fun rest => ⟨.closeBracket, 18, 19⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 18) (tk := ⟨.closeBracket, 18, 19⟩)
      (by decide) (by decide)
  have h19 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 19 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 21).map
        (fun rest => ⟨.number, 20, 21⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) (i := 19) (tk := ⟨.number, 20, 21⟩)
      (by decide) (by decide)
  have h20 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 21 = some [] :=
    tokenizeFrom_end [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] (i := 21) (by decide)
  rw [Walk.tokenize, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
  rfl

private theorem jsonTokenize_nineOpens :
    Walk.tokenize [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] =
      some [⟨.openBracket, 0, 1⟩, ⟨.openBracket, 1, 2⟩, ⟨.openBracket, 2, 3⟩, ⟨.openBracket, 3, 4⟩, ⟨.openBracket, 4, 5⟩, ⟨.openBracket, 5, 6⟩, ⟨.openBracket, 6, 7⟩, ⟨.openBracket, 7, 8⟩, ⟨.openBracket, 8, 9⟩] := by
  have h0 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 0 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 1).map
        (fun rest => ⟨.openBracket, 0, 1⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B]) (i := 0) (tk := ⟨.openBracket, 0, 1⟩)
      (by decide) (by decide)
  have h1 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 1 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 2).map
        (fun rest => ⟨.openBracket, 1, 2⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B]) (i := 1) (tk := ⟨.openBracket, 1, 2⟩)
      (by decide) (by decide)
  have h2 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 2 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 3).map
        (fun rest => ⟨.openBracket, 2, 3⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B]) (i := 2) (tk := ⟨.openBracket, 2, 3⟩)
      (by decide) (by decide)
  have h3 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 3 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 4).map
        (fun rest => ⟨.openBracket, 3, 4⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B]) (i := 3) (tk := ⟨.openBracket, 3, 4⟩)
      (by decide) (by decide)
  have h4 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 4 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 5).map
        (fun rest => ⟨.openBracket, 4, 5⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B]) (i := 4) (tk := ⟨.openBracket, 4, 5⟩)
      (by decide) (by decide)
  have h5 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 5 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 6).map
        (fun rest => ⟨.openBracket, 5, 6⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B]) (i := 5) (tk := ⟨.openBracket, 5, 6⟩)
      (by decide) (by decide)
  have h6 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 6 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 7).map
        (fun rest => ⟨.openBracket, 6, 7⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B]) (i := 6) (tk := ⟨.openBracket, 6, 7⟩)
      (by decide) (by decide)
  have h7 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 7 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 8).map
        (fun rest => ⟨.openBracket, 7, 8⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B]) (i := 7) (tk := ⟨.openBracket, 7, 8⟩)
      (by decide) (by decide)
  have h8 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 8 =
      (tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 9).map
        (fun rest => ⟨.openBracket, 8, 9⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B]) (i := 8) (tk := ⟨.openBracket, 8, 9⟩)
      (by decide) (by decide)
  have h9 : tokenizeFrom [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 9 = some [] :=
    tokenizeFrom_end [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] (i := 9) (by decide)
  rw [Walk.tokenize, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  rfl

/-! ## Reference statuses at the new witnesses -/

theorem refStatus_null_four : refStatus [0x6E, 0x75, 0x6C, 0x6C] 3 = .ok := by
  unfold refStatus
  rw [if_neg (by decide), if_neg (by decide)]
  rw [if_neg (by rw [jsonTokenize_null_four]; simp)]
  decide

theorem refStatus_array_three : refStatus [0x5B, 0x31, 0x5D] 5 = .ok := by
  unfold refStatus
  rw [if_neg (by decide), if_neg (by decide)]
  rw [if_neg (by rw [jsonTokenize_array_three]; simp)]
  decide

theorem refStatus_spaced_two : refStatus [0x31, 0x20, 0x32] 5 = .invalid := by
  unfold refStatus
  rw [if_neg (by decide), if_neg (by decide)]
  rw [if_neg (by rw [jsonTokenize_spaced_two]; simp)]
  decide

theorem refStatus_array_capacity : refStatus [0x5B, 0x31, 0x5D] 3 = .outOfCapacity := by
  decide

theorem refStatus_array_nine :
    refStatus [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 9 = .ok := by
  unfold refStatus
  rw [if_neg (by decide), if_neg (by decide)]
  rw [if_neg (by rw [jsonTokenize_array_nine]; simp)]
  decide

theorem refStatus_longNumber :
    refStatus [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31] 3 = .ok := by
  unfold refStatus
  rw [if_neg (by decide), if_neg (by decide)]
  rw [if_neg (by rw [jsonTokenize_longNumber]; simp)]
  decide

theorem refStatus_nineOpens :
    refStatus [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 11 = .depthExceeded := by
  refine (refStatus_depthExceeded_iff [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B] 11).2
    ⟨by decide, by decide, ?_, by decide⟩
  intro h
  rw [jsonTokenize_nineOpens] at h
  simp at h

theorem refStatus_tooDeep :
    refStatus [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 21 = .depthExceeded := by
  refine (refStatus_depthExceeded_iff [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 21).2
    ⟨by decide, by decide, ?_, by decide⟩
  intro h
  rw [jsonTokenize_depth19] at h
  simp at h

/-! ## Witness runs -/

theorem jsonFullWitness_null :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (4 : Int), .ptr 2 0, .int (3 : Int)]
        (fullWitnessMem [0x6E, 0x75, 0x6C, 0x6C] 3))
        (.ret (.int 0) m') ∧
      m'.load .u64 2 0 = .ok (.int 0) ∧ m'.load .u64 2 8 = .ok (.int 1) ∧
      m'.load .u64 2 16 = .ok (.int (encodeRecord .null 0 4 : Int)) ∧
      refStatus [0x6E, 0x75, 0x6C, 0x6C] 3 = .ok := by
  obtain ⟨v, m', hhalts, hpost⟩ := jsonFull_totalCorrect _ _
    (fullWitnessPre [0x6E, 0x75, 0x6C, 0x6C] 3 (by decide) (by decide) (by decide))
  obtain ⟨db, tb, do', to', n, cap, bs, hargs, hbslen, hb30, hbytes, hv, htwo, hrec,
    hframe, hokimp⟩ := hpost
  cases hargs
  have hbs : bs = [0x6E, 0x75, 0x6C, 0x6C] :=
    fullWitness_bytes_eq (by simpa using hbslen) hbytes
  subst hbs
  have hst : refStatus [0x6E, 0x75, 0x6C, 0x6C] 3 = .ok := refStatus_null_four
  have hv0 : v = .int 0 := by rw [hv, hst]; rfl
  obtain ⟨hcount, -, -⟩ := hokimp hst
  have hlex : refLex [0x6E, 0x75, 0x6C, 0x6C] = [⟨.null, 0, 4⟩] :=
    refLex_eq_of_tokenize jsonTokenize_null_four
  rw [hcount, List.take_length, hlex] at hrec
  refine ⟨m', ?_, ?_, ?_, ?_, hst⟩
  · rw [hv0] at hhalts; exact hhalts
  · simpa [hst, tapeWords, Json.Abi.statusWord, Json.Abi.statusCode] using htwo.1
  · have hcnt : tapeCountWord [0x6E, 0x75, 0x6C, 0x6C] 3 = 1 := by
      unfold tapeCountWord refLexCount
      rw [if_pos hst, hlex]
      decide
    simpa [hst, tapeWords, Json.Abi.statusWord, Json.Abi.statusCode, hcnt] using htwo.2
  · simpa using hrec 0 ⟨.null, 0, 4⟩ (by decide)

theorem jsonFullWitness_array :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (3 : Int), .ptr 2 0, .int (5 : Int)]
        (fullWitnessMem [0x5B, 0x31, 0x5D] 5))
        (.ret (.int 0) m') ∧
      m'.load .u64 2 16 = .ok (.int (encodeRecord .openBracket 0 1 : Int)) ∧
      m'.load .u64 2 24 = .ok (.int (encodeRecord .number 1 2 : Int)) ∧
      m'.load .u64 2 32 = .ok (.int (encodeRecord .closeBracket 2 3 : Int)) ∧
      refStatus [0x5B, 0x31, 0x5D] 5 = .ok := by
  obtain ⟨v, m', hhalts, hpost⟩ := jsonFull_totalCorrect _ _
    (fullWitnessPre [0x5B, 0x31, 0x5D] 5 (by decide) (by decide) (by decide))
  obtain ⟨db, tb, do', to', n, cap, bs, hargs, hbslen, hb30, hbytes, hv, htwo, hrec,
    hframe, hokimp⟩ := hpost
  cases hargs
  have hbs : bs = [0x5B, 0x31, 0x5D] :=
    fullWitness_bytes_eq (by simpa using hbslen) hbytes
  subst hbs
  have hst : refStatus [0x5B, 0x31, 0x5D] 5 = .ok := refStatus_array_three
  have hv0 : v = .int 0 := by rw [hv, hst]; rfl
  obtain ⟨hcount, -, -⟩ := hokimp hst
  have hlex : refLex [0x5B, 0x31, 0x5D] =
      [⟨.openBracket, 0, 1⟩, ⟨.number, 1, 2⟩, ⟨.closeBracket, 2, 3⟩] :=
    refLex_eq_of_tokenize jsonTokenize_array_three
  rw [hcount, List.take_length, hlex] at hrec
  refine ⟨m', ?_, ?_, ?_, ?_, hst⟩
  · rw [hv0] at hhalts; exact hhalts
  · simpa using hrec 0 ⟨.openBracket, 0, 1⟩ (by decide)
  · simpa using hrec 1 ⟨.number, 1, 2⟩ (by decide)
  · simpa using hrec 2 ⟨.closeBracket, 2, 3⟩ (by decide)

theorem jsonFullWitness_trailing :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (3 : Int), .ptr 2 0, .int (5 : Int)]
        (fullWitnessMem [0x31, 0x20, 0x32] 5))
        (.ret (.int 1) m') ∧
      m'.load .u64 2 0 = .ok (.int 1) ∧ m'.load .u64 2 8 = .ok (.int 0) ∧
      refStatus [0x31, 0x20, 0x32] 5 = .invalid := by
  obtain ⟨v, m', hhalts, hpost⟩ := jsonFull_totalCorrect _ _
    (fullWitnessPre [0x31, 0x20, 0x32] 5 (by decide) (by decide) (by decide))
  obtain ⟨db, tb, do', to', n, cap, bs, hargs, hbslen, hb30, hbytes, hv, htwo, hrec,
    hframe, hokimp⟩ := hpost
  cases hargs
  have hbs : bs = [0x31, 0x20, 0x32] :=
    fullWitness_bytes_eq (by simpa using hbslen) hbytes
  subst hbs
  have hst : refStatus [0x31, 0x20, 0x32] 5 = .invalid := refStatus_spaced_two
  have hv0 : v = .int 1 := by rw [hv, hst]; rfl
  refine ⟨m', ?_, ?_, ?_, hst⟩
  · rw [hv0] at hhalts; exact hhalts
  · simpa [hst, tapeWords, Json.Abi.statusWord, Json.Abi.statusCode] using htwo.1
  · simpa [hst, tapeWords, tapeCountWord, Json.Abi.statusWord, Json.Abi.statusCode] using htwo.2

theorem jsonFullWitness_capacity :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (3 : Int), .ptr 2 0, .int (3 : Int)]
        (fullWitnessMem [0x5B, 0x31, 0x5D] 3))
        (.ret (.int 4) m') ∧
      m'.load .u64 2 0 = .ok (.int 4) ∧ m'.load .u64 2 8 = .ok (.int 0) ∧
      refStatus [0x5B, 0x31, 0x5D] 3 = .outOfCapacity := by
  obtain ⟨v, m', hhalts, hpost⟩ := jsonFull_totalCorrect _ _
    (fullWitnessPre [0x5B, 0x31, 0x5D] 3 (by decide) (by decide) (by decide))
  obtain ⟨db, tb, do', to', n, cap, bs, hargs, hbslen, hb30, hbytes, hv, htwo, hrec,
    hframe, hokimp⟩ := hpost
  cases hargs
  have hbs : bs = [0x5B, 0x31, 0x5D] :=
    fullWitness_bytes_eq (by simpa using hbslen) hbytes
  subst hbs
  have hst : refStatus [0x5B, 0x31, 0x5D] 3 = .outOfCapacity := refStatus_array_capacity
  have hv0 : v = .int 4 := by rw [hv, hst]; rfl
  refine ⟨m', ?_, ?_, ?_, hst⟩
  · rw [hv0] at hhalts; exact hhalts
  · simpa [hst, tapeWords, Json.Abi.statusWord, Json.Abi.statusCode] using htwo.1
  · simpa [hst, tapeWords, tapeCountWord, Json.Abi.statusWord, Json.Abi.statusCode] using htwo.2

/-- A valid nine-byte document is accepted, and its status word is `0`. -/
theorem jsonFullWitness_array_nine :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (9 : Int), .ptr 2 0, .int (9 : Int)]
        (fullWitnessMem [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 9))
        (.ret (.int 0) m') ∧
      m'.load .u64 2 0 = .ok (.int 0) := by
  obtain ⟨v, m', hhalts, hpost⟩ := jsonFull_totalCorrect _ _
    (fullWitnessPre [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 9 (by decide) (by decide) (by decide))
  obtain ⟨db, tb, do', to', n, cap, bs, hargs, hbslen, hb30, hbytes, hv, htwo, hrec,
    hframe, hokimp⟩ := hpost
  cases hargs
  have hbs : bs = [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] :=
    fullWitness_bytes_eq (by simpa using hbslen) hbytes
  subst hbs
  have hst : refStatus [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x34, 0x35, 0x5D] 9 = .ok := refStatus_array_nine
  have hv0 : v = .int 0 := by rw [hv, hst]; rfl
  refine ⟨m', ?_, ?_⟩
  · rw [hv0] at hhalts; exact hhalts
  · simpa [hst, Json.Abi.statusWord, Json.Abi.statusCode] using htwo.1

/-- A valid twenty-one-digit numeral is accepted and its record word is
`⟨.number, 0, 21⟩`. -/
theorem jsonFullWitness_longNumber :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (21 : Int), .ptr 2 0, .int (3 : Int)]
        (fullWitnessMem [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31] 3))
        (.ret (.int 0) m') ∧
      m'.load .u64 2 16 = .ok (.int (encodeRecord .number 0 21 : Int)) := by
  obtain ⟨v, m', hhalts, hpost⟩ := jsonFull_totalCorrect _ _
    (fullWitnessPre [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31] 3 (by decide) (by decide) (by decide))
  obtain ⟨db, tb, do', to', n, cap, bs, hargs, hbslen, hb30, hbytes, hv, htwo, hrec,
    hframe, hokimp⟩ := hpost
  cases hargs
  have hbs : bs = [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31] :=
    fullWitness_bytes_eq (by simpa using hbslen) hbytes
  subst hbs
  have hst : refStatus [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31] 3 = .ok := refStatus_longNumber
  have hv0 : v = .int 0 := by rw [hv, hst]; rfl
  obtain ⟨hcount, -, -⟩ := hokimp hst
  have hlex : refLex [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31] = [⟨.number, 0, 21⟩] :=
    refLex_eq_of_tokenize jsonTokenize_longNumber
  rw [hcount, List.take_length, hlex] at hrec
  refine ⟨m', ?_, ?_⟩
  · rw [hv0] at hhalts; exact hhalts
  · simpa using hrec 0 ⟨.number, 0, 21⟩ (by decide)

/-- The canonical prefix of the twenty-one-byte numeral is the single number
token spanning bytes 0 through 21. -/
theorem refLex_longNumber :
    refLex [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31,
      0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31] =
      [⟨.number, 0, 21⟩] :=
  refLex_eq_of_tokenize jsonTokenize_longNumber

/-- A valid document nested nine deep reports the depth limit. -/
theorem jsonFullWitness_tooDeep :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (19 : Int), .ptr 2 0, .int (21 : Int)]
        (fullWitnessMem [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 21))
        (.ret (.int 3) m') := by
  obtain ⟨v, m', hhalts, hpost⟩ := jsonFull_totalCorrect _ _
    (fullWitnessPre [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 21 (by decide) (by decide) (by decide))
  obtain ⟨db, tb, do', to', n, cap, bs, hargs, hbslen, hb30, hbytes, hv, htwo, hrec,
    hframe, hokimp⟩ := hpost
  cases hargs
  have hbs : bs = [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] :=
    fullWitness_bytes_eq (by simpa using hbslen) hbytes
  subst hbs
  have hst : refStatus [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 21 = .depthExceeded := refStatus_tooDeep
  have hv0 : v = .int 3 := by rw [hv, hst]; rfl
  refine ⟨m', ?_⟩
  rw [hv0] at hhalts
  exact hhalts

/-- The depth limit is a limit outcome with no validity claim: the deep prefix
is refused at the ninth push, and no value derivation exists for the tape. -/
theorem refStatus_depthExceeded_no_document :
    refStatus [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 23 = .depthExceeded ∧
      ¬ ∃ v : JValue, JV [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] (refLex [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) [] v := by
  have hstat : refStatus [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 23 = .depthExceeded := by
    refine (refStatus_depthExceeded_iff [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31] 23).2
      ⟨by decide, by decide, ?_, by decide⟩
    intro h
    rw [jsonTokenize_noDoc] at h
    simp at h
  refine ⟨hstat, ?_⟩
  rintro ⟨v, hjv⟩
  have hV : StructValid (tapeKinds (refLex [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31])) := by
    have := (JV_to_V_bodies (bs := [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31])).1 (refLex [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]) [] v hjv
    simpa [StructValid, tapeKinds] using this
  have hinf := (driveInf_accept_iff (tapeKinds (refLex [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31]))).2 hV
  have hnone : driveInf [.docValue] (tapeKinds (refLex [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x20, 0x31])) = none := by decide
  rw [hnone] at hinf
  simp at hinf

/-! ## The return protocol and the depth limit at concrete values -/

#guard lexCode .ok 20 = 320
#guard lexCode .invalid 0 = 1
#guard lexCode .outOfCapacity 5 = 84
#guard machineStatus (refLex [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B]) = .depthExceeded
#guard RfcNumber (List.replicate 21 0x31) = true
#guard tokenAt (List.replicate 21 0x31) 0 = some ⟨.number, 0, 21⟩

private theorem tokenize_close_one :
    tokenize [0x5D] = some [⟨.closeBracket, 0, 1⟩] := by
  have h0 : tokenizeFrom [0x5D] 0 =
      (tokenizeFrom [0x5D] 1).map (fun rest => ⟨.closeBracket, 0, 1⟩ :: rest) :=
    tokenizeFrom_step (bs := [0x5D]) (i := 0) (tk := ⟨.closeBracket, 0, 1⟩)
      (by decide) (by decide)
  have h1 : tokenizeFrom [0x5D] 1 = some [] :=
    tokenizeFrom_end [0x5D] (i := 1) (by decide)
  rw [tokenize, h0, h1]
  rfl

example : refStatus [0x5D] 3 = .invalid := by
  unfold refStatus
  rw [if_neg (by decide), if_neg (by decide)]
  rw [if_neg (by rw [tokenize_close_one]; simp)]
  decide

/-! ## Axiom report -/

#print axioms refLex_eq_of_tokenize
#print axioms refLex_length_le
#print axioms refLexCount_le_length
#print axioms refLexCount_eq_length
#print axioms refLexCount_eq_maxTokens
#print axioms depth_le_length
#print axioms machineStatus_ok_iff
#print axioms machineStatus_invalid_iff
#print axioms machineStatus_depthExceeded_iff
#print axioms refStatus_refObservation
#print axioms refStatus_refObservation_general
#print axioms refStatus_ne_depthExceeded_of_short
#print axioms refStatus_depthExceeded_no_document
#print axioms scanToken_totalCorrect
#print axioms scanTokenKernel_pre
#print axioms grammarStep_totalCorrect
#print axioms grammarStepKernel_exec
#print axioms jsonLex_totalCorrect
#print axioms jsonLexKernel_pre
#print axioms jsonMachine_totalCorrect
#print axioms jsonMachineKernel_pre
#print axioms jsonFull_totalCorrect
#print axioms jsonFull_verified
#print axioms jsonFull_faultFree
#print axioms fullBodyLines_nonempty
#print axioms fullWitnessPre
#print axioms jsonFullWitness_null
#print axioms jsonFullWitness_array
#print axioms jsonFullWitness_trailing
#print axioms jsonFullWitness_capacity
#print axioms jsonFullWitness_array_nine
#print axioms jsonFullWitness_longNumber
#print axioms jsonFullWitness_tooDeep

end Sealean.Examples
