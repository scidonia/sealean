import Compare.Iris.Rel
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Compose
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose

namespace Compare.Iris
open Compare Sealean Sealean.C.Source Sealean.Contracts Sealean.External

/-! ## FIFO status code laws -/

theorem fifoStatus_code_ofCode (s : FifoStatus) :
    FifoStatus.ofCode s.code = some s := by
  cases s <;> rfl

theorem fifoStatus_ofCode_code {n : Nat} {s : FifoStatus}
    (h : FifoStatus.ofCode n = some s) : s.code = n := by
  unfold FifoStatus.ofCode at h
  split at h <;> (first | (cases h; rfl) | simp_all)

theorem fifoStatus_ofCode_none {n : Nat} (hn : 4 ≤ n) : FifoStatus.ofCode n = none :=
  FifoStatus.ofCode.eq_5 n (by omega) (by omega) (by omega) (by omega)

theorem fifoStatus_code_lt (s : FifoStatus) : s.code < 4 := by
  cases s <;> decide

/-! ## FIFO size and push laws -/

theorem fifoSize_nil : fifoSize [] = 0 := rfl

theorem fifoSize_cons (v : Nat) (q : List Nat) : fifoSize (v :: q) = fifoSize q + 1 := by
  simp [fifoSize]

theorem fifoSize_append_single (q : List Nat) (v : Nat) :
    fifoSize (q ++ [v]) = fifoSize q + 1 := by
  simp [fifoSize]

theorem fifoPush_badCap (q : List Nat) (v : Nat) : fifoPush 0 q v = (.badCapacity, q) := by
  simp [fifoPush]

theorem fifoPush_ok {cap : Nat} {q : List Nat} {v : Nat}
    (hcap : cap ≠ 0) (hlt : q.length < cap) : fifoPush cap q v = (.ok, q ++ [v]) := by
  unfold fifoPush
  rw [if_neg hcap, if_pos hlt]

theorem fifoPush_full {cap : Nat} {q : List Nat} {v : Nat}
    (hcap : cap ≠ 0) (hfull : cap ≤ q.length) : fifoPush cap q v = (.full, q) := by
  unfold fifoPush
  rw [if_neg hcap, if_neg (by omega : ¬ q.length < cap)]

theorem fifoPush_status_cases (cap : Nat) (q : List Nat) (v : Nat) :
    (fifoPush cap q v).1 = .ok ∨ (fifoPush cap q v).1 = .full ∨
      (fifoPush cap q v).1 = .badCapacity := by
  unfold fifoPush
  by_cases h0 : cap = 0
  · simp [h0]
  · rw [if_neg h0]
    by_cases hlt : q.length < cap
    · rw [if_pos hlt]
      simp
    · rw [if_neg hlt]
      simp

theorem fifoPush_badCap_cases {cap : Nat} {q : List Nat} {v : Nat}
    (h : (fifoPush cap q v).1 = .badCapacity) : cap = 0 := by
  unfold fifoPush at h
  by_cases h0 : cap = 0
  · exact h0
  · rw [if_neg h0] at h
    by_cases hlt : q.length < cap
    · rw [if_pos hlt] at h
      cases h
    · rw [if_neg hlt] at h
      cases h

theorem fifoPush_full_cases {cap : Nat} {q : List Nat} {v : Nat}
    (h : (fifoPush cap q v).1 = .full) : cap ≠ 0 ∧ cap ≤ q.length := by
  unfold fifoPush at h
  by_cases h0 : cap = 0
  · rw [if_pos h0] at h
    cases h
  · rw [if_neg h0] at h
    by_cases hlt : q.length < cap
    · rw [if_pos hlt] at h
      cases h
    · rw [if_neg hlt] at h
      exact ⟨h0, by omega⟩

theorem fifoPush_ok_cases {cap : Nat} {q : List Nat} {v : Nat}
    (h : (fifoPush cap q v).1 = .ok) :
    cap ≠ 0 ∧ q.length < cap ∧ (fifoPush cap q v).2 = q ++ [v] := by
  unfold fifoPush at h
  by_cases h0 : cap = 0
  · rw [if_pos h0] at h
    cases h
  · rw [if_neg h0] at h
    by_cases hlt : q.length < cap
    · rw [if_pos hlt] at h
      refine ⟨h0, hlt, ?_⟩
      unfold fifoPush
      rw [if_neg h0, if_pos hlt]
    · rw [if_neg hlt] at h
      cases h

theorem fifoPush_length_le {cap : Nat} {q : List Nat} {v : Nat}
    (hq : q.length ≤ cap) : (fifoPush cap q v).2.length ≤ cap := by
  unfold fifoPush
  by_cases h0 : cap = 0
  · rw [if_pos h0]
    exact hq
  · rw [if_neg h0]
    by_cases hlt : q.length < cap
    · rw [if_pos hlt]
      simp
      omega
    · rw [if_neg hlt]
      exact hq

theorem fifoPush_ok_length {cap : Nat} {q : List Nat} {v : Nat}
    (hcap : cap ≠ 0) (hlt : q.length < cap) :
    (fifoPush cap q v).2.length = q.length + 1 := by
  unfold fifoPush
  rw [if_neg hcap, if_pos hlt]
  simp

/-! ## FIFO pop laws -/

theorem fifoPop_badCap (q : List Nat) : fifoPop 0 q = (.badCapacity, none, q) := by
  simp [fifoPop]

theorem fifoPop_empty {cap : Nat} (hcap : cap ≠ 0) :
    fifoPop cap [] = (.empty, none, []) := by
  unfold fifoPop
  rw [if_neg hcap]

theorem fifoPop_ok {cap : Nat} {v : Nat} {rest : List Nat} (hcap : cap ≠ 0) :
    fifoPop cap (v :: rest) = (.ok, some v, rest) := by
  unfold fifoPop
  rw [if_neg hcap]

theorem fifoPop_status_cases (cap : Nat) (q : List Nat) :
    (fifoPop cap q).1 = .ok ∨ (fifoPop cap q).1 = .empty ∨
      (fifoPop cap q).1 = .badCapacity := by
  unfold fifoPop
  by_cases h0 : cap = 0
  · simp [h0]
  · rw [if_neg h0]
    cases q with
    | nil => simp
    | cons v rest => simp

theorem fifoPop_ok_cases {cap : Nat} {q : List Nat}
    (h : (fifoPop cap q).1 = .ok) :
    ∃ v rest, q = v :: rest ∧ fifoPop cap q = (.ok, some v, rest) := by
  unfold fifoPop at h
  by_cases h0 : cap = 0
  · rw [if_pos h0] at h
    cases h
  · rw [if_neg h0] at h
    cases q with
    | nil => simp at h
    | cons v rest =>
        refine ⟨v, rest, rfl, ?_⟩
        unfold fifoPop
        rw [if_neg h0]

theorem fifoPop_empty_cases {cap : Nat} {q : List Nat}
    (h : (fifoPop cap q).1 = .empty) : cap ≠ 0 ∧ q = [] := by
  unfold fifoPop at h
  by_cases h0 : cap = 0
  · rw [if_pos h0] at h
    cases h
  · rw [if_neg h0] at h
    cases q with
    | nil => exact ⟨h0, rfl⟩
    | cons _ _ => simp at h

theorem fifoPop_badCap_cases {cap : Nat} {q : List Nat}
    (h : (fifoPop cap q).1 = .badCapacity) : cap = 0 := by
  unfold fifoPop at h
  by_cases h0 : cap = 0
  · exact h0
  · rw [if_neg h0] at h
    cases q with
    | nil => simp at h
    | cons _ _ => simp at h

theorem fifoPop_ok_length {cap : Nat} {q : List Nat} {v : Nat} {rest : List Nat}
    (h : fifoPop cap q = (.ok, some v, rest)) : rest.length + 1 = q.length := by
  have hq := fifoPop_ok_spec h
  subst q
  simp

theorem fifoPop_failure_unchanged {cap : Nat} {q : List Nat}
    (h : (fifoPop cap q).1 = .empty ∨ (fifoPop cap q).1 = .badCapacity) :
    (fifoPop cap q).2.2 = q := by
  rcases h with he | hb
  · exact fifoPop_empty_spec he
  · have h0 := fifoPop_badCap_cases hb
    rw [h0]
    exact congrArg (fun t => t.2.2) (fifoPop_badCap q)

/-! ## FIFO transfer laws -/

private theorem bool_eq_false_of_not_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

private theorem fifoTransferAux_succ (k srcCap dstCap : Nat) (src dst : List Nat) :
    fifoTransferAux (k + 1) srcCap dstCap src dst =
      if (src.isEmpty || decide (dst.length ≥ dstCap)) then (0, src, dst)
      else
        match fifoPop srcCap src with
        | (.ok, some v, src') =>
            match fifoPush dstCap dst v with
            | (.ok, dst') =>
                let r := fifoTransferAux k srcCap dstCap src' dst'
                (r.1 + 1, r.2.1, r.2.2)
            | _ => (0, src, dst)
        | _ => (0, src, dst) := rfl

private theorem fifoTransferAux_succ_cond_true
    {k srcCap dstCap : Nat} {src dst : List Nat}
    (hc : (src.isEmpty || decide (dst.length ≥ dstCap)) = true) :
    fifoTransferAux (k + 1) srcCap dstCap src dst = (0, src, dst) := by
  rw [fifoTransferAux_succ]
  simp [hc]

private theorem fifoTransferAux_succ_step
    {k srcCap dstCap : Nat} {src dst : List Nat} {v : Nat} {src' dst' : List Nat}
    (hc : (src.isEmpty || decide (dst.length ≥ dstCap)) = false)
    (hpop : fifoPop srcCap src = (.ok, some v, src'))
    (hpush : fifoPush dstCap dst v = (.ok, dst')) :
    fifoTransferAux (k + 1) srcCap dstCap src dst =
      let r := fifoTransferAux k srcCap dstCap src' dst'
      (r.1 + 1, r.2.1, r.2.2) := by
  rw [fifoTransferAux_succ]
  simp [hc, hpop, hpush]

private theorem fifoTransferAux_succ_stuck
    {k srcCap dstCap : Nat} {src dst : List Nat}
    (hc : (src.isEmpty || decide (dst.length ≥ dstCap)) = false)
    (hstuck : ∀ (v : Nat) (src' dst' : List Nat),
      fifoPop srcCap src = (.ok, some v, src') →
      fifoPush dstCap dst v = (.ok, dst') → False) :
    fifoTransferAux (k + 1) srcCap dstCap src dst = (0, src, dst) := by
  rw [fifoTransferAux_succ]
  simp only [hc, Bool.false_eq_true, if_false]
  generalize hpop : fifoPop srcCap src = pop
  rcases pop with ⟨st, opt, src'⟩
  cases st with
  | ok =>
      cases opt with
      | none => rfl
      | some v =>
          cases hpush : fifoPush dstCap dst v with
          | mk pst dst' =>
              simp only [hpush]
              cases pst with
              | ok => exact False.elim (hstuck v src' dst' hpop hpush)
              | full => rfl
              | empty => rfl
              | badCapacity => rfl
  | full => rfl
  | empty => rfl
  | badCapacity => rfl

theorem fifoTransferAux_zero (srcCap dstCap : Nat) (src dst : List Nat) :
    fifoTransferAux 0 srcCap dstCap src dst = (0, src, dst) := rfl

theorem fifoTransferAux_empty_src (fuel srcCap dstCap : Nat) (dst : List Nat) :
    fifoTransferAux fuel srcCap dstCap [] dst = (0, [], dst) := by
  cases fuel with
  | zero => rfl
  | succ k =>
      rw [fifoTransferAux_succ]
      have hc : (([] : List Nat).isEmpty || decide (dst.length ≥ dstCap)) = true := by
        simp
      simp [hc]

theorem fifoTransferAux_full_dst {fuel srcCap dstCap : Nat} {src dst : List Nat}
    (hfull : dstCap ≤ dst.length) :
    fifoTransferAux fuel srcCap dstCap src dst = (0, src, dst) := by
  cases fuel with
  | zero => rfl
  | succ k =>
      rw [fifoTransferAux_succ]
      have hc : (src.isEmpty || decide (dst.length ≥ dstCap)) = true := by
        have hdec : decide (dst.length ≥ dstCap) = true := decide_eq_true_iff.mpr (by omega)
        simp [hdec]
      simp [hc]

theorem fifoTransfer_step_ok {srcCap dstCap : Nat} {v : Nat} {rest : List Nat}
    {dst : List Nat} {fuel : Nat}
    (hsrc : srcCap ≠ 0) (hdst : dstCap ≠ 0) (hlt : dst.length < dstCap) :
    fifoTransferAux (fuel + 1) srcCap dstCap (v :: rest) dst =
      let r := fifoTransferAux fuel srcCap dstCap rest (dst ++ [v]);
      (r.1 + 1, r.2.1, r.2.2) := by
  have hc : ((v :: rest).isEmpty || decide (dst.length ≥ dstCap)) = false := by
    have hdec : decide (dst.length ≥ dstCap) = false :=
      decide_eq_false_iff_not.mpr (by omega)
    simp [hdec]
  exact fifoTransferAux_succ_step hc (fifoPop_ok hsrc) (fifoPush_ok hdst hlt)

theorem fifoTransfer_step_full {srcCap dstCap : Nat} {src dst : List Nat} {fuel : Nat}
    (hfull : dstCap ≤ dst.length) :
    fifoTransferAux (fuel + 1) srcCap dstCap src dst = (0, src, dst) :=
  fifoTransferAux_full_dst hfull

theorem fifoTransfer_step_empty {srcCap dstCap : Nat} {dst : List Nat} {fuel : Nat} :
    fifoTransferAux (fuel + 1) srcCap dstCap [] dst = (0, [], dst) :=
  fifoTransferAux_empty_src (fuel + 1) srcCap dstCap dst

theorem fifoTransfer_step_badSrcCap {dstCap : Nat} {v : Nat} {rest : List Nat}
    {dst : List Nat} {fuel : Nat} :
    fifoTransferAux (fuel + 1) 0 dstCap (v :: rest) dst = (0, v :: rest, dst) := by
  by_cases hc : ((v :: rest).isEmpty || decide (dst.length ≥ dstCap)) = true
  · exact fifoTransferAux_succ_cond_true hc
  · have hcf := bool_eq_false_of_not_true hc
    apply fifoTransferAux_succ_stuck hcf
    intro v' src' dst' hpop hpush
    rw [fifoPop_badCap] at hpop
    cases hpop

theorem fifoTransfer_step_badDstCap {srcCap : Nat} {src dst : List Nat} {fuel : Nat} :
    fifoTransferAux (fuel + 1) srcCap 0 src dst = (0, src, dst) := by
  apply fifoTransferAux_full_dst
  omega

private theorem fifoTransferAux_prefix_aux (srcCap dstCap fuel : Nat) (src dst : List Nat) :
    let r := fifoTransferAux fuel srcCap dstCap src dst
    ∃ pref : List Nat, src = pref ++ r.2.1 ∧ r.2.2 = dst ++ pref ∧
      pref.length = r.1 := by
  induction fuel generalizing src dst with
  | zero =>
      refine ⟨[], ?_, ?_, rfl⟩ <;> simp [fifoTransferAux]
  | succ k ih =>
      by_cases hc : (src.isEmpty || decide (dst.length ≥ dstCap)) = true
      · rw [fifoTransferAux_succ_cond_true hc]
        exact ⟨[], by simp, by simp, rfl⟩
      · have hcf := bool_eq_false_of_not_true hc
        rcases hpop : fifoPop srcCap src with ⟨st, opt, src'⟩
        cases st with
        | ok =>
            cases opt with
            | none =>
                have hstuck : ∀ (v : Nat) (s' dst' : List Nat),
                    fifoPop srcCap src = (.ok, some v, s') →
                    fifoPush dstCap dst v = (.ok, dst') → False := by
                  intro v s' dst' hp hp'
                  rw [hpop] at hp
                  cases hp
                rw [fifoTransferAux_succ_stuck hcf hstuck]
                exact ⟨[], by simp, by simp, rfl⟩
            | some v =>
                rcases hpush : fifoPush dstCap dst v with ⟨pst, dst'⟩
                cases pst with
                | ok =>
                    rw [fifoTransferAux_succ_step hcf hpop hpush]
                    dsimp only
                    obtain ⟨pref, hsrcP, hdstP, hlenP⟩ := ih (src := src') (dst := dst')
                    have hsrcEq : src = v :: src' := fifoPop_ok_spec hpop
                    have hdstEq : dst' = dst ++ [v] := by
                      have hs := fifoPush_ok_spec (cap := dstCap) (q := dst) (v := v)
                        (by rw [hpush])
                      simpa [hpush] using hs.1
                    refine ⟨v :: pref, ?_, ?_, ?_⟩
                    · rw [hsrcEq, List.cons_append]
                      exact congrArg (List.cons v) hsrcP
                    · rw [hdstP, hdstEq, List.append_assoc]
                      simp
                    · rw [List.length_cons, hlenP]
                | full =>
                    have hstuck : ∀ (v' : Nat) (s' dst'' : List Nat),
                        fifoPop srcCap src = (.ok, some v', s') →
                        fifoPush dstCap dst v' = (.ok, dst'') → False := by
                      intro v' s' dst'' hp hp'
                      rw [hpop] at hp
                      cases hp
                      rw [hpush] at hp'
                      cases hp'
                    rw [fifoTransferAux_succ_stuck hcf hstuck]
                    exact ⟨[], by simp, by simp, rfl⟩
                | empty =>
                    have hstuck : ∀ (v' : Nat) (s' dst'' : List Nat),
                        fifoPop srcCap src = (.ok, some v', s') →
                        fifoPush dstCap dst v' = (.ok, dst'') → False := by
                      intro v' s' dst'' hp hp'
                      rw [hpop] at hp
                      cases hp
                      rw [hpush] at hp'
                      cases hp'
                    rw [fifoTransferAux_succ_stuck hcf hstuck]
                    exact ⟨[], by simp, by simp, rfl⟩
                | badCapacity =>
                    have hstuck : ∀ (v' : Nat) (s' dst'' : List Nat),
                        fifoPop srcCap src = (.ok, some v', s') →
                        fifoPush dstCap dst v' = (.ok, dst'') → False := by
                      intro v' s' dst'' hp hp'
                      rw [hpop] at hp
                      cases hp
                      rw [hpush] at hp'
                      cases hp'
                    rw [fifoTransferAux_succ_stuck hcf hstuck]
                    exact ⟨[], by simp, by simp, rfl⟩
        | full =>
            have hstuck : ∀ (v' : Nat) (s' dst' : List Nat),
                fifoPop srcCap src = (.ok, some v', s') →
                fifoPush dstCap dst v' = (.ok, dst') → False := by
              intro v' s' dst' hp hp'
              rw [hpop] at hp
              cases hp
            rw [fifoTransferAux_succ_stuck hcf hstuck]
            exact ⟨[], by simp, by simp, rfl⟩
        | empty =>
            have hstuck : ∀ (v' : Nat) (s' dst' : List Nat),
                fifoPop srcCap src = (.ok, some v', s') →
                fifoPush dstCap dst v' = (.ok, dst') → False := by
              intro v' s' dst' hp hp'
              rw [hpop] at hp
              cases hp
            rw [fifoTransferAux_succ_stuck hcf hstuck]
            exact ⟨[], by simp, by simp, rfl⟩
        | badCapacity =>
            have hstuck : ∀ (v' : Nat) (s' dst' : List Nat),
                fifoPop srcCap src = (.ok, some v', s') →
                fifoPush dstCap dst v' = (.ok, dst') → False := by
              intro v' s' dst' hp hp'
              rw [hpop] at hp
              cases hp
            rw [fifoTransferAux_succ_stuck hcf hstuck]
            exact ⟨[], by simp, by simp, rfl⟩

theorem fifoTransfer_length_sum (srcCap dstCap fuel : Nat) (src dst : List Nat) :
    let r := fifoTransferAux fuel srcCap dstCap src dst;
    r.2.1.length + r.1 = src.length ∧ r.2.2.length = dst.length + r.1 := by
  obtain ⟨pref, hsrcP, hdstP, hlenP⟩ :=
    fifoTransferAux_prefix_aux srcCap dstCap fuel src dst
  dsimp only at hsrcP hdstP hlenP ⊢
  constructor
  · have h := congrArg List.length hsrcP
    rw [List.length_append] at h
    omega
  · have h := congrArg List.length hdstP
    rw [List.length_append] at h
    omega

theorem fifoTransfer_count_le_fuel (srcCap dstCap fuel : Nat) (src dst : List Nat) :
    (fifoTransferAux fuel srcCap dstCap src dst).1 ≤ fuel := by
  induction fuel generalizing src dst with
  | zero => simp [fifoTransferAux]
  | succ k ih =>
      by_cases hc : (src.isEmpty || decide (dst.length ≥ dstCap)) = true
      · rw [fifoTransferAux_succ_cond_true hc]
        simp
      · have hcf := bool_eq_false_of_not_true hc
        rcases hpop : fifoPop srcCap src with ⟨st, opt, src'⟩
        cases st with
        | ok =>
            cases opt with
            | none =>
                have hstuck : ∀ (v : Nat) (s' dst' : List Nat),
                    fifoPop srcCap src = (.ok, some v, s') →
                    fifoPush dstCap dst v = (.ok, dst') → False := by
                  intro v s' dst' hp hp'
                  rw [hpop] at hp
                  cases hp
                rw [fifoTransferAux_succ_stuck hcf hstuck]
                simp
            | some v =>
                rcases hpush : fifoPush dstCap dst v with ⟨pst, dst'⟩
                cases pst with
                | ok =>
                    rw [fifoTransferAux_succ_step hcf hpop hpush]
                    dsimp only
                    have hle := ih (src := src') (dst := dst')
                    omega
                | full =>
                    have hstuck : ∀ (v' : Nat) (s' dst'' : List Nat),
                        fifoPop srcCap src = (.ok, some v', s') →
                        fifoPush dstCap dst v' = (.ok, dst'') → False := by
                      intro v' s' dst'' hp hp'
                      rw [hpop] at hp
                      cases hp
                      rw [hpush] at hp'
                      cases hp'
                    rw [fifoTransferAux_succ_stuck hcf hstuck]
                    simp
                | empty =>
                    have hstuck : ∀ (v' : Nat) (s' dst'' : List Nat),
                        fifoPop srcCap src = (.ok, some v', s') →
                        fifoPush dstCap dst v' = (.ok, dst'') → False := by
                      intro v' s' dst'' hp hp'
                      rw [hpop] at hp
                      cases hp
                      rw [hpush] at hp'
                      cases hp'
                    rw [fifoTransferAux_succ_stuck hcf hstuck]
                    simp
                | badCapacity =>
                    have hstuck : ∀ (v' : Nat) (s' dst'' : List Nat),
                        fifoPop srcCap src = (.ok, some v', s') →
                        fifoPush dstCap dst v' = (.ok, dst'') → False := by
                      intro v' s' dst'' hp hp'
                      rw [hpop] at hp
                      cases hp
                      rw [hpush] at hp'
                      cases hp'
                    rw [fifoTransferAux_succ_stuck hcf hstuck]
                    simp
        | full =>
            have hstuck : ∀ (v' : Nat) (s' dst' : List Nat),
                fifoPop srcCap src = (.ok, some v', s') →
                fifoPush dstCap dst v' = (.ok, dst') → False := by
              intro v' s' dst' hp hp'
              rw [hpop] at hp
              cases hp
            rw [fifoTransferAux_succ_stuck hcf hstuck]
            simp
        | empty =>
            have hstuck : ∀ (v' : Nat) (s' dst' : List Nat),
                fifoPop srcCap src = (.ok, some v', s') →
                fifoPush dstCap dst v' = (.ok, dst') → False := by
              intro v' s' dst' hp hp'
              rw [hpop] at hp
              cases hp
            rw [fifoTransferAux_succ_stuck hcf hstuck]
            simp
        | badCapacity =>
            have hstuck : ∀ (v' : Nat) (s' dst' : List Nat),
                fifoPop srcCap src = (.ok, some v', s') →
                fifoPush dstCap dst v' = (.ok, dst') → False := by
              intro v' s' dst' hp hp'
              rw [hpop] at hp
              cases hp
            rw [fifoTransferAux_succ_stuck hcf hstuck]
            simp

theorem fifoTransfer_prefix (srcCap dstCap fuel : Nat) (src dst : List Nat) :
    let r := fifoTransferAux fuel srcCap dstCap src dst;
    ∃ pref : List Nat, src = pref ++ r.2.1 ∧ r.2.2 = dst ++ pref ∧
      pref.length = r.1 :=
  fifoTransferAux_prefix_aux srcCap dstCap fuel src dst

private theorem fifoTransferAux_prefix_consume (srcCap dstCap fuel : Nat)
    (p srcQ dstQ : List Nat)
    (hfuel : p.length ≤ fuel) (hsrcCap : srcCap ≠ 0) (hdstCap : dstCap ≠ 0)
    (hroom : dstQ.length + p.length ≤ dstCap) :
    fifoTransferAux fuel srcCap dstCap (p ++ srcQ) dstQ =
      let r := fifoTransferAux (fuel - p.length) srcCap dstCap srcQ (dstQ ++ p)
      (r.1 + p.length, r.2.1, r.2.2) := by
  induction p generalizing fuel dstQ with
  | nil =>
      simp only [List.nil_append, List.append_nil, List.length_nil, Nat.sub_zero]
      simp
  | cons a p' ih =>
      obtain ⟨k, hk⟩ : ∃ k, fuel = k + 1 := by
        have : 0 < fuel := by
          simp only [List.length_cons] at hfuel
          omega
        exact ⟨fuel - 1, by omega⟩
      rw [hk]
      have hroom' : dstQ.length + (p'.length + 1) ≤ dstCap := by
        simpa [List.length_cons] using hroom
      have hlt : dstQ.length < dstCap := by omega
      have hc : (((a :: p') ++ srcQ).isEmpty ||
          decide (dstQ.length ≥ dstCap)) = false := by
        have hdec : decide (dstQ.length ≥ dstCap) = false :=
          decide_eq_false_iff_not.mpr (by omega)
        simp [hdec]
      have hpop : fifoPop srcCap ((a :: p') ++ srcQ) =
          (.ok, some a, p' ++ srcQ) := by
        simpa [List.cons_append] using fifoPop_ok (cap := srcCap) (v := a)
          (rest := p' ++ srcQ) hsrcCap
      have hpush : fifoPush dstCap dstQ a = (.ok, dstQ ++ [a]) :=
        fifoPush_ok hdstCap hlt
      have hstep := fifoTransferAux_succ_step (k := k) (src := (a :: p') ++ srcQ)
        (dst := dstQ) hc hpop hpush
      rw [hstep]
      have hfuel' : p'.length ≤ k := by
        simp only [List.length_cons] at hfuel
        omega
      have hroom'' : (dstQ ++ [a]).length + p'.length ≤ dstCap := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hrec := ih (fuel := k) (dstQ := dstQ ++ [a]) hfuel' hroom''
      rw [hrec]
      dsimp only
      have hdstApp : (dstQ ++ [a]) ++ p' = dstQ ++ (a :: p') := by
        simp [List.append_assoc]
      have hsub : k - p'.length = k + 1 - (a :: p').length := by
        simp only [List.length_cons]
        omega
      rw [hdstApp, hsub]
      simp only [List.length_cons, Nat.add_assoc]

theorem fifoTransfer_prefix_decomp {srcCap dstCap n i : Nat}
    {srcQ0 dstQ0 srcQ dstQ : List Nat}
    (hpref : ∃ pref : List Nat, srcQ0 = pref ++ srcQ ∧ dstQ = dstQ0 ++ pref ∧
      pref.length = i)
    (hi : i ≤ n) (hsrcCap : srcCap ≠ 0) (hdstCap : dstCap ≠ 0)
    (hdstLen : dstQ.length ≤ dstCap) (hsrcLen : srcQ.length ≤ srcCap) :
    let r := fifoTransferAux (n - i) srcCap dstCap srcQ dstQ;
    fifoTransferAux n srcCap dstCap srcQ0 dstQ0 = (r.1 + i, r.2.1, r.2.2) := by
  obtain ⟨pref, hsrcQ0, hdstQ, hlen⟩ := hpref
  subst hsrcQ0
  have hroom : dstQ0.length + pref.length ≤ dstCap := by
    have h := hdstLen
    rw [hdstQ] at h
    simpa [List.length_append] using h
  subst hdstQ
  have hfuel : pref.length ≤ n := by omega
  have hconsume := fifoTransferAux_prefix_consume srcCap dstCap n pref srcQ dstQ0
    hfuel hsrcCap hdstCap hroom
  rw [hconsume]
  have hsub : n - pref.length = n - i := by omega
  rw [hsub, hlen]

/-! ## Storage envelope and representation vocabulary -/

def w2Shape (cap : Nat) (D : W2Placement) : Prop :=
  D.slots.len = 4 * cap ∧ D.slots.off % 4 = 0 ∧
  D.ctrl.len = 8 ∧ D.ctrl.off % 4 = 0 ∧
  D.tmp.len = 4 ∧ D.tmp.off % 4 = 0 ∧
  D.slots.Disjoint D.ctrl ∧ D.slots.Disjoint D.tmp ∧ D.ctrl.Disjoint D.tmp

theorem w2WellFormed_iff (cap : Nat) (D : W2Placement) :
    D.WellFormed cap ↔ 0 < cap ∧ cap < 2 ^ 31 ∧ w2Shape cap D := by
  unfold W2Placement.WellFormed w2Shape
  constructor
  · intro h
    refine ⟨h.1, h.2.1, ?_⟩
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  · intro h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

def w2DataFootprint (D : W2Placement) : Footprint :=
  D.slots.footprint.union D.ctrl.footprint

def w2WriteFootprint (D : W2Placement) : Footprint := D.toPlacement.writeFootprint

theorem w2WriteFootprint_eq (D : W2Placement) :
    D.toPlacement.writeFootprint =
      (D.slots.footprint.union D.ctrl.footprint).union D.tmp.footprint := by
  simp only [W2Placement.toPlacement, Placement.writeFootprint, regionsFootprint,
    Footprint.union, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_assoc, List.append_nil]

def w2WordAt (m : Mem) (b : Block) (o : Offset) : Option Nat :=
  match m.load .u32 b o with
  | .ok (.int x) => some x.toNat
  | _ => none

def w2CtlHead (m : Mem) (D : W2Placement) : Option Nat :=
  w2WordAt m D.ctrl.block D.ctrl.off

def w2CtlCount (m : Mem) (D : W2Placement) : Option Nat :=
  w2WordAt m D.ctrl.block (D.ctrl.off + 4)

def w2SlotWord (m : Mem) (D : W2Placement) (j : Nat) : Option Nat :=
  w2WordAt m D.slots.block (D.slots.off + 4 * j)

def w2CtrlReadable (D : W2Placement) (m : Mem) : Prop :=
  ∃ head count : Nat, w2CtlHead m D = some head ∧ w2CtlCount m D = some count

structure W2ClientPlacement where
  srcSlots : Region
  srcCtrl : Region
  dstSlots : Region
  dstCtrl : Region
  tmp : Region
deriving Repr, DecidableEq

namespace W2ClientPlacement

def toPlacement (D : W2ClientPlacement) : Placement :=
  { writable := [D.srcSlots, D.srcCtrl, D.dstSlots, D.dstCtrl],
    readable := [], scratch := [D.tmp] }

def srcPlacement (D : W2ClientPlacement) : W2Placement :=
  { slots := D.srcSlots, ctrl := D.srcCtrl, tmp := D.tmp }

def dstPlacement (D : W2ClientPlacement) : W2Placement :=
  { slots := D.dstSlots, ctrl := D.dstCtrl, tmp := D.tmp }

def writeFootprint (D : W2ClientPlacement) : Footprint := D.toPlacement.writeFootprint

def WellFormed (srcCap dstCap : Nat) (D : W2ClientPlacement) : Prop :=
  0 < srcCap ∧ srcCap < 2 ^ 31 ∧ 0 < dstCap ∧ dstCap < 2 ^ 31 ∧
  D.srcSlots.len = 4 * srcCap ∧ D.srcSlots.off % 4 = 0 ∧
  D.srcCtrl.len = 8 ∧ D.srcCtrl.off % 4 = 0 ∧
  D.dstSlots.len = 4 * dstCap ∧ D.dstSlots.off % 4 = 0 ∧
  D.dstCtrl.len = 8 ∧ D.dstCtrl.off % 4 = 0 ∧
  D.tmp.len = 4 ∧ D.tmp.off % 4 = 0 ∧
  D.srcSlots.Disjoint D.srcCtrl ∧ D.srcSlots.Disjoint D.dstSlots ∧
  D.srcSlots.Disjoint D.dstCtrl ∧ D.srcSlots.Disjoint D.tmp ∧
  D.srcCtrl.Disjoint D.dstSlots ∧ D.srcCtrl.Disjoint D.dstCtrl ∧
  D.srcCtrl.Disjoint D.tmp ∧ D.dstSlots.Disjoint D.dstCtrl ∧
  D.dstSlots.Disjoint D.tmp ∧ D.dstCtrl.Disjoint D.tmp

end W2ClientPlacement

private theorem regionsDisjoint_split_placement {S SC DS DC T : Region}
    (h : RegionsDisjoint [S, SC, DS, DC, T]) :
    RegionsDisjoint [S, SC, T] ∧ RegionsDisjoint [DS, DC, T] := by
  simp only [RegionsDisjoint, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, forall_false] at h ⊢
  rcases h with ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10, h11, h12⟩
  exact ⟨⟨⟨h1, h4⟩, h7, fun _ => trivial, trivial⟩,
    ⟨⟨h8, h9⟩, h10, fun _ => trivial, trivial⟩⟩

theorem w2ClientPlacement_valid_iff (D : W2ClientPlacement) (m : Mem) :
    D.toPlacement.Valid m ↔ D.toPlacement.WellFormed ∧ D.srcPlacement.toPlacement.Valid m ∧ D.dstPlacement.toPlacement.Valid m := by
  unfold Placement.Valid Placement.WellFormed W2ClientPlacement.toPlacement
    W2ClientPlacement.srcPlacement W2ClientPlacement.dstPlacement W2Placement.toPlacement
    Placement.allRegions
  simp only [List.append_nil]
  constructor
  · intro h
    rcases h with ⟨hwf, hwr, hsc, hrd⟩
    obtain ⟨hwfs, hwfd⟩ := regionsDisjoint_split_placement hwf
    refine ⟨hwf, ?_, ?_⟩
    · refine ⟨hwfs, ?_, hsc, hrd⟩
      intro r hr
      apply hwr r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · refine ⟨hwfd, ?_, hsc, hrd⟩
      intro r hr
      apply hwr r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · intro h
    rcases h with ⟨hwf, hsrc, hdst⟩
    rcases hsrc with ⟨_, hwrs, hscs, hrds⟩
    rcases hdst with ⟨_, hwrd, hscd, hrdd⟩
    refine ⟨hwf, ?_, hscs, hrds⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hwrs D.srcSlots (by simp)
    · exact hwrs D.srcCtrl (by simp)
    · exact hwrd D.dstSlots (by simp)
    · exact hwrd D.dstCtrl (by simp)

theorem w2ClientPlacement_wellFormed_src (D : W2ClientPlacement) (srcCap dstCap : Nat)
    (h : D.WellFormed srcCap dstCap) : D.srcPlacement.WellFormed srcCap := by
  unfold W2ClientPlacement.WellFormed at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
  unfold W2Placement.WellFormed
  exact ⟨h1, h2, h5, h6, h7, h8, h13, h14, h15, h18, h21⟩

theorem w2ClientPlacement_wellFormed_dst (D : W2ClientPlacement) (srcCap dstCap : Nat)
    (h : D.WellFormed srcCap dstCap) : D.dstPlacement.WellFormed dstCap := by
  unfold W2ClientPlacement.WellFormed at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
  unfold W2Placement.WellFormed
  exact ⟨h3, h4, h9, h10, h11, h12, h13, h14, h22, h23, h24⟩

def w2InitParams : List (String × STy) :=
  [("slots", .ptr .u32), ("ctrl", .ptr .u32), ("cap", .u32)]

def w2SizeParams : List (String × STy) := [("ctrl", .ptr .u32)]

def w2PushParams : List (String × STy) :=
  [("slots", .ptr .u32), ("ctrl", .ptr .u32), ("cap", .u32), ("v", .u32)]

def w2PopParams : List (String × STy) :=
  [("slots", .ptr .u32), ("ctrl", .ptr .u32), ("cap", .u32), ("out", .ptr .u32)]

def w2ClientParams : List (String × STy) :=
  [("src_slots", .ptr .u32), ("src_ctrl", .ptr .u32), ("src_cap", .u32),
   ("dst_slots", .ptr .u32), ("dst_ctrl", .ptr .u32), ("dst_cap", .u32),
   ("tmp", .ptr .u32), ("n", .u32)]

def w2InitArgs (D : W2Placement) (cap : Nat) : List Val :=
  [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off, .int (cap : Int)]

def w2SizeArgs (D : W2Placement) : List Val := [.ptr D.ctrl.block D.ctrl.off]

def w2PushArgs (D : W2Placement) (cap v : Nat) : List Val :=
  [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
   .int (cap : Int), .int (v : Int)]

def w2PopArgs (D : W2Placement) (cap : Nat) : List Val :=
  [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
   .int (cap : Int), .ptr D.tmp.block D.tmp.off]

def w2TransferArgs (D : W2ClientPlacement) (srcCap dstCap n : Nat) : List Val :=
  [.ptr D.srcSlots.block D.srcSlots.off, .ptr D.srcCtrl.block D.srcCtrl.off,
   .int (srcCap : Int), .ptr D.dstSlots.block D.dstSlots.off,
   .ptr D.dstCtrl.block D.dstCtrl.off, .int (dstCap : Int),
   .ptr D.tmp.block D.tmp.off, .int (n : Int)]

def w2ClientFunc : SFunc :=
  { name := "fifo_transfer", ret := STy.u32, params := w2ClientParams,
    body := w2ClientExpectedBody }

def w2ClientPlacementWitness : W2ClientPlacement :=
  { srcSlots := ⟨1, 0, 12⟩, srcCtrl := ⟨2, 0, 8⟩, dstSlots := ⟨3, 0, 12⟩,
    dstCtrl := ⟨4, 0, 8⟩, tmp := ⟨5, 0, 4⟩ }

private theorem w2_region_disjoint_by_blocks {b₁ o₁ l₁ b₂ o₂ l₂ : Nat} (h : b₁ ≠ b₂) :
    (⟨b₁, o₁, l₁⟩ : Region).Disjoint ⟨b₂, o₂, l₂⟩ := by
  intro l hl hs
  unfold Region.footprint at hl hs
  dsimp only at hl hs
  rw [Footprint.mem_range_iff] at hl hs
  exact h (hl.1.symm.trans hs.1)

theorem w2ClientPlacement_witness :
    w2ClientPlacementWitness.WellFormed 3 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact w2_region_disjoint_by_blocks (b₁ := 1) (b₂ := 2) (by decide)
  · exact w2_region_disjoint_by_blocks (b₁ := 1) (b₂ := 3) (by decide)
  · exact w2_region_disjoint_by_blocks (b₁ := 1) (b₂ := 4) (by decide)
  · exact w2_region_disjoint_by_blocks (b₁ := 1) (b₂ := 5) (by decide)
  · exact w2_region_disjoint_by_blocks (b₁ := 2) (b₂ := 3) (by decide)
  · exact w2_region_disjoint_by_blocks (b₁ := 2) (b₂ := 4) (by decide)
  · exact w2_region_disjoint_by_blocks (b₁ := 2) (b₂ := 5) (by decide)
  · exact w2_region_disjoint_by_blocks (b₁ := 3) (b₂ := 4) (by decide)
  · exact w2_region_disjoint_by_blocks (b₁ := 3) (b₂ := 5) (by decide)
  · exact w2_region_disjoint_by_blocks (b₁ := 4) (b₂ := 5) (by decide)

/-! ## Abstract representation interface and call-result relation -/

structure FifoRep where
  rep : W2Placement → Nat → List Nat → Mem → Prop
  shape : ∀ (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem),
    rep D cap q m → D.WellFormed cap ∧ D.toPlacement.Valid m ∧ q.length ≤ cap
  frame : ∀ (D : W2Placement) (cap : Nat) (q : List Nat) (m m' : Mem)
      (F : Footprint),
    rep D cap q m → WithinFootprint m m' F → F.Disjoint (w2DataFootprint D) →
      rep D cap q m'
  bounded : ∀ (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem),
    rep D cap q m → ∀ x ∈ q, x < 2 ^ 32

/-- A call statement `fname(args)` binding destination `dest : u32` and resuming
`rest` with continuation `k` runs to the post-call state. -/
def FifoCallResult (p : Program) (fname : String) (args : List SExpr)
    (dest : VarName) (env : Env) (m : Mem) (retTy : STy)
    (rest : SStmt) (k : SCont) (v : Val) (m' : Mem) : Prop :=
  ∃ n : Nat,
    SRunN ⟨env, m, p, retTy, SStmt.call fname args (some (dest, STy.u32)),
        SCont.seq rest k⟩ n
      (.step ⟨Env.update env dest v, m', p, retTy, rest, k⟩)

structure FifoSourceOps (p : Program) (R : FifoRep) where
  pop_ok_call : ∀ (D : W2Placement) (cap : Nat) (v : Nat) (restQ : List Nat)
      (m : Mem) (env : Env) (retTy : STy) (rest : SStmt) (k : SCont),
    R.rep D cap (v :: restQ) m →
    env "src_slots" = some (.ptr D.slots.block D.slots.off) →
    env "src_ctrl" = some (.ptr D.ctrl.block D.ctrl.off) →
    env "src_cap" = some (.int (cap : Int)) →
    env "tmp" = some (.ptr D.tmp.block D.tmp.off) →
    ∃ m' : Mem,
      FifoCallResult p "fifo_pop"
        [.var "src_slots" (STy.ptr STy.u32), .var "src_ctrl" (STy.ptr STy.u32),
         .var "src_cap" STy.u32, .var "tmp" (STy.ptr STy.u32)]
        "st" env m retTy rest k (.int 0) m' ∧
      R.rep D cap restQ m' ∧ wordAt m' D.tmp = some v ∧ v < 2 ^ 32 ∧
      WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint)
  pop_empty_call : ∀ (D : W2Placement) (cap : Nat) (m : Mem) (env : Env)
      (retTy : STy) (rest : SStmt) (k : SCont),
    R.rep D cap [] m →
    env "src_slots" = some (.ptr D.slots.block D.slots.off) →
    env "src_ctrl" = some (.ptr D.ctrl.block D.ctrl.off) →
    env "src_cap" = some (.int (cap : Int)) →
    env "tmp" = some (.ptr D.tmp.block D.tmp.off) →
    FifoCallResult p "fifo_pop"
      [.var "src_slots" (STy.ptr STy.u32), .var "src_ctrl" (STy.ptr STy.u32),
       .var "src_cap" STy.u32, .var "tmp" (STy.ptr STy.u32)]
      "st" env m retTy rest k (.int 2) m

structure FifoDestOps (p : Program) (R : FifoRep) where
  size_call : ∀ (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem)
      (env : Env) (retTy : STy) (rest : SStmt) (k : SCont),
    R.rep D cap q m →
    env "dst_ctrl" = some (.ptr D.ctrl.block D.ctrl.off) →
    env "dst_cap" = some (.int (cap : Int)) →
    FifoCallResult p "fifo_size"
      [.var "dst_ctrl" (STy.ptr STy.u32)]
      "sz" env m retTy rest k (.int (q.length : Int)) m
  push_ok_call : ∀ (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem)
      (env : Env) (retTy : STy) (rest : SStmt) (k : SCont) (w : Nat),
    R.rep D cap q m →
    env "dst_slots" = some (.ptr D.slots.block D.slots.off) →
    env "dst_ctrl" = some (.ptr D.ctrl.block D.ctrl.off) →
    env "dst_cap" = some (.int (cap : Int)) →
    env "tmp" = some (.ptr D.tmp.block D.tmp.off) →
    q.length < cap → wordAt m D.tmp = some w → w < 2 ^ 32 →
    ∃ m' : Mem,
      FifoCallResult p "fifo_push"
        [.var "dst_slots" (STy.ptr STy.u32), .var "dst_ctrl" (STy.ptr STy.u32),
         .var "dst_cap" STy.u32,
         .index (.var "tmp" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32]
        "st" env m retTy rest k (.int 0) m' ∧
      R.rep D cap (q ++ [w]) m' ∧
      WithinFootprint m m' (w2DataFootprint D)
  push_full_call : ∀ (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem)
      (env : Env) (retTy : STy) (rest : SStmt) (k : SCont) (w : Nat),
    R.rep D cap q m →
    env "dst_slots" = some (.ptr D.slots.block D.slots.off) →
    env "dst_ctrl" = some (.ptr D.ctrl.block D.ctrl.off) →
    env "dst_cap" = some (.int (cap : Int)) →
    env "tmp" = some (.ptr D.tmp.block D.tmp.off) →
    cap ≤ q.length → wordAt m D.tmp = some w → w < 2 ^ 32 →
    FifoCallResult p "fifo_push"
      [.var "dst_slots" (STy.ptr STy.u32), .var "dst_ctrl" (STy.ptr STy.u32),
       .var "dst_cap" STy.u32,
       .index (.var "tmp" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32]
      "st" env m retTy rest k (.int 1) m

structure FifoClientInterface (p : Program) where
  srcRep : FifoRep
  dstRep : FifoRep
  sourceOps : FifoSourceOps p srcRep
  destOps : FifoDestOps p dstRep

/-! ## Exact effect predicates -/

def w2InitEffect (R : FifoRep) (D : W2Placement) (cap : Nat)
    (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  args = w2InitArgs D cap ∧ w2Shape cap D ∧ D.toPlacement.Valid m ∧
    ((cap = 0 ∧ v = .int 3 ∧ m' = m) ∨
     (cap ≠ 0 ∧ cap < 2 ^ 31 ∧ v = .int 0 ∧ R.rep D cap [] m' ∧
        WithinFootprint m m' D.ctrl.footprint))

def w2SizeEffect (R : FifoRep) (D : W2Placement) (cap : Nat)
    (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  args = w2SizeArgs D ∧
    ∃ q : List Nat, R.rep D cap q m ∧ v = .int (q.length : Int) ∧ m' = m

def w2PushEffect (R : FifoRep) (D : W2Placement) (cap val : Nat)
    (m : Mem) (ret : Val) (m' : Mem) : Prop :=
  w2Shape cap D ∧ D.toPlacement.Valid m ∧ w2CtrlReadable D m ∧
    0 ≤ (val : Int) ∧ val < 2 ^ 32 ∧
    ((cap = 0 ∧ ret = .int 3 ∧ m' = m) ∨
     (cap ≠ 0 ∧ ∃ q : List Nat, R.rep D cap q m ∧
        let st := fifoPush cap q val;
        ret = .int (st.1.code : Int) ∧ R.rep D cap st.2 m' ∧
        WithinFootprint m m' (w2DataFootprint D) ∧
        (st.1 = .full ∨ st.1 = .badCapacity → m' = m)))

def w2PopEffect (R : FifoRep) (D : W2Placement) (cap : Nat)
    (m : Mem) (ret : Val) (m' : Mem) : Prop :=
  w2Shape cap D ∧ D.toPlacement.Valid m ∧ w2CtrlReadable D m ∧
    ((cap = 0 ∧ ret = .int 3 ∧ m' = m) ∨
     (cap ≠ 0 ∧ ∃ q : List Nat, R.rep D cap q m ∧
        match fifoPop cap q with
        | (.ok, some v0, rest) =>
              ret = .int 0 ∧ R.rep D cap rest m' ∧
              wordAt m' D.tmp = some v0 ∧
              WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint)
        | (.ok, none, _) => False
        | (.empty, _, _) => ret = .int 2 ∧ q = [] ∧ m' = m
        | (.badCapacity, _, _) => False
        | (.full, _, _) => False))

def w2TransferEffect (Rsrc Rdst : FifoRep) (D : W2ClientPlacement)
    (srcCap dstCap n : Nat) (args : List Val) (m : Mem)
    (v : Val) (m' : Mem) : Prop :=
  args = w2TransferArgs D srcCap dstCap n ∧
  D.WellFormed srcCap dstCap ∧ n < 2 ^ 32 ∧
  ∃ srcQ dstQ : List Nat,
    Rsrc.rep D.srcPlacement srcCap srcQ m ∧
    Rdst.rep D.dstPlacement dstCap dstQ m ∧
    let r := fifoTransfer srcCap dstCap n srcQ dstQ;
    v = .int (r.1 : Int) ∧
    Rsrc.rep D.srcPlacement srcCap r.2.1 m' ∧
    Rdst.rep D.dstPlacement dstCap r.2.2 m' ∧
    WithinFootprint m m' D.toPlacement.writeFootprint

/-! ## Contract input predicates and sequential contracts -/

set_option linter.unusedVariables false in
def FifoInitInput (R : FifoRep) (D : W2Placement) (cap : Nat)
    (args : List Val) (m : Mem) : Prop :=
  args = w2InitArgs D cap ∧ w2Shape cap D ∧ D.toPlacement.Valid m ∧
    (cap = 0 ∨ D.WellFormed cap)

def FifoSizeInput (R : FifoRep) (D : W2Placement) (cap : Nat)
    (args : List Val) (m : Mem) : Prop :=
  args = w2SizeArgs D ∧ ∃ q : List Nat, R.rep D cap q m

def FifoPushInput (R : FifoRep) (D : W2Placement) (cap val : Nat)
    (args : List Val) (m : Mem) : Prop :=
  args = w2PushArgs D cap val ∧ 0 ≤ (val : Int) ∧ val < 2 ^ 32 ∧
  w2Shape cap D ∧ D.toPlacement.Valid m ∧ w2CtrlReadable D m ∧
  (cap = 0 ∨ ∃ q : List Nat, R.rep D cap q m)

def FifoPopInput (R : FifoRep) (D : W2Placement) (cap : Nat)
    (args : List Val) (m : Mem) : Prop :=
  args = w2PopArgs D cap ∧ w2Shape cap D ∧ D.toPlacement.Valid m ∧
  w2CtrlReadable D m ∧
  (cap = 0 ∨ ∃ q : List Nat, R.rep D cap q m)

def FifoTransferInput (R : FifoRep) (D : W2ClientPlacement)
    (srcCap dstCap n : Nat) (args : List Val) (m : Mem) : Prop :=
  args = w2TransferArgs D srcCap dstCap n ∧ D.WellFormed srcCap dstCap ∧
  n < 2 ^ 32 ∧
  ∃ srcQ dstQ : List Nat,
    R.rep D.srcPlacement srcCap srcQ m ∧ R.rep D.dstPlacement dstCap dstQ m

def fifoInitContract (R : FifoRep) (D : W2Placement) (cap : Nat) : SequentialContract :=
  { pre := FifoInitInput R D cap
    post := fun args m v m' => w2InitEffect R D cap args m v m'
    footprint := D.ctrl.footprint, faults := [], assumptions := [] }

def fifoSizeContract (R : FifoRep) (D : W2Placement) (cap : Nat) : SequentialContract :=
  { pre := FifoSizeInput R D cap
    post := fun args m v m' => w2SizeEffect R D cap args m v m'
    footprint := Footprint.empty, faults := [], assumptions := [] }

def fifoPushContract (R : FifoRep) (D : W2Placement) (cap val : Nat) : SequentialContract :=
  { pre := FifoPushInput R D cap val
    post := fun args m v m' => w2PushEffect R D cap val m v m'
    footprint := w2DataFootprint D, faults := [], assumptions := [] }

def fifoPopContract (R : FifoRep) (D : W2Placement) (cap : Nat) : SequentialContract :=
  { pre := FifoPopInput R D cap
    post := fun args m v m' => w2PopEffect R D cap m v m'
    footprint := (w2DataFootprint D).union D.tmp.footprint, faults := [], assumptions := [] }

def fifoTransferContract (Rsrc Rdst : FifoRep) (D : W2ClientPlacement)
    (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat) : SequentialContract :=
  { pre := fun args m => args = w2TransferArgs D srcCap dstCap n ∧
      D.WellFormed srcCap dstCap ∧ n < 2 ^ 32 ∧
      Rsrc.rep D.srcPlacement srcCap srcQ0 m ∧ Rdst.rep D.dstPlacement dstCap dstQ0 m
    post := fun args m v m' =>
      let r := fifoTransfer srcCap dstCap n srcQ0 dstQ0
      v = .int (r.1 : Int) ∧ Rsrc.rep D.srcPlacement srcCap r.2.1 m' ∧
      Rdst.rep D.dstPlacement dstCap r.2.2 m' ∧ WithinFootprint m m' D.toPlacement.writeFootprint
    footprint := D.toPlacement.writeFootprint, faults := [], assumptions := [] }

/-! ## Package vocabulary -/

structure FifoPackage (p : Program) where
  rep : FifoRep
  sourceOps : FifoSourceOps p rep
  destOps : FifoDestOps p rep
  initVerified : ∀ D cap, Compare.Verified p "fifo_init" (fifoInitContract rep D cap)
  sizeVerified : ∀ D cap, Compare.Verified p "fifo_size" (fifoSizeContract rep D cap)
  pushVerified : ∀ D cap val, Compare.Verified p "fifo_push" (fifoPushContract rep D cap val)
  popVerified : ∀ D cap, Compare.Verified p "fifo_pop" (fifoPopContract rep D cap)
  transferVerified : ∀ D srcCap dstCap n srcQ0 dstQ0,
    Compare.Verified p "fifo_transfer"
      (fifoTransferContract rep rep D srcCap dstCap n srcQ0 dstQ0)

/-! ## Frozen generic client invariant, rank and relational definitions -/

def w2ClientLoopCond : SExpr :=
  SExpr.cmp SCmpOp.lt (SExpr.var "i" STy.u32) (SExpr.var "n" STy.u32)

def w2ClientLoopBody : SStmt :=
  SStmt.seq
    (SStmt.call "fifo_size" [SExpr.var "dst_ctrl" (STy.ptr STy.u32)]
      (some ("sz", STy.u32)))
    (SStmt.seq
      (SStmt.ite
        (SExpr.cmp SCmpOp.ge (SExpr.var "sz" STy.u32)
          (SExpr.var "dst_cap" STy.u32))
        (SStmt.ret (some (SExpr.var "i" STy.u32))) SStmt.skip)
      (SStmt.seq
        (SStmt.call "fifo_pop"
          [SExpr.var "src_slots" (STy.ptr STy.u32),
           SExpr.var "src_ctrl" (STy.ptr STy.u32),
           SExpr.var "src_cap" STy.u32,
           SExpr.var "tmp" (STy.ptr STy.u32)]
          (some ("st", STy.u32)))
        (SStmt.seq
          (SStmt.ite
            (SExpr.cmp SCmpOp.ne (SExpr.var "st" STy.u32)
              (SExpr.num 0 STy.int))
            (SStmt.ret (some (SExpr.var "i" STy.u32))) SStmt.skip)
          (SStmt.seq
            (SStmt.call "fifo_push"
              [SExpr.var "dst_slots" (STy.ptr STy.u32),
               SExpr.var "dst_ctrl" (STy.ptr STy.u32),
               SExpr.var "dst_cap" STy.u32,
               SExpr.index (SExpr.var "tmp" (STy.ptr STy.u32))
                 (SExpr.num 0 STy.int) STy.u32]
              (some ("st", STy.u32)))
            (SStmt.seq
              (SStmt.ite
                (SExpr.cmp SCmpOp.ne (SExpr.var "st" STy.u32)
                  (SExpr.num 0 STy.int))
                (SStmt.ret (some (SExpr.var "i" STy.u32))) SStmt.skip)
              (SStmt.assign (SLValue.var "i" STy.u32)
                (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
                  (SExpr.num 1 STy.int) STy.u32)))))))

def w2ClientLoopRest : SStmt :=
  SStmt.ret (some (SExpr.var "i" STy.u32))

def fifoClientInv (Rsrc Rdst : FifoRep) (D : W2ClientPlacement)
    (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat) (m0 : Mem)
    (i : Nat) (srcQ dstQ : List Nat) (env : Env) (m : Mem) : Prop :=
  i ≤ n ∧ n < 2 ^ 32 ∧ D.WellFormed srcCap dstCap ∧
  env "i" = some (.int (i : Int)) ∧
  env "src_slots" = some (.ptr D.srcSlots.block D.srcSlots.off) ∧
  env "src_ctrl" = some (.ptr D.srcCtrl.block D.srcCtrl.off) ∧
  env "src_cap" = some (.int (srcCap : Int)) ∧
  env "dst_slots" = some (.ptr D.dstSlots.block D.dstSlots.off) ∧
  env "dst_ctrl" = some (.ptr D.dstCtrl.block D.dstCtrl.off) ∧
  env "dst_cap" = some (.int (dstCap : Int)) ∧
  env "tmp" = some (.ptr D.tmp.block D.tmp.off) ∧
  env "n" = some (.int (n : Int)) ∧
  Rsrc.rep D.srcPlacement srcCap srcQ m ∧
  Rdst.rep D.dstPlacement dstCap dstQ m ∧
  (∃ pref : List Nat,
    srcQ0 = pref ++ srcQ ∧ dstQ = dstQ0 ++ pref ∧ pref.length = i) ∧
  (let r := fifoTransferAux (n - i) srcCap dstCap srcQ dstQ;
    fifoTransfer srcCap dstCap n srcQ0 dstQ0 = (r.1 + i, r.2.1, r.2.2)) ∧
  WithinFootprint m0 m D.toPlacement.writeFootprint

def fifoClientRank (n i : Nat) : Nat := n - i

private theorem w2_footprint_union_disjoint_left {A B C : Footprint}
    (hA : A.Disjoint C) (hB : B.Disjoint C) : (A.union B).Disjoint C := by
  intro l hl hc
  rw [Footprint.mem_union] at hl
  rcases hl with hl | hl
  · exact hA l hl hc
  · exact hB l hl hc

private theorem w2_dataFootprint_src (D : W2ClientPlacement) :
    w2DataFootprint D.srcPlacement = D.srcSlots.footprint.union D.srcCtrl.footprint := rfl

private theorem w2_dataFootprint_dst (D : W2ClientPlacement) :
    w2DataFootprint D.dstPlacement = D.dstSlots.footprint.union D.dstCtrl.footprint := rfl

private theorem w2_src_tmp_disjoint_dst {D : W2ClientPlacement} {srcCap dstCap : Nat}
    (hD : D.WellFormed srcCap dstCap) :
    ((w2DataFootprint D.srcPlacement).union D.tmp.footprint).Disjoint
      (w2DataFootprint D.dstPlacement) := by
  unfold W2ClientPlacement.WellFormed at hD
  rcases hD with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
  have hSS : D.srcSlots.footprint.Disjoint (w2DataFootprint D.dstPlacement) := by
    intro l hl hd
    rw [w2_dataFootprint_dst, Footprint.mem_union] at hd
    rcases hd with hd | hd
    · exact h16 l hl hd
    · exact h17 l hl hd
  have hSC : D.srcCtrl.footprint.Disjoint (w2DataFootprint D.dstPlacement) := by
    intro l hl hd
    rw [w2_dataFootprint_dst, Footprint.mem_union] at hd
    rcases hd with hd | hd
    · exact h19 l hl hd
    · exact h20 l hl hd
  have hT : D.tmp.footprint.Disjoint (w2DataFootprint D.dstPlacement) := by
    intro l hl hd
    rw [w2_dataFootprint_dst, Footprint.mem_union] at hd
    rcases hd with hd | hd
    · exact (h23 l hd) hl
    · exact (h24 l hd) hl
  exact w2_footprint_union_disjoint_left
    (w2_footprint_union_disjoint_left hSS hSC) hT

private theorem w2_dst_disjoint_src {D : W2ClientPlacement} {srcCap dstCap : Nat}
    (hD : D.WellFormed srcCap dstCap) :
    (w2DataFootprint D.dstPlacement).Disjoint (w2DataFootprint D.srcPlacement) := by
  unfold W2ClientPlacement.WellFormed at hD
  rcases hD with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
  have hDS : D.dstSlots.footprint.Disjoint (w2DataFootprint D.srcPlacement) := by
    intro l hl hsrc
    rw [w2_dataFootprint_src, Footprint.mem_union] at hsrc
    rcases hsrc with hsrc | hsrc
    · exact (h16 l hsrc) hl
    · exact (h19 l hsrc) hl
  have hDC : D.dstCtrl.footprint.Disjoint (w2DataFootprint D.srcPlacement) := by
    intro l hl hsrc
    rw [w2_dataFootprint_src, Footprint.mem_union] at hsrc
    rcases hsrc with hsrc | hsrc
    · exact (h17 l hsrc) hl
    · exact (h20 l hsrc) hl
  exact w2_footprint_union_disjoint_left hDS hDC

private theorem w2Client_writeFootprint_decomp (D : W2ClientPlacement) :
    D.toPlacement.writeFootprint =
      ((D.srcSlots.footprint.union D.srcCtrl.footprint).union
        (D.dstSlots.footprint.union D.dstCtrl.footprint)).union D.tmp.footprint := by
  simp only [W2ClientPlacement.toPlacement, Placement.writeFootprint, regionsFootprint,
    Footprint.union, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_assoc, List.append_nil]

private theorem w2Client_src_tmp_subset_write (D : W2ClientPlacement) :
    FootprintSubset ((w2DataFootprint D.srcPlacement).union D.tmp.footprint)
      D.toPlacement.writeFootprint := by
  intro l hl
  rw [w2Client_writeFootprint_decomp]
  rw [Footprint.mem_union] at hl
  rw [Footprint.mem_union]
  rcases hl with hls | ht
  · left
    exact (Footprint.mem_union (w2DataFootprint D.srcPlacement)
      (w2DataFootprint D.dstPlacement) l).mpr (Or.inl hls)
  · right
    exact ht

private theorem w2Client_dst_subset_write (D : W2ClientPlacement) :
    FootprintSubset (w2DataFootprint D.dstPlacement) D.toPlacement.writeFootprint := by
  intro l hl
  rw [w2Client_writeFootprint_decomp]
  rw [Footprint.mem_union]
  left
  exact (Footprint.mem_union (w2DataFootprint D.srcPlacement)
    (w2DataFootprint D.dstPlacement) l).mpr (Or.inr hl)

private theorem w2_norm_eq {x : Int} (h0 : 0 ≤ x) (hlt : x < (2 : Int) ^ 32) :
    Sealean.Val.normalize 32 x = x := Int.emod_eq_of_lt h0 hlt

private theorem w2_pow32_nat {x : Nat} (h : x < 2 ^ 32) : (x : Int) < (2 : Int) ^ 32 := by
  have hpow : ((2 : Int) ^ 32) = ((2 ^ 32 : Nat) : Int) := by decide
  rw [hpow]
  exact Int.ofNat_lt.mpr h

private theorem w2_norm_nat {x : Nat} (h : x < 2 ^ 32) :
    Sealean.Val.normalize 32 (x : Int) = (x : Int) :=
  w2_norm_eq (Int.natCast_nonneg x) (w2_pow32_nat h)

private theorem w2_cast_u32_u32_norm (x : Int) :
    castVal STy.u32 STy.u32 (.int x) =
      .ok (.int (Sealean.Val.normalize 32 x)) := by
  simp [castVal, STy.target, Sealean.Val.cast, Sealean.Ty.interpret,
    Sealean.Ty.isSigned, Sealean.Ty.isInteger, Sealean.Val.normalize]

private theorem w2_cast_u32_u32_range {x : Int} (h0 : 0 ≤ x)
    (hlt : x < (2 : Int) ^ 32) :
    castVal STy.u32 STy.u32 (.int x) = .ok (.int x) := by
  rw [w2_cast_u32_u32_norm x, w2_norm_eq h0 hlt]

private theorem w2_cast_int_u32_one :
    castVal STy.int STy.u32 (.int 1) = .ok (.int 1) := by
  simp [castVal, STy.target, Sealean.Val.cast, Sealean.Ty.interpret,
    Sealean.Ty.isSigned, Sealean.Ty.isInteger, Sealean.Ty.bitWidth,
    Sealean.Val.signedValue, Sealean.Val.normalize]

private theorem w2_evalExpr_i_add_one {env : Env} {m : Mem} {i : Nat}
    (henv : env "i" = some (.int (i : Int))) (hlt : i + 1 < 2 ^ 32) :
    Sealean.C.Source.evalExpr env m
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32) =
      .ok (.int ((i + 1 : Nat) : Int)) := by
  have ha : Sealean.C.Source.evalExpr env m (.var "i" STy.u32) = .ok (.int (i : Int)) := by
    simp [Sealean.C.Source.evalExpr, henv]
  have hb : Sealean.C.Source.evalExpr env m (.num 1 STy.int) = .ok (.int 1) := rfl
  rw [Sealean.C.Source.Fragment.frag_evalExpr_arith (op := SArithOp.add)
    (a := .var "i" STy.u32) (b := .num 1 STy.int) (t := STy.u32)
    (va := .int (i : Int)) (vb := .int 1) ha hb]
  have hca : castVal (SExpr.var "i" STy.u32).ty STy.u32 (.int (i : Int)) = .ok (.int (i : Int)) :=
    w2_cast_u32_u32_range (x := (i : Int)) (Int.natCast_nonneg i) (w2_pow32_nat (by omega))
  have hcb : castVal (SExpr.num 1 STy.int).ty STy.u32 (.int 1) = .ok (.int 1) :=
    w2_cast_int_u32_one
  rw [hca, hcb]
  have hni := w2_norm_nat (show i < 2 ^ 32 by omega)
  have h1norm : Sealean.Val.normalize 32 (1 : Int) = 1 :=
    w2_norm_eq (by decide) (by decide)
  simp [arithOpToVal, STy.target, Sealean.Val.arith, Sealean.Ty.interpret,
    Sealean.Ty.isSigned, Sealean.Val.ofSigned, hni, h1norm]
  have hEq : (i : Int) + 1 = ((i + 1 : Nat) : Int) := by omega
  rw [hEq, w2_norm_nat hlt]

private theorem w2_evalCond_loop {env : Env} {m : Mem} {i n : Nat}
    (hi : env "i" = some (.int (i : Int))) (hnv : env "n" = some (.int (n : Int)))
    (hi32 : i < 2 ^ 32) (hn32 : n < 2 ^ 32) :
    Sealean.C.Source.evalCond env m w2ClientLoopCond = .ok (decide (i < n)) := by
  unfold w2ClientLoopCond
  have ha : Sealean.C.Source.evalExpr env m (.var "i" STy.u32) = .ok (.int (i : Int)) := by
    simp [Sealean.C.Source.evalExpr, hi]
  have hb : Sealean.C.Source.evalExpr env m (.var "n" STy.u32) = .ok (.int (n : Int)) := by
    simp [Sealean.C.Source.evalExpr, hnv]
  have hcmp := Sealean.C.Source.Fragment.frag_evalExpr_cmp (env := env) (m := m)
    (op := SCmpOp.lt) (a := .var "i" STy.u32) (b := .var "n" STy.u32)
    (tc := STy.u32) (va := .int (i : Int)) (vb := .int (n : Int)) rfl ha hb
  unfold Sealean.C.Source.evalCond
  rw [hcmp]
  have hca : castVal (SExpr.var "i" STy.u32).ty STy.u32 (.int (i : Int)) = .ok (.int (i : Int)) :=
    w2_cast_u32_u32_range (x := (i : Int)) (Int.natCast_nonneg i) (w2_pow32_nat hi32)
  have hcb : castVal (SExpr.var "n" STy.u32).ty STy.u32 (.int (n : Int)) = .ok (.int (n : Int)) :=
    w2_cast_u32_u32_range (x := (n : Int)) (Int.natCast_nonneg n) (w2_pow32_nat hn32)
  rw [hca, hcb]
  simp [cmpOpToVal, STy.target, Sealean.Val.compare, Sealean.Ty.interpret,
    Sealean.Ty.isSigned, Sealean.Val.truthy, w2_norm_nat hi32, w2_norm_nat hn32]

private theorem w2_evalCond_st_ne {env : Env} {m : Mem} {z : Int}
    (hst : env "st" = some (.int z)) (h0 : 0 ≤ z) (hlt : z < (2 : Int) ^ 32) :
    Sealean.C.Source.evalCond env m
      (SExpr.cmp SCmpOp.ne (SExpr.var "st" STy.u32) (SExpr.num 0 STy.int)) =
      .ok (decide (z ≠ 0)) := by
  have ha : Sealean.C.Source.evalExpr env m (.var "st" STy.u32) = .ok (.int z) := by
    simp [Sealean.C.Source.evalExpr, hst]
  have hb : Sealean.C.Source.evalExpr env m (.num 0 STy.int) = .ok (.int 0) := rfl
  have hcmp := Sealean.C.Source.Fragment.frag_evalExpr_cmp (env := env) (m := m)
    (op := SCmpOp.ne) (a := .var "st" STy.u32) (b := .num 0 STy.int)
    (tc := STy.u32) (va := .int z) (vb := .int 0) rfl ha hb
  unfold Sealean.C.Source.evalCond
  rw [hcmp]
  have hca : castVal (SExpr.var "st" STy.u32).ty STy.u32 (.int z) = .ok (.int z) :=
    w2_cast_u32_u32_range h0 hlt
  have hcb : castVal (SExpr.num 0 STy.int).ty STy.u32 (.int 0) = .ok (.int 0) := rfl
  rw [hca, hcb]
  simp [cmpOpToVal, Sealean.Val.compare, Sealean.Ty.interpret,
    Sealean.Ty.isSigned, Sealean.Val.truthy]

private theorem w2_evalCond_ge {env : Env} {m : Mem} {sz cap : Nat}
    (hsz : env "sz" = some (.int (sz : Int)))
    (hcap : env "dst_cap" = some (.int (cap : Int)))
    (hsz32 : sz < 2 ^ 32) (hcap32 : cap < 2 ^ 32) :
    Sealean.C.Source.evalCond env m
      (SExpr.cmp SCmpOp.ge (SExpr.var "sz" STy.u32) (SExpr.var "dst_cap" STy.u32)) =
      .ok (decide (cap ≤ sz)) := by
  have ha : Sealean.C.Source.evalExpr env m (.var "sz" STy.u32) = .ok (.int (sz : Int)) := by
    simp [Sealean.C.Source.evalExpr, hsz]
  have hb : Sealean.C.Source.evalExpr env m (.var "dst_cap" STy.u32) = .ok (.int (cap : Int)) := by
    simp [Sealean.C.Source.evalExpr, hcap]
  have hcmp := Sealean.C.Source.Fragment.frag_evalExpr_cmp (env := env) (m := m)
    (op := SCmpOp.ge) (a := .var "sz" STy.u32) (b := .var "dst_cap" STy.u32)
    (tc := STy.u32) (va := .int (sz : Int)) (vb := .int (cap : Int)) rfl ha hb
  unfold Sealean.C.Source.evalCond
  rw [hcmp]
  have hca : castVal (SExpr.var "sz" STy.u32).ty STy.u32 (.int (sz : Int)) = .ok (.int (sz : Int)) :=
    w2_cast_u32_u32_range (x := (sz : Int)) (Int.natCast_nonneg sz) (w2_pow32_nat hsz32)
  have hcb : castVal (SExpr.var "dst_cap" STy.u32).ty STy.u32 (.int (cap : Int)) = .ok (.int (cap : Int)) :=
    w2_cast_u32_u32_range (x := (cap : Int)) (Int.natCast_nonneg cap) (w2_pow32_nat hcap32)
  rw [hca, hcb]
  simp [cmpOpToVal, STy.target, Sealean.Val.compare, Sealean.Ty.interpret,
    Sealean.Ty.isSigned, Sealean.Val.truthy, w2_norm_nat hsz32, w2_norm_nat hcap32]

private theorem w2Client_bind_env (D : W2ClientPlacement) (srcCap dstCap n : Nat) :
    let env := Sealean.C.Source.bindParams w2ClientParams (w2TransferArgs D srcCap dstCap n)
    env "src_slots" = some (.ptr D.srcSlots.block D.srcSlots.off) ∧
    env "src_ctrl" = some (.ptr D.srcCtrl.block D.srcCtrl.off) ∧
    env "src_cap" = some (.int (srcCap : Int)) ∧
    env "dst_slots" = some (.ptr D.dstSlots.block D.dstSlots.off) ∧
    env "dst_ctrl" = some (.ptr D.dstCtrl.block D.dstCtrl.off) ∧
    env "dst_cap" = some (.int (dstCap : Int)) ∧
    env "tmp" = some (.ptr D.tmp.block D.tmp.off) ∧
    env "n" = some (.int (n : Int)) := by
  simp only [Sealean.C.Source.bindParams, w2ClientParams, w2TransferArgs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

private def w2CSizeCall : SStmt :=
  SStmt.call "fifo_size" [SExpr.var "dst_ctrl" (STy.ptr STy.u32)] (some ("sz", STy.u32))

private def w2CSizeFull : SStmt :=
  SStmt.ite (SExpr.cmp SCmpOp.ge (SExpr.var "sz" STy.u32) (SExpr.var "dst_cap" STy.u32))
    (SStmt.ret (some (SExpr.var "i" STy.u32))) SStmt.skip

private def w2CPopCall : SStmt :=
  SStmt.call "fifo_pop"
    [SExpr.var "src_slots" (STy.ptr STy.u32), SExpr.var "src_ctrl" (STy.ptr STy.u32),
     SExpr.var "src_cap" STy.u32, SExpr.var "tmp" (STy.ptr STy.u32)]
    (some ("st", STy.u32))

private def w2CPopFail : SStmt :=
  SStmt.ite (SExpr.cmp SCmpOp.ne (SExpr.var "st" STy.u32) (SExpr.num 0 STy.int))
    (SStmt.ret (some (SExpr.var "i" STy.u32))) SStmt.skip

private def w2CPushCall : SStmt :=
  SStmt.call "fifo_push"
    [SExpr.var "dst_slots" (STy.ptr STy.u32), SExpr.var "dst_ctrl" (STy.ptr STy.u32),
     SExpr.var "dst_cap" STy.u32,
     SExpr.index (SExpr.var "tmp" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32]
    (some ("st", STy.u32))

private def w2CPushFail : SStmt :=
  SStmt.ite (SExpr.cmp SCmpOp.ne (SExpr.var "st" STy.u32) (SExpr.num 0 STy.int))
    (SStmt.ret (some (SExpr.var "i" STy.u32))) SStmt.skip

private def w2CInc : SStmt :=
  SStmt.assign (SLValue.var "i" STy.u32)
    (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)

private def w2CPushSeq : SStmt := SStmt.seq w2CPushFail w2CInc

private def w2CPushCallSeq : SStmt := SStmt.seq w2CPushCall w2CPushSeq

private def w2CPopFailSeq : SStmt := SStmt.seq w2CPopFail w2CPushCallSeq

private def w2CPopCallSeq : SStmt := SStmt.seq w2CPopCall w2CPopFailSeq

private def w2CSizeFullSeq : SStmt := SStmt.seq w2CSizeFull w2CPopCallSeq

private theorem w2_resumeRet_seq_loop {env : Env} {m : Mem} {p : Program}
    {retTy : STy} {b : SStmt} {v : Val} :
    SResumeRet env m p retTy
      (SCont.seq b (SCont.loop w2ClientLoopCond w2ClientLoopBody
        (SCont.seq w2ClientLoopRest SCont.stop))) v (.ret v m) :=
  SResumeRet.seq (SResumeRet.loop (SResumeRet.seq (SResumeRet.stop v)))

private theorem w2_runN_append {s s' : SState} {n : Nat}
    (h : SRunN s n (.step s')) {n' : Nat} {o : SOutcome}
    (h' : SRunN s' n' o) : SRunN s (n + n') o := by
  have general : ∀ (s : SState) (n : Nat) (o' : SOutcome),
      SRunN s n o' → ∀ (s' : SState) (n' : Nat) (o : SOutcome),
      o' = .step s' → SRunN s' n' o → SRunN s (n + n') o := by
    intro s n o' hrun
    induction hrun with
    | zero s =>
        intro s' n' o heq h'
        cases heq
        simpa using h'
    | ret hstep =>
        intro s' n' o heq h'
        cases heq
    | fault hstep =>
        intro s' n' o heq h'
        cases heq
    | step hstep ht ih =>
        intro s' n' o heq h'
        subst heq
        have hrec := ih s' n' o rfl h'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using SRunN.step hstep hrec
  exact general s n (.step s') h s' n' o rfl h'

private theorem w2_SHaltsTo_append_run {s s' : SState} {n : Nat} {o : SOutcome}
    (hrun : SRunN s n (.step s')) (h : SHaltsTo s' o) : SHaltsTo s o := by
  cases h with
  | ret h' => exact SHaltsTo.ret (w2_runN_append hrun h')
  | fault h' => exact SHaltsTo.fault (w2_runN_append hrun h')

private theorem w2Client_wellFormed_bounds {D : W2ClientPlacement} {srcCap dstCap : Nat}
    (h : D.WellFormed srcCap dstCap) :
    0 < srcCap ∧ srcCap < 2 ^ 31 ∧ 0 < dstCap ∧ dstCap < 2 ^ 31 := by
  unfold W2ClientPlacement.WellFormed at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private theorem w2_client_rest_halts {p : Program} {env : Env} {m : Mem} {i : Nat}
    (hi : env "i" = some (.int (i : Int))) (hi32 : i < 2 ^ 32) :
    SHaltsTo ⟨env, m, p, STy.u32, w2ClientLoopRest, SCont.stop⟩
      (.ret (.int (i : Int)) m) := by
  have hevalI : Sealean.C.Source.evalExpr env m (.var "i" STy.u32) =
      .ok (.int (i : Int)) := by
    simp [Sealean.C.Source.evalExpr, hi]
  have hcastI : castVal STy.u32 STy.u32 (.int (i : Int)) = .ok (.int (i : Int)) :=
    w2_cast_u32_u32_range (Int.natCast_nonneg i) (w2_pow32_nat hi32)
  have hretStep : SStep ⟨env, m, p, STy.u32, w2ClientLoopRest, SCont.stop⟩
      (.ret (.int (i : Int)) m) :=
    SStep.retSome (v := .int (i : Int)) (v' := .int (i : Int))
      hevalI hcastI (SResumeRet.stop (.int (i : Int)))
  exact SHaltsTo.ret (SRunN.ret hretStep)

private theorem w2_run_of_halts {p : Program} {entry : String}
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

private theorem fifo_client_body_halts
    (p : Program) (I : FifoClientInterface p)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m0 : Mem)
    (env : Env) (mem : Mem) (i : Nat) (srcQ dstQ : List Nat)
    (hinv : fifoClientInv I.srcRep I.dstRep D srcCap dstCap n srcQ0 dstQ0 m0 i srcQ dstQ env mem)
    (hilt : i < n) :
    ∃ v m', SHaltsTo ⟨env, mem, p, STy.u32, w2ClientLoopBody,
        SCont.loop w2ClientLoopCond w2ClientLoopBody
          (SCont.seq w2ClientLoopRest SCont.stop)⟩ (.ret v m') ∧
      v = .int ((fifoTransfer srcCap dstCap n srcQ0 dstQ0).1 : Int) ∧
      I.srcRep.rep D.srcPlacement srcCap
        (fifoTransfer srcCap dstCap n srcQ0 dstQ0).2.1 m' ∧
      I.dstRep.rep D.dstPlacement dstCap
        (fifoTransfer srcCap dstCap n srcQ0 dstQ0).2.2 m' ∧
      WithinFootprint m0 m' D.toPlacement.writeFootprint := by
  suffices h : ∀ (r : Nat) (env : Env) (mem : Mem) (i : Nat)
      (srcQ dstQ : List Nat),
      fifoClientRank n i = r →
      fifoClientInv I.srcRep I.dstRep D srcCap dstCap n srcQ0 dstQ0 m0 i srcQ dstQ env mem →
      i < n →
      ∃ v m', SHaltsTo ⟨env, mem, p, STy.u32, w2ClientLoopBody,
          SCont.loop w2ClientLoopCond w2ClientLoopBody
            (SCont.seq w2ClientLoopRest SCont.stop)⟩ (.ret v m') ∧
        v = .int ((fifoTransfer srcCap dstCap n srcQ0 dstQ0).1 : Int) ∧
        I.srcRep.rep D.srcPlacement srcCap
          (fifoTransfer srcCap dstCap n srcQ0 dstQ0).2.1 m' ∧
        I.dstRep.rep D.dstPlacement dstCap
          (fifoTransfer srcCap dstCap n srcQ0 dstQ0).2.2 m' ∧
        WithinFootprint m0 m' D.toPlacement.writeFootprint from by
    exact h (fifoClientRank n i) env mem i srcQ dstQ rfl hinv hilt
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
      intro env mem i srcQ dstQ hrank hinv hilt
      rcases hinv with ⟨hile, hn32, hD', hiEnv, hsrcSlots, hsrcCtrl, hsrcCap,
        hdstSlots, hdstCtrl, hdstCap, htmp, hnEnv, hsrcRep, hdstRep, hprefix,
        hdecomp, hfp0⟩
      have hi32 : i < 2 ^ 32 := by omega
      obtain ⟨hsrcPos, hsrcLt, hdstPos, hdstLt⟩ := w2Client_wellFormed_bounds hD'
      have hsrcCapNe : srcCap ≠ 0 := by omega
      have hdstCapNe : dstCap ≠ 0 := by omega
      obtain ⟨_, _, hdstQLe⟩ := I.dstRep.shape D.dstPlacement dstCap dstQ mem hdstRep
      have hdstLen32 : dstQ.length < 2 ^ 32 := by omega
      have hdstCap32 : dstCap < 2 ^ 32 := by omega
      let retTy : STy := STy.u32
      let K0 : SCont := SCont.loop w2ClientLoopCond w2ClientLoopBody
        (SCont.seq w2ClientLoopRest SCont.stop)
      let s0 : SState := ⟨env, mem, p, retTy, w2ClientLoopBody, K0⟩
      let s1 : SState := ⟨env, mem, p, retTy, w2CSizeCall,
        SCont.seq w2CSizeFullSeq K0⟩
      have hstep0 : SStep s0 (.step s1) := SStep.seqStep
      have hsizeCall : FifoCallResult p "fifo_size"
          [SExpr.var "dst_ctrl" (STy.ptr STy.u32)] "sz" env mem retTy
          w2CSizeFullSeq K0 (.int (dstQ.length : Int)) mem :=
        I.destOps.size_call D.dstPlacement dstCap dstQ mem env retTy
          w2CSizeFullSeq K0 hdstRep
          (by simp [W2ClientPlacement.dstPlacement, hdstCtrl])
          (by simpa [W2ClientPlacement.dstPlacement] using hdstCap)
      obtain ⟨nSize, hrunSize⟩ := hsizeCall
      let envSz : Env := Env.update env "sz" (.int (dstQ.length : Int))
      let sAfterSize : SState := ⟨envSz, mem, p, retTy, w2CSizeFullSeq, K0⟩
      have hrun1 : SRunN s0 (1 + nSize) (.step sAfterSize) :=
        w2_runN_append (SRunN.step hstep0 (SRunN.zero _)) hrunSize
      let Ksize : SCont := SCont.seq w2CPopCallSeq K0
      let sSizeFull : SState := ⟨envSz, mem, p, retTy, w2CSizeFull, Ksize⟩
      have hstep1 : SStep sAfterSize (.step sSizeFull) := SStep.seqStep
      have hrun2 : SRunN s0 ((1 + nSize) + 1) (.step sSizeFull) :=
        w2_runN_append hrun1 (SRunN.step hstep1 (SRunN.zero _))
      have hszEnv : envSz "sz" = some (.int (dstQ.length : Int)) := by
        simp [envSz, Env.update]
      have hcapEnvSz : envSz "dst_cap" = some (.int (dstCap : Int)) := by
        simp [envSz, Env.update, hdstCap]
      have hcondSize : Sealean.C.Source.evalCond envSz mem
          (SExpr.cmp SCmpOp.ge (SExpr.var "sz" STy.u32) (SExpr.var "dst_cap" STy.u32)) =
          .ok (decide (dstCap ≤ dstQ.length)) :=
        w2_evalCond_ge hszEnv hcapEnvSz hdstLen32 hdstCap32
      by_cases hfull : dstCap ≤ dstQ.length
      · have hdecTrue : decide (dstCap ≤ dstQ.length) = true :=
          decide_eq_true_iff.mpr hfull
        have hcondSizeT : Sealean.C.Source.evalCond envSz mem
            (SExpr.cmp SCmpOp.ge (SExpr.var "sz" STy.u32) (SExpr.var "dst_cap" STy.u32)) =
            .ok true := by
          rw [hcondSize, hdecTrue]
        let sRetFull : SState := ⟨envSz, mem, p, retTy,
          SStmt.ret (some (SExpr.var "i" STy.u32)), Ksize⟩
        have hstepIte : SStep sSizeFull (.step sRetFull) := SStep.iteTrue hcondSizeT
        have hrun3 : SRunN s0 (((1 + nSize) + 1) + 1) (.step sRetFull) :=
          w2_runN_append hrun2 (SRunN.step hstepIte (SRunN.zero _))
        have hiEnvSz : envSz "i" = some (.int (i : Int)) := by
          simp [envSz, Env.update, hiEnv]
        have hevalI : Sealean.C.Source.evalExpr envSz mem (.var "i" STy.u32) =
            .ok (.int (i : Int)) := by
          simp [Sealean.C.Source.evalExpr, hiEnvSz]
        have hcastI : castVal STy.u32 STy.u32 (.int (i : Int)) = .ok (.int (i : Int)) :=
          w2_cast_u32_u32_range (Int.natCast_nonneg i) (w2_pow32_nat hi32)
        have hretStep : SStep sRetFull (.ret (.int (i : Int)) mem) :=
          SStep.retSome (v := .int (i : Int)) (v' := .int (i : Int)) hevalI hcastI
            (w2_resumeRet_seq_loop (b := w2CPopCallSeq) (v := .int (i : Int)))
        have hrun4 : SRunN s0 ((((1 + nSize) + 1) + 1) + 1)
            (.ret (.int (i : Int)) mem) :=
          w2_runN_append hrun3 (SRunN.ret hretStep)
        have hdecEq : fifoTransfer srcCap dstCap n srcQ0 dstQ0 = (i, srcQ, dstQ) := by
          have hdec := hdecomp
          rw [fifoTransferAux_full_dst hfull] at hdec
          simpa using hdec
        refine ⟨.int (i : Int), mem, SHaltsTo.ret hrun4, ?_, ?_, ?_, ?_⟩
        · simpa [hdecEq]
        · simpa [hdecEq] using hsrcRep
        · simpa [hdecEq] using hdstRep
        · simpa [hdecEq] using hfp0
      · have hnotFull : ¬ dstCap ≤ dstQ.length := hfull
        have hltLen : dstQ.length < dstCap := by omega
        have hdecFalse : decide (dstCap ≤ dstQ.length) = false :=
          decide_eq_false_iff_not.mpr hnotFull
        have hcondSizeF : Sealean.C.Source.evalCond envSz mem
            (SExpr.cmp SCmpOp.ge (SExpr.var "sz" STy.u32) (SExpr.var "dst_cap" STy.u32)) =
            .ok false := by
          rw [hcondSize, hdecFalse]
        let sSkipSize : SState := ⟨envSz, mem, p, retTy, SStmt.skip, Ksize⟩
        have hstepIteF : SStep sSizeFull (.step sSkipSize) := SStep.iteFalse hcondSizeF
        have hrun3 : SRunN s0 (((1 + nSize) + 1) + 1) (.step sSkipSize) :=
          w2_runN_append hrun2 (SRunN.step hstepIteF (SRunN.zero _))
        let sPopSeq : SState := ⟨envSz, mem, p, retTy, w2CPopCallSeq, K0⟩
        have hstepSkip : SStep sSkipSize (.step sPopSeq) := SStep.skipStep SResume.seq
        have hrun4 : SRunN s0 ((((1 + nSize) + 1) + 1) + 1) (.step sPopSeq) :=
          w2_runN_append hrun3 (SRunN.step hstepSkip (SRunN.zero _))
        let Kpop : SCont := SCont.seq w2CPopFailSeq K0
        let sPopCall : SState := ⟨envSz, mem, p, retTy, w2CPopCall, Kpop⟩
        have hstepPopSeq : SStep sPopSeq (.step sPopCall) := SStep.seqStep
        have hrun5 : SRunN s0 (((((1 + nSize) + 1) + 1) + 1) + 1)
            (.step sPopCall) :=
          w2_runN_append hrun4 (SRunN.step hstepPopSeq (SRunN.zero _))
        cases srcQ with
        | nil =>
            have hpopEmpty : FifoCallResult p "fifo_pop"
                [SExpr.var "src_slots" (STy.ptr STy.u32),
                 SExpr.var "src_ctrl" (STy.ptr STy.u32),
                 SExpr.var "src_cap" STy.u32,
                 SExpr.var "tmp" (STy.ptr STy.u32)]
                "st" envSz mem retTy w2CPopFailSeq K0 (.int 2) mem :=
              I.sourceOps.pop_empty_call D.srcPlacement srcCap mem envSz retTy
                w2CPopFailSeq K0 hsrcRep
                (by simp [envSz, Env.update, W2ClientPlacement.srcPlacement, hsrcSlots])
                (by simp [envSz, Env.update, W2ClientPlacement.srcPlacement, hsrcCtrl])
                (by simpa [envSz, Env.update] using hsrcCap)
                (by simp [envSz, Env.update, W2ClientPlacement.srcPlacement, htmp])
            obtain ⟨nPop, hrunPop⟩ := hpopEmpty
            let envSt2 : Env := Env.update envSz "st" (.int 2)
            let sAfterPop : SState := ⟨envSt2, mem, p, retTy, w2CPopFailSeq, K0⟩
            have hrunPopAll : SRunN s0
                ((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) (.step sAfterPop) :=
              w2_runN_append hrun5 hrunPop
            let KpopFail : SCont := SCont.seq w2CPushCallSeq K0
            let sPopFail : SState := ⟨envSt2, mem, p, retTy, w2CPopFail, KpopFail⟩
            have hstepPopFailSeq : SStep sAfterPop (.step sPopFail) := SStep.seqStep
            have hrun6 : SRunN s0
                (((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) + 1)
                (.step sPopFail) :=
              w2_runN_append hrunPopAll (SRunN.step hstepPopFailSeq (SRunN.zero _))
            have hstEnv2 : envSt2 "st" = some (.int 2) := by
              simp [envSt2, Env.update]
            have hcondPopFail : Sealean.C.Source.evalCond envSt2 mem
                (SExpr.cmp SCmpOp.ne (SExpr.var "st" STy.u32) (SExpr.num 0 STy.int)) =
                .ok true := by
              have h := w2_evalCond_st_ne (env := envSt2) (m := mem) (z := 2)
                hstEnv2 (by decide) (by decide)
              have hd : decide ((2 : Int) ≠ 0) = true := by decide
              rw [h, hd]
            let sRetPopEmpty : SState := ⟨envSt2, mem, p, retTy,
              SStmt.ret (some (SExpr.var "i" STy.u32)), KpopFail⟩
            have hstepItePop : SStep sPopFail (.step sRetPopEmpty) :=
              SStep.iteTrue hcondPopFail
            have hrun7 : SRunN s0
                ((((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) + 1) + 1)
                (.step sRetPopEmpty) :=
              w2_runN_append hrun6 (SRunN.step hstepItePop (SRunN.zero _))
            have hiEnvSt2 : envSt2 "i" = some (.int (i : Int)) := by
              simp [envSt2, envSz, Env.update, hiEnv]
            have hevalI : Sealean.C.Source.evalExpr envSt2 mem (.var "i" STy.u32) =
                .ok (.int (i : Int)) := by
              simp [Sealean.C.Source.evalExpr, hiEnvSt2]
            have hcastI : castVal STy.u32 STy.u32 (.int (i : Int)) = .ok (.int (i : Int)) :=
              w2_cast_u32_u32_range (Int.natCast_nonneg i) (w2_pow32_nat hi32)
            have hretStep : SStep sRetPopEmpty (.ret (.int (i : Int)) mem) :=
              SStep.retSome (v := .int (i : Int)) (v' := .int (i : Int)) hevalI hcastI
                (w2_resumeRet_seq_loop (b := w2CPushCallSeq) (v := .int (i : Int)))
            have hrun8 : SRunN s0
                (((((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) + 1) + 1) + 1)
                (.ret (.int (i : Int)) mem) :=
              w2_runN_append hrun7 (SRunN.ret hretStep)
            have hdecEq : fifoTransfer srcCap dstCap n srcQ0 dstQ0 = (i, [], dstQ) := by
              have hdec := hdecomp
              rw [fifoTransferAux_empty_src] at hdec
              simpa using hdec
            refine ⟨.int (i : Int), mem, SHaltsTo.ret hrun8, ?_, ?_, ?_, ?_⟩
            · simpa [hdecEq]
            · simpa [hdecEq] using hsrcRep
            · simpa [hdecEq] using hdstRep
            · simpa [hdecEq] using hfp0
        | cons v restQ =>
            have hpopOk : ∃ m' : Mem,
                FifoCallResult p "fifo_pop"
                  [SExpr.var "src_slots" (STy.ptr STy.u32),
                   SExpr.var "src_ctrl" (STy.ptr STy.u32),
                   SExpr.var "src_cap" STy.u32,
                   SExpr.var "tmp" (STy.ptr STy.u32)]
                  "st" envSz mem retTy w2CPopFailSeq K0 (.int 0) m' ∧
                I.srcRep.rep D.srcPlacement srcCap restQ m' ∧
                wordAt m' D.srcPlacement.tmp = some v ∧ v < 2 ^ 32 ∧
                WithinFootprint mem m'
                  ((w2DataFootprint D.srcPlacement).union D.srcPlacement.tmp.footprint) :=
              I.sourceOps.pop_ok_call D.srcPlacement srcCap v restQ mem envSz retTy
                w2CPopFailSeq K0 hsrcRep
                (by simp [envSz, Env.update, W2ClientPlacement.srcPlacement, hsrcSlots])
                (by simp [envSz, Env.update, W2ClientPlacement.srcPlacement, hsrcCtrl])
                (by simpa [envSz, Env.update] using hsrcCap)
                (by simp [envSz, Env.update, W2ClientPlacement.srcPlacement, htmp])
            obtain ⟨m1, hcallPop, hsrcRep1, htmpV, hv32, hfpPop⟩ := hpopOk
            obtain ⟨nPop, hrunPop⟩ := hcallPop
            let envSt0 : Env := Env.update envSz "st" (.int 0)
            let sAfterPop : SState := ⟨envSt0, m1, p, retTy, w2CPopFailSeq, K0⟩
            have hrunPopAll : SRunN s0
                ((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) (.step sAfterPop) :=
              w2_runN_append hrun5 hrunPop
            let KpopFail : SCont := SCont.seq w2CPushCallSeq K0
            let sPopFail : SState := ⟨envSt0, m1, p, retTy, w2CPopFail, KpopFail⟩
            have hstepPopFailSeq : SStep sAfterPop (.step sPopFail) := SStep.seqStep
            have hrun6 : SRunN s0
                (((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) + 1)
                (.step sPopFail) :=
              w2_runN_append hrunPopAll (SRunN.step hstepPopFailSeq (SRunN.zero _))
            have hstEnv0 : envSt0 "st" = some (.int 0) := by
              simp [envSt0, Env.update]
            have hcondPopFail : Sealean.C.Source.evalCond envSt0 m1
                (SExpr.cmp SCmpOp.ne (SExpr.var "st" STy.u32) (SExpr.num 0 STy.int)) =
                .ok false := by
              have h := w2_evalCond_st_ne (env := envSt0) (m := m1) (z := 0)
                hstEnv0 (by decide) (by decide)
              have hd : decide ((0 : Int) ≠ 0) = false := by decide
              rw [h, hd]
            let sSkipPopFail : SState := ⟨envSt0, m1, p, retTy, SStmt.skip, KpopFail⟩
            have hstepItePopF : SStep sPopFail (.step sSkipPopFail) :=
              SStep.iteFalse hcondPopFail
            have hrun7 : SRunN s0
                ((((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) + 1) + 1)
                (.step sSkipPopFail) :=
              w2_runN_append hrun6 (SRunN.step hstepItePopF (SRunN.zero _))
            let sPushSeq : SState := ⟨envSt0, m1, p, retTy, w2CPushCallSeq, K0⟩
            have hstepSkipPopF : SStep sSkipPopFail (.step sPushSeq) :=
              SStep.skipStep SResume.seq
            have hrun8 : SRunN s0
                (((((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) + 1) + 1) + 1)
                (.step sPushSeq) :=
              w2_runN_append hrun7 (SRunN.step hstepSkipPopF (SRunN.zero _))
            let Kpush : SCont := SCont.seq w2CPushSeq K0
            let sPushCall : SState := ⟨envSt0, m1, p, retTy, w2CPushCall, Kpush⟩
            have hstepPushSeq : SStep sPushSeq (.step sPushCall) := SStep.seqStep
            have hrun9 : SRunN s0
                ((((((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) + 1) + 1) + 1) + 1)
                (.step sPushCall) :=
              w2_runN_append hrun8 (SRunN.step hstepPushSeq (SRunN.zero _))
            have hdstRep1 : I.dstRep.rep D.dstPlacement dstCap dstQ m1 :=
              I.dstRep.frame D.dstPlacement dstCap dstQ mem m1
                ((w2DataFootprint D.srcPlacement).union D.tmp.footprint)
                hdstRep hfpPop (w2_src_tmp_disjoint_dst hD')
            have hdstSlots0 : envSt0 "dst_slots" =
                some (.ptr D.dstSlots.block D.dstSlots.off) := by
              simp [envSt0, envSz, Env.update, hdstSlots]
            have hdstCtrl0 : envSt0 "dst_ctrl" =
                some (.ptr D.dstCtrl.block D.dstCtrl.off) := by
              simp [envSt0, envSz, Env.update, hdstCtrl]
            have hdstCap0 : envSt0 "dst_cap" = some (.int (dstCap : Int)) := by
              simp [envSt0, envSz, Env.update, hdstCap]
            have htmp0 : envSt0 "tmp" = some (.ptr D.tmp.block D.tmp.off) := by
              simp [envSt0, envSz, Env.update, htmp]
            have hpushOk := I.destOps.push_ok_call D.dstPlacement dstCap dstQ m1
              envSt0 retTy w2CPushSeq K0 v hdstRep1 hdstSlots0 hdstCtrl0 hdstCap0 htmp0
              hltLen (by simpa [W2ClientPlacement.srcPlacement,
                W2ClientPlacement.dstPlacement] using htmpV) hv32
            obtain ⟨m2, hcallPush, hdstRep2, hfpPush⟩ := hpushOk
            obtain ⟨nPush, hrunPush⟩ := hcallPush
            have hsrcRep2 : I.srcRep.rep D.srcPlacement srcCap restQ m2 :=
              I.srcRep.frame D.srcPlacement srcCap restQ m1 m2
                (w2DataFootprint D.dstPlacement) hsrcRep1 hfpPush
                (w2_dst_disjoint_src hD')
            let envSt1 : Env := Env.update envSt0 "st" (.int 0)
            let sAfterPush : SState := ⟨envSt1, m2, p, retTy, w2CPushSeq, K0⟩
            have hrun10 : SRunN s0
                (((((((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) + 1) + 1) + 1) + 1) + nPush)
                (.step sAfterPush) :=
              w2_runN_append hrun9 hrunPush
            let Kinc : SCont := SCont.seq w2CInc K0
            let sPushFail : SState := ⟨envSt1, m2, p, retTy, w2CPushFail, Kinc⟩
            have hstepPushFailSeq : SStep sAfterPush (.step sPushFail) := SStep.seqStep
            have hrun11 : SRunN s0
                ((((((((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) + 1) + 1) + 1) + 1) + nPush) + 1)
                (.step sPushFail) :=
              w2_runN_append hrun10 (SRunN.step hstepPushFailSeq (SRunN.zero _))
            have hstEnv1 : envSt1 "st" = some (.int 0) := by
              simp [envSt1, Env.update]
            have hcondPushFail : Sealean.C.Source.evalCond envSt1 m2
                (SExpr.cmp SCmpOp.ne (SExpr.var "st" STy.u32) (SExpr.num 0 STy.int)) =
                .ok false := by
              have h := w2_evalCond_st_ne (env := envSt1) (m := m2) (z := 0)
                hstEnv1 (by decide) (by decide)
              have hd : decide ((0 : Int) ≠ 0) = false := by decide
              rw [h, hd]
            let sSkipPushFail : SState := ⟨envSt1, m2, p, retTy, SStmt.skip, Kinc⟩
            have hstepItePushF : SStep sPushFail (.step sSkipPushFail) :=
              SStep.iteFalse hcondPushFail
            have hrun12 : SRunN s0
                (((((((((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) + 1) + 1) + 1) + 1) + nPush) + 1) + 1)
                (.step sSkipPushFail) :=
              w2_runN_append hrun11 (SRunN.step hstepItePushF (SRunN.zero _))
            let sInc : SState := ⟨envSt1, m2, p, retTy, w2CInc, K0⟩
            have hstepSkipPushF : SStep sSkipPushFail (.step sInc) :=
              SStep.skipStep SResume.seq
            have hrun13 : SRunN s0
                ((((((((((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) + 1) + 1) + 1) + 1) + nPush) + 1) + 1) + 1)
                (.step sInc) :=
              w2_runN_append hrun12 (SRunN.step hstepSkipPushF (SRunN.zero _))
            have hiEnvSt1 : envSt1 "i" = some (.int (i : Int)) := by
              simp [envSt1, envSt0, envSz, Env.update, hiEnv]
            have hltInc : i + 1 < 2 ^ 32 := by omega
            have hevalInc : Sealean.C.Source.evalExpr envSt1 m2
                (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32) =
                .ok (.int ((i + 1 : Nat) : Int)) :=
              w2_evalExpr_i_add_one hiEnvSt1 hltInc
            have hcastInc : castVal STy.u32 STy.u32 (.int ((i + 1 : Nat) : Int)) =
                .ok (.int ((i + 1 : Nat) : Int)) :=
              w2_cast_u32_u32_range (Int.natCast_nonneg (i + 1)) (w2_pow32_nat hltInc)
            let envNew : Env := Env.update envSt1 "i" (.int ((i + 1 : Nat) : Int))
            obtain ⟨pref, hsrcQ0, hdstQ, hprefLen⟩ := hprefix
            have hsrcQ0' : srcQ0 = (pref ++ [v]) ++ restQ := by
              rw [hsrcQ0]
              simp [List.append_assoc]
            have hdstQ' : dstQ ++ [v] = dstQ0 ++ (pref ++ [v]) := by
              rw [hdstQ, List.append_assoc]
            have hprefLen' : (pref ++ [v]).length = i + 1 := by
              simp [List.length_append, hprefLen]
            have hnewDecomp :
                let r := fifoTransferAux (n - (i + 1)) srcCap dstCap restQ (dstQ ++ [v])
                fifoTransfer srcCap dstCap n srcQ0 dstQ0 = (r.1 + (i + 1), r.2.1, r.2.2) := by
              have hdec := hdecomp
              have hfuelEq : n - i = (n - i - 1) + 1 := by omega
              rw [hfuelEq, fifoTransfer_step_ok (v := v) (rest := restQ) (dst := dstQ)
                (fuel := n - i - 1) hsrcCapNe hdstCapNe hltLen] at hdec
              dsimp only at hdec
              have hfuelEq2 : n - (i + 1) = n - i - 1 := by omega
              rw [hfuelEq2]
              dsimp only
              rw [hdec]
              congr 1
              omega
            have hfpPopW : WithinFootprint mem m1 D.toPlacement.writeFootprint :=
              WithinFootprint.mono hfpPop (w2Client_src_tmp_subset_write D)
            have hfpPushW : WithinFootprint m1 m2 D.toPlacement.writeFootprint :=
              WithinFootprint.mono hfpPush (w2Client_dst_subset_write D)
            have hfpNew : WithinFootprint m0 m2 D.toPlacement.writeFootprint :=
              WithinFootprint.trans (WithinFootprint.trans hfp0 hfpPopW) hfpPushW
            have hsrcSlotsN : envNew "src_slots" =
                some (.ptr D.srcSlots.block D.srcSlots.off) := by
              simp [envNew, envSt1, envSt0, envSz, Env.update, hsrcSlots]
            have hsrcCtrlN : envNew "src_ctrl" =
                some (.ptr D.srcCtrl.block D.srcCtrl.off) := by
              simp [envNew, envSt1, envSt0, envSz, Env.update, hsrcCtrl]
            have hsrcCapN : envNew "src_cap" = some (.int (srcCap : Int)) := by
              simp [envNew, envSt1, envSt0, envSz, Env.update, hsrcCap]
            have hdstSlotsN : envNew "dst_slots" =
                some (.ptr D.dstSlots.block D.dstSlots.off) := by
              simp [envNew, envSt1, envSt0, envSz, Env.update, hdstSlots]
            have hdstCtrlN : envNew "dst_ctrl" =
                some (.ptr D.dstCtrl.block D.dstCtrl.off) := by
              simp [envNew, envSt1, envSt0, envSz, Env.update, hdstCtrl]
            have hdstCapN : envNew "dst_cap" = some (.int (dstCap : Int)) := by
              simp [envNew, envSt1, envSt0, envSz, Env.update, hdstCap]
            have htmpN : envNew "tmp" = some (.ptr D.tmp.block D.tmp.off) := by
              simp [envNew, envSt1, envSt0, envSz, Env.update, htmp]
            have hnEnvN : envNew "n" = some (.int (n : Int)) := by
              simp [envNew, envSt1, envSt0, envSz, Env.update, hnEnv]
            have hiEnvN : envNew "i" = some (.int ((i + 1 : Nat) : Int)) := by
              simp [envNew, Env.update]
            have hcondNext : Sealean.C.Source.evalCond envNew m2 w2ClientLoopCond =
                .ok (decide (i + 1 < n)) :=
              w2_evalCond_loop hiEnvN hnEnvN hltInc hn32
            have hinvNew : fifoClientInv I.srcRep I.dstRep D srcCap dstCap n srcQ0 dstQ0 m0
                (i + 1) restQ (dstQ ++ [v]) envNew m2 := by
              refine ⟨by omega, hn32, hD', hiEnvN, hsrcSlotsN, hsrcCtrlN, hsrcCapN,
                hdstSlotsN, hdstCtrlN, hdstCapN, htmpN, hnEnvN, hsrcRep2, hdstRep2,
                ⟨pref ++ [v], hsrcQ0', hdstQ', hprefLen'⟩, hnewDecomp, hfpNew⟩
            by_cases hnext : i + 1 < n
            · have hdecNext : decide (i + 1 < n) = true := decide_eq_true_iff.mpr hnext
              have hcondNextT : Sealean.C.Source.evalCond envNew m2 w2ClientLoopCond =
                  .ok true := by
                rw [hcondNext, hdecNext]
              have hresFinal : SResume envNew m2 p retTy K0
                  (.step ⟨envNew, m2, p, retTy, w2ClientLoopBody, K0⟩) :=
                SResume.loopTrue hcondNextT
              have hstepInc : SStep sInc
                  (.step ⟨envNew, m2, p, retTy, w2ClientLoopBody, K0⟩) :=
                SStep.assignLocal (x := "i") (t := STy.u32)
                  (e := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
                    (SExpr.num 1 STy.int) STy.u32)
                  (v := .int ((i + 1 : Nat) : Int))
                  (v' := .int ((i + 1 : Nat) : Int))
                  hevalInc hcastInc hresFinal
              have hrun14 : SRunN s0
                  (((((((((((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) + 1) + 1) + 1) + 1) + nPush) + 1) + 1) + 1) + 1)
                  (.step ⟨envNew, m2, p, retTy, w2ClientLoopBody, K0⟩) :=
                w2_runN_append hrun13 (SRunN.step hstepInc (SRunN.zero _))
              have hltRank : fifoClientRank n (i + 1) < r := by
                simp only [fifoClientRank] at hrank ⊢
                omega
              obtain ⟨v', m'', hhalts', hv', hsrc'', hdst'', hfp''⟩ :=
                ih (fifoClientRank n (i + 1)) hltRank envNew m2 (i + 1)
                  restQ (dstQ ++ [v]) rfl hinvNew hnext
              exact ⟨v', m'', w2_SHaltsTo_append_run hrun14 hhalts',
                hv', hsrc'', hdst'', hfp''⟩
            · have hgeNext : ¬ i + 1 < n := hnext
              have heqNext : i + 1 = n := by omega
              have hdecNextF : decide (i + 1 < n) = false :=
                decide_eq_false_iff_not.mpr hgeNext
              have hcondNextF : Sealean.C.Source.evalCond envNew m2 w2ClientLoopCond =
                  .ok false := by
                rw [hcondNext, hdecNextF]
              have hresExit : SResume envNew m2 p retTy K0
                  (.step ⟨envNew, m2, p, retTy, w2ClientLoopRest, SCont.stop⟩) :=
                SResume.loopFalse hcondNextF SResume.seq
              have hstepIncExit : SStep sInc
                  (.step ⟨envNew, m2, p, retTy, w2ClientLoopRest, SCont.stop⟩) :=
                SStep.assignLocal (x := "i") (t := STy.u32)
                  (e := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
                    (SExpr.num 1 STy.int) STy.u32)
                  (v := .int ((i + 1 : Nat) : Int))
                  (v' := .int ((i + 1 : Nat) : Int))
                  hevalInc hcastInc hresExit
              have hrun14 : SRunN s0
                  (((((((((((((((1 + nSize) + 1) + 1) + 1) + 1) + nPop) + 1) + 1) + 1) + 1) + nPush) + 1) + 1) + 1) + 1)
                  (.step ⟨envNew, m2, p, retTy, w2ClientLoopRest, SCont.stop⟩) :=
                w2_runN_append hrun13 (SRunN.step hstepIncExit (SRunN.zero _))
              have hrest : SHaltsTo
                  ⟨envNew, m2, p, STy.u32, w2ClientLoopRest, SCont.stop⟩
                  (.ret (.int ((i + 1 : Nat) : Int)) m2) :=
                w2_client_rest_halts (p := p) (env := envNew) (m := m2)
                  hiEnvN hltInc
              have hdecNew : fifoTransfer srcCap dstCap n srcQ0 dstQ0 =
                  (i + 1, restQ, dstQ ++ [v]) := by
                have hdec := hnewDecomp
                dsimp only at hdec
                have hz : n - (i + 1) = 0 := by omega
                rw [hz, fifoTransferAux_zero] at hdec
                simpa using hdec
              refine ⟨.int ((i + 1 : Nat) : Int), m2,
                w2_SHaltsTo_append_run hrun14 hrest, ?_, ?_, ?_, ?_⟩
              · simpa [hdecNew]
              · simpa [hdecNew] using hsrcRep2
              · simpa [hdecNew] using hdstRep2
              · simpa [hdecNew] using hfpNew

private theorem fifo_client_loop_halts
    (p : Program) (I : FifoClientInterface p)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m0 : Mem)
    (env : Env) (mem : Mem) (i : Nat) (srcQ dstQ : List Nat)
    (hinv : fifoClientInv I.srcRep I.dstRep D srcCap dstCap n srcQ0 dstQ0 m0 i srcQ dstQ env mem) :
    ∃ v m', SHaltsTo ⟨env, mem, p, STy.u32,
        SStmt.loop w2ClientLoopCond w2ClientLoopBody,
        SCont.seq w2ClientLoopRest SCont.stop⟩ (.ret v m') ∧
      v = .int ((fifoTransfer srcCap dstCap n srcQ0 dstQ0).1 : Int) ∧
      I.srcRep.rep D.srcPlacement srcCap
        (fifoTransfer srcCap dstCap n srcQ0 dstQ0).2.1 m' ∧
      I.dstRep.rep D.dstPlacement dstCap
        (fifoTransfer srcCap dstCap n srcQ0 dstQ0).2.2 m' ∧
      WithinFootprint m0 m' D.toPlacement.writeFootprint := by
  rcases hinv with ⟨hile, hn32, hD', hiEnv, hsrcSlots, hsrcCtrl, hsrcCap,
    hdstSlots, hdstCtrl, hdstCap, htmp, hnEnv, hsrcRep, hdstRep, hprefix,
    hdecomp, hfp0⟩
  have hi32 : i < 2 ^ 32 := by omega
  have hcond : Sealean.C.Source.evalCond env mem w2ClientLoopCond =
      .ok (decide (i < n)) :=
    w2_evalCond_loop hiEnv hnEnv hi32 hn32
  by_cases hilt : i < n
  · have hdecT : decide (i < n) = true := decide_eq_true_iff.mpr hilt
    have hcondT : Sealean.C.Source.evalCond env mem w2ClientLoopCond = .ok true := by
      rw [hcond, hdecT]
    have hloopStep : SStep ⟨env, mem, p, STy.u32,
        SStmt.loop w2ClientLoopCond w2ClientLoopBody,
        SCont.seq w2ClientLoopRest SCont.stop⟩
        (.step ⟨env, mem, p, STy.u32, w2ClientLoopBody,
          SCont.loop w2ClientLoopCond w2ClientLoopBody
            (SCont.seq w2ClientLoopRest SCont.stop)⟩) :=
      SStep.loopEnter (SResume.loopTrue hcondT)
    have hinv' : fifoClientInv I.srcRep I.dstRep D srcCap dstCap n srcQ0 dstQ0 m0
        i srcQ dstQ env mem :=
      ⟨hile, hn32, hD', hiEnv, hsrcSlots, hsrcCtrl, hsrcCap,
        hdstSlots, hdstCtrl, hdstCap, htmp, hnEnv, hsrcRep, hdstRep, hprefix,
        hdecomp, hfp0⟩
    obtain ⟨v, m', hhalts, hv, hsrc', hdst', hfp'⟩ :=
      fifo_client_body_halts p I D srcCap dstCap n srcQ0 dstQ0 m0
        env mem i srcQ dstQ hinv' hilt
    exact ⟨v, m', w2_SHaltsTo_append_run (SRunN.step hloopStep (SRunN.zero _)) hhalts,
      hv, hsrc', hdst', hfp'⟩
  · have hdecF : decide (i < n) = false := decide_eq_false_iff_not.mpr hilt
    have hcondF : Sealean.C.Source.evalCond env mem w2ClientLoopCond = .ok false := by
      rw [hcond, hdecF]
    have hin : i = n := by omega
    have hloopStep : SStep ⟨env, mem, p, STy.u32,
        SStmt.loop w2ClientLoopCond w2ClientLoopBody,
        SCont.seq w2ClientLoopRest SCont.stop⟩
        (.step ⟨env, mem, p, STy.u32, w2ClientLoopRest, SCont.stop⟩) :=
      SStep.loopEnter (SResume.loopFalse hcondF SResume.seq)
    have hrest : SHaltsTo ⟨env, mem, p, STy.u32, w2ClientLoopRest, SCont.stop⟩
        (.ret (.int (i : Int)) mem) :=
      w2_client_rest_halts hiEnv hi32
    have hdecEq : fifoTransfer srcCap dstCap n srcQ0 dstQ0 = (i, srcQ, dstQ) := by
      have hdec := hdecomp
      dsimp only at hdec
      have hz : n - i = 0 := by omega
      rw [hz, fifoTransferAux_zero] at hdec
      simpa using hdec
    refine ⟨.int (i : Int), mem,
      w2_SHaltsTo_append_run (SRunN.step hloopStep (SRunN.zero _)) hrest,
      ?_, ?_, ?_, ?_⟩
    · simpa [hdecEq]
    · simpa [hdecEq] using hsrcRep
    · simpa [hdecEq] using hdstRep
    · simpa [hdecEq] using hfp0

def fifoClientInput {L R : Program}
    (IL : FifoClientInterface L) (IR : FifoClientInterface R)
    (D₁ D₂ : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ dstQ : List Nat)
    (a : List Val) (m : Mem) (b : List Val) (m' : Mem) : Prop :=
  a = w2TransferArgs D₁ srcCap dstCap n ∧
  b = w2TransferArgs D₂ srcCap dstCap n ∧
  D₁.WellFormed srcCap dstCap ∧ D₂.WellFormed srcCap dstCap ∧ n < 2 ^ 32 ∧
  IL.srcRep.rep D₁.srcPlacement srcCap srcQ m ∧
  IL.dstRep.rep D₁.dstPlacement dstCap dstQ m ∧
  IR.srcRep.rep D₂.srcPlacement srcCap srcQ m' ∧
  IR.dstRep.rep D₂.dstPlacement dstCap dstQ m'

def fifoClientOutput {L R : Program}
    (IL : FifoClientInterface L) (IR : FifoClientInterface R)
    (D₁ D₂ : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ dstQ : List Nat)
    (a : List Val) (m : Mem) (b : List Val) (m' : Mem)
    (r t : SourceResult) : Prop :=
  let q := fifoTransfer srcCap dstCap n srcQ dstQ
  a = w2TransferArgs D₁ srcCap dstCap n ∧
  b = w2TransferArgs D₂ srcCap dstCap n ∧
  r.v = .int (q.1 : Int) ∧ t.v = .int (q.1 : Int) ∧
  IL.srcRep.rep D₁.srcPlacement srcCap q.2.1 r.mem ∧
  IL.dstRep.rep D₁.dstPlacement dstCap q.2.2 r.mem ∧
  IR.srcRep.rep D₂.srcPlacement srcCap q.2.1 t.mem ∧
  IR.dstRep.rep D₂.dstPlacement dstCap q.2.2 t.mem ∧
  WithinFootprint m r.mem D₁.toPlacement.writeFootprint ∧
  WithinFootprint m' t.mem D₂.toPlacement.writeFootprint

def fifoClientUnarySpec (Rs Rd : FifoRep) (D : W2ClientPlacement)
    (srcCap dstCap n : Nat) (srcQ dstQ : List Nat) : UnarySpec :=
  { pre := fun args m =>
      args = w2TransferArgs D srcCap dstCap n ∧
      D.WellFormed srcCap dstCap ∧ n < 2 ^ 32 ∧
      Rs.rep D.srcPlacement srcCap srcQ m ∧
      Rd.rep D.dstPlacement dstCap dstQ m
    post := fun args m r =>
      let q := fifoTransfer srcCap dstCap n srcQ dstQ
      args = w2TransferArgs D srcCap dstCap n ∧
      r.v = .int (q.1 : Int) ∧
      Rs.rep D.srcPlacement srcCap q.2.1 r.mem ∧
      Rd.rep D.dstPlacement dstCap q.2.2 r.mem ∧
      WithinFootprint m r.mem D.toPlacement.writeFootprint }

/-! ## Generic client membership/run/compatibility theorems -/

theorem fifo_transfer_run (p : Program) (client : SFunc)
    (hclient : p.lookup "fifo_transfer" = some client)
    (hparams : client.params = w2ClientParams)
    (hret : client.ret = STy.u32)
    (hbody : client.body = w2ClientExpectedBody)
    (I : FifoClientInterface p)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m : Mem) (F : Footprint)
    (hD : D.WellFormed srcCap dstCap) (hn : n < 2 ^ 32)
    (hsrc : I.srcRep.rep D.srcPlacement srcCap srcQ0 m)
    (hdst : I.dstRep.rep D.dstPlacement dstCap dstQ0 m)
    (hF : ∀ l, l ∈ F → l ∉ D.toPlacement.writeFootprint) :
    let r := fifoTransfer srcCap dstCap n srcQ0 dstQ0;
    ∃ res : SourceResult,
      Compare.Run p "fifo_transfer" (w2TransferArgs D srcCap dstCap n) m res ∧
      res.v = .int (r.1 : Int) ∧
      I.srcRep.rep D.srcPlacement srcCap r.2.1 res.mem ∧
      I.dstRep.rep D.dstPlacement dstCap r.2.2 res.mem ∧
      WithinFootprint m res.mem (D.toPlacement.writeFootprint.union F) ∧
      ∀ l, l ∈ F → m.cell? l.block l.off = res.mem.cell? l.block l.off := by
  let env0 : Env := Sealean.C.Source.bindParams w2ClientParams
    (w2TransferArgs D srcCap dstCap n)
  let env1 : Env := Env.update env0 "i" (.int 0)
  let env2 : Env := Env.update env1 "st" (.int 0)
  let env3 : Env := Env.update env2 "sz" (.int 0)
  have hInitInv : fifoClientInv I.srcRep I.dstRep D srcCap dstCap n srcQ0 dstQ0 m
      0 srcQ0 dstQ0 env3 m := by
    obtain ⟨hsrcSlots, hsrcCtrl, hsrcCap, hdstSlots, hdstCtrl, hdstCap, htmp, hnEnv⟩ :=
      w2Client_bind_env D srcCap dstCap n
    refine ⟨by omega, hn, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsrc, hdst, ?_, ?_, ?_⟩
    · simp [env3, env2, env1, env0, Env.update]
    · simp [env3, env2, env1, env0, Env.update, hsrcSlots]
    · simp [env3, env2, env1, env0, Env.update, hsrcCtrl]
    · simp [env3, env2, env1, env0, Env.update, hsrcCap]
    · simp [env3, env2, env1, env0, Env.update, hdstSlots]
    · simp [env3, env2, env1, env0, Env.update, hdstCtrl]
    · simp [env3, env2, env1, env0, Env.update, hdstCap]
    · simp [env3, env2, env1, env0, Env.update, htmp]
    · simp [env3, env2, env1, env0, Env.update, hnEnv]
    · exact ⟨[], by simp, by simp, rfl⟩
    · dsimp only
      simp [fifoTransfer]
    · exact WithinFootprint.refl m _
  obtain ⟨v, m', hloopHalts, hv, hsrc', hdst', hfp'⟩ :=
    fifo_client_loop_halts p I D srcCap dstCap n srcQ0 dstQ0 m env3 m
      0 srcQ0 dstQ0 hInitInv
  have hdecl0 : SStep ⟨env0, m, p, STy.u32, w2ClientExpectedBody, SCont.stop⟩
      (.step ⟨env0, m, p, STy.u32,
        SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int),
        SCont.seq (SStmt.seq
          (SStmt.decl "st" STy.u32 (SExpr.num 0 STy.int))
          (SStmt.seq
            (SStmt.decl "sz" STy.u32 (SExpr.num 0 STy.int))
            (SStmt.seq
              (SStmt.loop w2ClientLoopCond w2ClientLoopBody)
              (SStmt.ret (some (SExpr.var "i" STy.u32)))))) SCont.stop⟩) :=
    SStep.seqStep
  have hdecl1 : SStep ⟨env0, m, p, STy.u32,
        SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int),
        SCont.seq (SStmt.seq
          (SStmt.decl "st" STy.u32 (SExpr.num 0 STy.int))
          (SStmt.seq
            (SStmt.decl "sz" STy.u32 (SExpr.num 0 STy.int))
            (SStmt.seq
              (SStmt.loop w2ClientLoopCond w2ClientLoopBody)
              (SStmt.ret (some (SExpr.var "i" STy.u32)))))) SCont.stop⟩
      (.step ⟨env1, m, p, STy.u32,
        SStmt.seq
          (SStmt.decl "st" STy.u32 (SExpr.num 0 STy.int))
          (SStmt.seq
            (SStmt.decl "sz" STy.u32 (SExpr.num 0 STy.int))
            (SStmt.seq
              (SStmt.loop w2ClientLoopCond w2ClientLoopBody)
              (SStmt.ret (some (SExpr.var "i" STy.u32))))), SCont.stop⟩) :=
    SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
  have hdecl2 : SStep ⟨env1, m, p, STy.u32,
        SStmt.seq
          (SStmt.decl "st" STy.u32 (SExpr.num 0 STy.int))
          (SStmt.seq
            (SStmt.decl "sz" STy.u32 (SExpr.num 0 STy.int))
            (SStmt.seq
              (SStmt.loop w2ClientLoopCond w2ClientLoopBody)
              (SStmt.ret (some (SExpr.var "i" STy.u32))))), SCont.stop⟩
      (.step ⟨env1, m, p, STy.u32,
        SStmt.decl "st" STy.u32 (SExpr.num 0 STy.int),
        SCont.seq (SStmt.seq
          (SStmt.decl "sz" STy.u32 (SExpr.num 0 STy.int))
          (SStmt.seq
            (SStmt.loop w2ClientLoopCond w2ClientLoopBody)
            (SStmt.ret (some (SExpr.var "i" STy.u32))))) SCont.stop⟩) :=
    SStep.seqStep
  have hdecl3 : SStep ⟨env1, m, p, STy.u32,
        SStmt.decl "st" STy.u32 (SExpr.num 0 STy.int),
        SCont.seq (SStmt.seq
          (SStmt.decl "sz" STy.u32 (SExpr.num 0 STy.int))
          (SStmt.seq
            (SStmt.loop w2ClientLoopCond w2ClientLoopBody)
            (SStmt.ret (some (SExpr.var "i" STy.u32))))) SCont.stop⟩
      (.step ⟨env2, m, p, STy.u32,
        SStmt.seq
          (SStmt.decl "sz" STy.u32 (SExpr.num 0 STy.int))
          (SStmt.seq
            (SStmt.loop w2ClientLoopCond w2ClientLoopBody)
            (SStmt.ret (some (SExpr.var "i" STy.u32)))), SCont.stop⟩) :=
    SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
  have hdecl4 : SStep ⟨env2, m, p, STy.u32,
        SStmt.seq
          (SStmt.decl "sz" STy.u32 (SExpr.num 0 STy.int))
          (SStmt.seq
            (SStmt.loop w2ClientLoopCond w2ClientLoopBody)
            (SStmt.ret (some (SExpr.var "i" STy.u32)))), SCont.stop⟩
      (.step ⟨env2, m, p, STy.u32,
        SStmt.decl "sz" STy.u32 (SExpr.num 0 STy.int),
        SCont.seq (SStmt.seq
          (SStmt.loop w2ClientLoopCond w2ClientLoopBody)
          (SStmt.ret (some (SExpr.var "i" STy.u32)))) SCont.stop⟩) :=
    SStep.seqStep
  have hdecl5 : SStep ⟨env2, m, p, STy.u32,
        SStmt.decl "sz" STy.u32 (SExpr.num 0 STy.int),
        SCont.seq (SStmt.seq
          (SStmt.loop w2ClientLoopCond w2ClientLoopBody)
          (SStmt.ret (some (SExpr.var "i" STy.u32)))) SCont.stop⟩
      (.step ⟨env3, m, p, STy.u32,
        SStmt.seq
          (SStmt.loop w2ClientLoopCond w2ClientLoopBody)
          (SStmt.ret (some (SExpr.var "i" STy.u32))), SCont.stop⟩) :=
    SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
  have hdecl6 : SStep ⟨env3, m, p, STy.u32,
        SStmt.seq
          (SStmt.loop w2ClientLoopCond w2ClientLoopBody)
          (SStmt.ret (some (SExpr.var "i" STy.u32))), SCont.stop⟩
      (.step ⟨env3, m, p, STy.u32,
        SStmt.loop w2ClientLoopCond w2ClientLoopBody,
        SCont.seq (SStmt.ret (some (SExpr.var "i" STy.u32))) SCont.stop⟩) :=
    SStep.seqStep
  have r1 : SRunN ⟨env0, m, p, STy.u32, w2ClientExpectedBody, SCont.stop⟩ 1
      (.step ⟨env0, m, p, STy.u32,
        SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int),
        SCont.seq (SStmt.seq
          (SStmt.decl "st" STy.u32 (SExpr.num 0 STy.int))
          (SStmt.seq
            (SStmt.decl "sz" STy.u32 (SExpr.num 0 STy.int))
            (SStmt.seq
              (SStmt.loop w2ClientLoopCond w2ClientLoopBody)
              (SStmt.ret (some (SExpr.var "i" STy.u32)))))) SCont.stop⟩) :=
    SRunN.step hdecl0 (SRunN.zero _)
  have r2 := w2_runN_append r1 (SRunN.step hdecl1 (SRunN.zero _))
  have r3 := w2_runN_append r2 (SRunN.step hdecl2 (SRunN.zero _))
  have r4 := w2_runN_append r3 (SRunN.step hdecl3 (SRunN.zero _))
  have r5 := w2_runN_append r4 (SRunN.step hdecl4 (SRunN.zero _))
  have r6 := w2_runN_append r5 (SRunN.step hdecl5 (SRunN.zero _))
  have r7 := w2_runN_append r6 (SRunN.step hdecl6 (SRunN.zero _))
  have hhaltsInit : SHaltsTo (initState client p (w2TransferArgs D srcCap dstCap n) m)
      (.ret v m') := by
    have hinit : initState client p (w2TransferArgs D srcCap dstCap n) m =
        ⟨env0, m, p, STy.u32, w2ClientExpectedBody, SCont.stop⟩ := by
      simp [Sealean.C.Source.initState, hparams, hret, hbody, env0]
    rw [hinit]
    cases hloopHalts with
    | ret hrunLoop =>
        exact SHaltsTo.ret (w2_runN_append r7 hrunLoop)
  let r := fifoTransfer srcCap dstCap n srcQ0 dstQ0
  have hrun : Compare.Run p "fifo_transfer"
      (w2TransferArgs D srcCap dstCap n) m ⟨v, m'⟩ :=
    w2_run_of_halts hclient hhaltsInit
  refine ⟨⟨v, m'⟩, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [r] using hv
  · simpa [r] using hsrc'
  · simpa [r] using hdst'
  · exact WithinFootprint.mono hfp'
      (FootprintSubset.union_left D.toPlacement.writeFootprint F)
  · intro l hl
    by_cases h : m.cell? l.block l.off = m'.cell? l.block l.off
    · exact h
    · exact False.elim (hF l hl (hfp'.2 l.block l.off h))

theorem fifo_client_unary_realized (p : Program) (client : SFunc)
    (hclient : p.lookup "fifo_transfer" = some client)
    (hparams : client.params = w2ClientParams)
    (hret : client.ret = STy.u32)
    (hbody : client.body = w2ClientExpectedBody)
    (I : FifoClientInterface p)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ dstQ : List Nat) :
    (fifoClientUnarySpec I.srcRep I.dstRep D srcCap dstCap n srcQ dstQ).RealizedBy p
      "fifo_transfer" := by
  refine ⟨⟨client, hclient⟩, ?_⟩
  intro args m hpre
  rcases hpre with ⟨hargs, hD, hn, hsrc, hdst⟩
  obtain ⟨res, hrun, hv, hsrc', hdst', hfp, _hframe⟩ :=
    fifo_transfer_run p client hclient hparams hret hbody I D
      srcCap dstCap n srcQ dstQ m Footprint.empty hD hn hsrc hdst
      (by intro l hl; exact absurd hl (Footprint.mem_empty l))
  have hfpW : WithinFootprint m res.mem D.toPlacement.writeFootprint :=
    WithinFootprint.mono hfp (by
      intro l hl
      rcases (Footprint.mem_union (D.toPlacement.writeFootprint) Footprint.empty l).mp hl with
        h | h
      · exact h
      · exact absurd h (Footprint.mem_empty l))
  rw [hargs]
  dsimp only [fifoClientUnarySpec]
  exact ⟨res, hrun, rfl, hv, hsrc', hdst', hfpW⟩

theorem fifo_transfer_member {L R : Program} {clientL clientR : SFunc}
    (hL : L.lookup "fifo_transfer" = some clientL)
    (hLparams : clientL.params = w2ClientParams)
    (hLret : clientL.ret = STy.u32)
    (hLbody : clientL.body = w2ClientExpectedBody)
    (hR : R.lookup "fifo_transfer" = some clientR)
    (hRparams : clientR.params = w2ClientParams)
    (hRret : clientR.ret = STy.u32)
    (hRbody : clientR.body = w2ClientExpectedBody)
    (IL : FifoClientInterface L) (IR : FifoClientInterface R)
    (D₁ D₂ : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ dstQ : List Nat) :
    Refines L R "fifo_transfer" "fifo_transfer"
      (fifoClientInput IL IR D₁ D₂ srcCap dstCap n srcQ dstQ)
      (fifoClientOutput IL IR D₁ D₂ srcCap dstCap n srcQ dstQ) := by
  have hRealizedL : (fifoClientUnarySpec IL.srcRep IL.dstRep D₁
      srcCap dstCap n srcQ dstQ).RealizedBy L "fifo_transfer" :=
    fifo_client_unary_realized L clientL hL hLparams hLret hLbody
      IL D₁ srcCap dstCap n srcQ dstQ
  have hRealizedR : (fifoClientUnarySpec IR.srcRep IR.dstRep D₂
      srcCap dstCap n srcQ dstQ).RealizedBy R "fifo_transfer" :=
    fifo_client_unary_realized R clientR hR hRparams hRret hRbody
      IR D₂ srcCap dstCap n srcQ dstQ
  refine unary_lifting_refines hRealizedL hRealizedR ?_ ?_
  · intro a m b m' hrin
    rcases hrin with ⟨ha, hb, hD₁, hD₂, hn, hLsrc, hLdst, hRsrc, hRdst⟩
    dsimp only [fifoClientUnarySpec]
    exact ⟨⟨ha, hD₁, hn, hLsrc, hLdst⟩, ⟨hb, hD₂, hn, hRsrc, hRdst⟩⟩
  · intro a m b m' r t hpostL hpostR
    dsimp only [fifoClientUnarySpec] at hpostL hpostR
    rcases hpostL with ⟨ha, hr, hLsrc', hLdst', hfpL⟩
    rcases hpostR with ⟨hb, ht, hRsrc', hRdst', hfpR⟩
    dsimp only [fifoClientOutput]
    exact ⟨ha, hb, hr, ht, hLsrc', hLdst', hRsrc', hRdst', hfpL, hfpR⟩

theorem fifo_transfer_client_compat {L R : Program} {clientL clientR : SFunc}
    (hL : L.lookup "fifo_transfer" = some clientL)
    (hLparams : clientL.params = w2ClientParams)
    (hLret : clientL.ret = STy.u32)
    (hLbody : clientL.body = w2ClientExpectedBody)
    (hR : R.lookup "fifo_transfer" = some clientR)
    (hRparams : clientR.params = w2ClientParams)
    (hRret : clientR.ret = STy.u32)
    (hRbody : clientR.body = w2ClientExpectedBody)
    (IL : FifoClientInterface L) (IR : FifoClientInterface R)
    (D₁ D₂ : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ dstQ : List Nat) (C : ClientSpec)
    (hpre : ∀ a m b m', C.pre a m b m' →
      fifoClientInput IL IR D₁ D₂ srcCap dstCap n srcQ dstQ a m b m')
    (hpost : ∀ a m b m' r t,
      fifoClientOutput IL IR D₁ D₂ srcCap dstCap n srcQ dstQ a m b m' r t →
      C.post a m b m' r t)
    (hInv : ∀ a m b m' r t, C.post a m b m' r t → C.invariant r.mem t.mem)
    (hRank : ∀ a m b m' r t, C.post a m b m' r t → C.rank r.mem t.mem = 0)
    (hFail : ∀ a m b m' r t, C.post a m b m' r t → C.failure r t) :
    ∀ a m b m', C.pre a m b m' →
      ∃ r t, Compare.Run L "fifo_transfer" a m r ∧
        Compare.Run R "fifo_transfer" b m' t ∧
        C.post a m b m' r t ∧ C.invariant r.mem t.mem ∧
        C.rank r.mem t.mem = 0 ∧ C.failure r t := by
  have hmem : Refines L R "fifo_transfer" "fifo_transfer"
      (fifoClientInput IL IR D₁ D₂ srcCap dstCap n srcQ dstQ)
      (fifoClientOutput IL IR D₁ D₂ srcCap dstCap n srcQ dstQ) :=
    fifo_transfer_member hL hLparams hLret hLbody hR hRparams hRret hRbody
      IL IR D₁ D₂ srcCap dstCap n srcQ dstQ
  exact client_compatibility hmem C hpre hpost hInv hRank hFail
