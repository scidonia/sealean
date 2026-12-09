/-
The frame and invariance layer shared by the parser and helper proofs.

`agreesOutside` is the memory-agreement relation the parser proofs call a
frame: two heaps agree on every block but one, and on the cells of that block
outside a written region. The relation is reflexive, monotone in the region
length, and re-baseable, and it is preserved by a store inside the region and by
the two block-update shapes the `u64` store produces.

The store facts `Mem.store_inBounds_of_ok` and `Mem.store_writable_of_ok` live
here too, with the source-level store frame and the resumption memory facts, so
the writability and in-bounds invariance families can be stated once instead of
per helper.

This module imports only the memory model and the source execution relation; it
does not import `Sealean.Examples.*`, so the parser modules can import it.
-/
import Sealean.Core.Mem
import Sealean.C.Source.Exec

namespace Sealean.Contracts.Frame

/-- Two heaps agree outside a region: every other block is unchanged, and the
region's block agrees byte for byte outside `[o, o + len)`. -/
def agreesOutside (m m' : Mem) (b : Block) (o len : Nat) : Prop :=
  (∀ b', b' ≠ b → m'.blocks b' = m.blocks b') ∧
    ∀ j, ¬ (o ≤ j ∧ j < o + len) → m'.cell? b j = m.cell? b j

/-- A heap agrees with itself outside every region. -/
theorem refl (m : Mem) (b : Block) (o len : Nat) : agreesOutside m m b o len :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Agreement outside a region implies agreement outside any longer region. -/
theorem mono {m m' : Mem} {b : Block} {o len : Nat}
    (h : agreesOutside m m' b o len) {len' : Nat} (hle : len ≤ len') :
    agreesOutside m m' b o len' := by
  refine ⟨h.1, ?_⟩
  intro j hj
  apply h.2 j
  intro hmem
  exact hj ⟨hmem.1, Nat.lt_of_lt_of_le hmem.2 (Nat.add_le_add_left hle o)⟩

/-- Re-base the written region: agreement outside `[o + k, o + k + len)` is
agreement outside `[o, o + (k + len))`. -/
theorem shift {m m' : Mem} {b : Block} {o k len : Nat}
    (h : agreesOutside m m' b (o + k) len) : agreesOutside m m' b o (k + len) := by
  refine ⟨h.1, ?_⟩
  intro j hj
  apply h.2 j
  intro hmem
  exact hj ⟨Nat.le_trans (Nat.le_add_right o k) hmem.1, by omega⟩

/-- The region's block agrees with the other heap at every offset outside the
region, and every other block agrees outright. -/
theorem cell_other {m m' : Mem} {b : Block} {o len : Nat}
    (h : agreesOutside m m' b o len) (b' : Block) (j : Offset) (hb : b' ≠ b) :
    m'.cell? b' j = m.cell? b' j := by
  simp [Mem.cell?, h.1 b' hb]

/-- Replacing a range inside the written region keeps the agreement. -/
theorem update_blocks {m m' : Mem} {b : Block} {blk : Alloc}
    {o o' : Offset} {len : Nat} {vals : List MemVal}
    (h : agreesOutside m m' b o len) (hblk : m'.blocks b = some blk)
    (ho : o ≤ o' ∧ o' + vals.length ≤ o + len) :
    agreesOutside m
      { m' with blocks := fun x =>
          if x = b then some (blk.writeRange o' vals) else m'.blocks x }
      b o len := by
  refine ⟨?_, ?_⟩
  · intro b' hb
    show (if b' = b then some (blk.writeRange o' vals) else m'.blocks b') =
      m.blocks b'
    rw [if_neg hb]
    exact h.1 b' hb
  · intro j hj
    have hout : ¬ (o' ≤ j ∧ j < o' + vals.length) := by
      intro hmem
      exact hj ⟨Nat.le_trans ho.1 hmem.1, Nat.lt_of_lt_of_le hmem.2 ho.2⟩
    have hsame : Mem.cell?
        { m' with blocks := fun x =>
            if x = b then some (blk.writeRange o' vals) else m'.blocks x } b j
        = m'.cell? b j := by
      show (match (if b = b then some (blk.writeRange o' vals) else m'.blocks b) with
            | none => none
            | some blk' => if j < blk'.size then some (blk'.data j) else none) =
           (match m'.blocks b with
            | none => none
            | some blk' => if j < blk'.size then some (blk'.data j) else none)
      rw [if_pos rfl, hblk]
      dsimp only
      rw [Alloc.writeRange_size, Alloc.writeRange_out blk o' vals hout]
    exact hsame.trans (h.2 j hj)

/-- Extending the written region by one stored chunk keeps the agreement. -/
theorem update_blocks_extend {m m' : Mem} {b : Block} {blk : Alloc}
    {o len : Nat} {vals : List MemVal}
    (h : agreesOutside m m' b o len) (hblk : m'.blocks b = some blk) :
    agreesOutside m
      { m' with blocks := fun x =>
          if x = b then some (blk.writeRange (o + len) vals) else m'.blocks x }
      b o (len + vals.length) := by
  refine ⟨?_, ?_⟩
  · intro b' hb
    show (if b' = b then some (blk.writeRange (o + len) vals) else m'.blocks b') =
      m.blocks b'
    rw [if_neg hb]
    exact h.1 b' hb
  · intro j hj
    have hout : ¬ (o + len ≤ j ∧ j < o + len + vals.length) := by
      intro hmem
      exact hj ⟨Nat.le_trans (Nat.le_add_right o len) hmem.1, by omega⟩
    have hsame : Mem.cell?
        { m' with blocks := fun x =>
            if x = b then some (blk.writeRange (o + len) vals) else m'.blocks x } b j
        = m'.cell? b j := by
      show (match (if b = b then some (blk.writeRange (o + len) vals) else m'.blocks b) with
            | none => none
            | some blk' => if j < blk'.size then some (blk'.data j) else none) =
           (match m'.blocks b with
            | none => none
            | some blk' => if j < blk'.size then some (blk'.data j) else none)
      rw [if_pos rfl, hblk]
      dsimp only
      rw [Alloc.writeRange_size, Alloc.writeRange_out blk (o + len) vals hout]
    exact hsame.trans (h.2 j (by intro hmem; exact hj ⟨hmem.1, by omega⟩))

/-- A successful store inside the written region keeps the agreement. -/
theorem mem_store {m m' m'' : Mem} {c : Chunk} {b : Block} {o o' : Offset}
    {len : Nat} {v : Val}
    (h : agreesOutside m m' b o len)
    (hst : m'.store c b o' v = .ok m'')
    (ho : o ≤ o' ∧ o' + Chunk.size c ≤ o + len) :
    agreesOutside m m'' b o len := by
  have henc : (Chunk.encode c v).length = Chunk.size c := by
    cases c <;> cases v <;> simp [Chunk.encode, Chunk.encodeInt]
  unfold Mem.store at hst
  cases hb : m'.blocks b with
  | none => simp [hb] at hst
  | some blk =>
      simp only [hb] at hst
      split at hst
      · exact absurd hst (by simp)
      · split at hst
        · exact absurd hst (by simp)
        · split at hst
          · exact absurd hst (by simp)
          · cases hst
            exact update_blocks h hb ⟨ho.1, by rw [henc]; exact ho.2⟩

end Sealean.Contracts.Frame

namespace Sealean.C.Source

open Sealean.Contracts.Frame

/-- A store through a heap lvalue preserves agreement outside a region when the
lvalue's address lies inside it. -/
theorem storeLValue_frame {env : Env} {m m' : Mem} {lv : SLValue} {src : STy}
    {v : Val} {c : Chunk} {b : Block} {o o' : Offset} {len : Nat}
    (h : storeLValue env m lv src v = .ok m')
    (hc : Chunk.ofTy? lv.ty.target = some c)
    (ha : evalAddr env m lv = .ok (b, o'))
    (ho : o ≤ o' ∧ o' + Chunk.size c ≤ o + len) :
    agreesOutside m m' b o len := by
  unfold storeLValue at h
  cases hcv : castVal src lv.ty v with
  | error f => rw [hcv] at h; cases h
  | ok v' =>
      rw [hcv] at h
      cases hea : evalAddr env m lv with
      | error f => rw [hea] at h; cases h
      | ok p =>
          obtain ⟨b0, o0⟩ := p
          rw [hea] at h
          cases hck : Chunk.ofTy? lv.ty.target with
          | none => rw [hck] at h; cases h
          | some c0 =>
              rw [hck] at h
              rw [hck] at hc
              have hcc : c0 = c := Option.some.inj hc
              subst hcc
              rw [hea] at ha
              cases ha
              exact mem_store (Sealean.Contracts.Frame.refl m b o len) h ho

end Sealean.C.Source

namespace Sealean.Mem

/-- A successful `Mem.store` leaves every block's in-bounds check unchanged. -/
theorem store_inBounds_of_ok {m : Mem} {c : Chunk} {b : Block} {o : Offset}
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

/-- A successful `Mem.store` leaves every block's writability unchanged. -/
theorem store_writable_of_ok {m : Mem} {c : Chunk} {b : Block} {o : Offset}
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

end Sealean.Mem

namespace Sealean.C.Source

/-- A resumption that continues reports the heap it started from. -/
private theorem sResume_step_mem_private {env : Env} {m : Mem} {p : Program} {rt : STy} :
    ∀ (k : SCont) {o : SOutcome}, SResume env m p rt k o →
      ∀ {s' : SState}, o = .step s' → s'.mem = m := by
  intro k
  induction k with
  | stop =>
      intro o h s' he
      cases h with
      | stop => cases he
  | seq b k ih =>
      intro o h s' he
      cases h with
      | seq => cases he; rfl
  | loop c body k ih =>
      intro o h s' he
      cases h with
      | loopTrue _ => cases he; rfl
      | loopFalse _ hk => exact ih hk he
      | loopFault _ => cases he
  | frame env' dest rt' k ih =>
      intro o h s' he
      cases h with
      | frame => cases he

/-- A resumption never returns a value: it continues or faults. -/
private theorem no_ret_resume {env : Env} {m : Mem} {p : Program} {rt : STy} :
    ∀ (k : SCont) {o : SOutcome}, SResume env m p rt k o →
      ∀ (v : Val) (m' : Mem), o ≠ .ret v m' := by
  intro k
  induction k with
  | stop =>
      intro o h v m' he
      cases h with
      | stop => cases he
  | seq b k ih =>
      intro o h v m' he
      cases h with
      | seq => cases he
  | loop c body k ih =>
      intro o h v m' he
      cases h with
      | loopTrue _ => cases he
      | loopFalse _ hk => exact ih hk v m' he
      | loopFault _ => cases he
  | frame env' dest rt' k ih =>
      intro o h v m' he
      cases h with
      | frame => cases he

/-- A return resumption that ends reports the heap it started from. -/
private theorem sResumeRet_ret_mem_private {env : Env} {m : Mem} {p : Program} {rt : STy} :
    ∀ (k : SCont) (v : Val) {o : SOutcome}, SResumeRet env m p rt k v o →
      ∀ {v' : Val} {m' : Mem}, o = .ret v' m' → m' = m := by
  intro k
  induction k with
  | stop =>
      intro v o h v' m' he
      cases h with
      | stop => cases he; rfl
  | seq b k ih =>
      intro v o h v' m' he
      cases h with
      | seq hk => exact ih v hk he
  | loop c body k ih =>
      intro v o h v' m' he
      cases h with
      | loop hk => exact ih v hk he
  | frame env' dest rt' k ih =>
      intro v o h v' m' he
      cases h with
      | frameSome _ hk => exact absurd he (no_ret_resume k hk v' m')
      | frameCastFault _ => cases he
      | frameNone hk => exact absurd he (no_ret_resume k hk v' m')

/-- A return resumption that continues reports the heap it started from. -/
private theorem sResumeRet_step_mem_private {env : Env} {m : Mem} {p : Program}
    {rt : STy} :
    ∀ (k : SCont) (v : Val) {o : SOutcome}, SResumeRet env m p rt k v o →
      ∀ {s' : SState}, o = .step s' → s'.mem = m := by
  intro k
  induction k with
  | stop =>
      intro v o h s' he
      cases h with
      | stop => cases he
  | seq b k ih =>
      intro v o h s' he
      cases h with
      | seq hk => exact ih v hk he
  | loop c body k ih =>
      intro v o h s' he
      cases h with
      | loop hk => exact ih v hk he
  | frame env' dest rt' k ih =>
      intro v o h s' he
      cases h with
      | frameSome _ hk => exact sResume_step_mem_private k hk he
      | frameCastFault _ => cases he
      | frameNone hk => exact sResume_step_mem_private k hk he

end Sealean.C.Source

namespace Sealean.C.Source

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
              exact Mem.store_writable_of_ok h b o len

/-- Storing through a heap lvalue preserves every range's in-bounds predicate. -/
theorem storeLValue_inBounds {env : Env} {m : Mem} {lv : SLValue} {src : STy}
    {v : Val} {m' : Mem} (h : storeLValue env m lv src v = .ok m') :
    ∀ (b : Block) (o len : Nat),
      m'.inBounds b o len = m.inBounds b o len := by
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
              exact Mem.store_inBounds_of_ok h b o len

/-- One continuing source step preserves write permission. -/
theorem SStep_writable {s s' : SState} (h : SStep s (.step s')) :
    ∀ (b : Block) (o len : Nat),
      s'.mem.writable b o len = s.mem.writable b o len := by
  intro b o len
  cases h with
  | skipStep hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | seqStep => rfl
  | declOk he hc hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | assignLocal he hc hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | assignHeap he hs hres =>
      have h1 : s'.mem = _ := sResume_step_mem_private _ hres rfl
      rw [h1]
      exact storeLValue_writable hs b o len
  | iteTrue hc => rfl
  | iteFalse hc => rfl
  | loopEnter hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | retNone hrt hres =>
      exact (sResumeRet_step_mem_private _ _ hres rfl) ▸ rfl
  | retSome he hc hres =>
      exact (sResumeRet_step_mem_private _ _ hres rfl) ▸ rfl
  | call hfn hargs => rfl

/-- One continuing source step preserves every range's in-bounds predicate. -/
theorem SStep_inBounds {s s' : SState} (h : SStep s (.step s')) :
    ∀ (b : Block) (o len : Nat),
      s'.mem.inBounds b o len = s.mem.inBounds b o len := by
  intro b o len
  cases h with
  | skipStep hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | seqStep => rfl
  | declOk he hc hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | assignLocal he hc hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | assignHeap he hs hres =>
      have h1 : s'.mem = _ := sResume_step_mem_private _ hres rfl
      rw [h1]
      exact storeLValue_inBounds hs b o len
  | iteTrue hc => rfl
  | iteFalse hc => rfl
  | loopEnter hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | retNone hrt hres =>
      exact (sResumeRet_step_mem_private _ _ hres rfl) ▸ rfl
  | retSome he hc hres =>
      exact (sResumeRet_step_mem_private _ _ hres rfl) ▸ rfl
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

/-- A finite source run to a state preserves every range's in-bounds predicate. -/
theorem SRunN_inBounds {n : Nat} {s s' : SState}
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
          exact (ih ht b o len).trans (SStep_inBounds hstep b o len)

/-- A return step reports the heap it started from. -/
private theorem sStep_ret_mem_private {s : SState} {v : Val} {m' : Mem}
    (h : SStep s (.ret v m')) : m' = s.mem := by
  cases h with
  | skipStep hres => exact absurd rfl (no_ret_resume _ hres v m')
  | declOk he hc hres => exact absurd rfl (no_ret_resume _ hres v m')
  | assignLocal he hc hres => exact absurd rfl (no_ret_resume _ hres v m')
  | assignHeap he hs hres => exact absurd rfl (no_ret_resume _ hres v m')
  | loopEnter hres => exact absurd rfl (no_ret_resume _ hres v m')
  | retNone hrt hres => exact sResumeRet_ret_mem_private _ _ hres rfl
  | retSome he hc hres => exact sResumeRet_ret_mem_private _ _ hres rfl

/-- A finite source run to a return preserves write permission. -/
private theorem sRunN_ret_writable_private {s : SState} {n : Nat} {o : SOutcome}
    (h : SRunN s n o) :
    ∀ {v : Val} {m' : Mem}, o = .ret v m' →
      ∀ (b : Block) (o' len : Nat),
        m'.writable b o' len = s.mem.writable b o' len := by
  induction h with
  | zero => intro v m' he; cases he
  | ret hstep =>
      intro v m' he b o' len
      cases he
      rw [sStep_ret_mem_private hstep]
  | fault hstep => intro v m' he; cases he
  | step hstep ht ih =>
      intro v m' he b o' len
      exact (ih he b o' len).trans (SStep_writable hstep b o' len)

/-- A finite source run to a return preserves every range's in-bounds predicate. -/
private theorem sRunN_ret_inBounds_private {s : SState} {n : Nat} {o : SOutcome}
    (h : SRunN s n o) :
    ∀ {v : Val} {m' : Mem}, o = .ret v m' →
      ∀ (b : Block) (o' len : Nat),
        m'.inBounds b o' len = s.mem.inBounds b o' len := by
  induction h with
  | zero => intro v m' he; cases he
  | ret hstep =>
      intro v m' he b o' len
      cases he
      rw [sStep_ret_mem_private hstep]
  | fault hstep => intro v m' he; cases he
  | step hstep ht ih =>
      intro v m' he b o' len
      exact (ih he b o' len).trans (SStep_inBounds hstep b o' len)

/-- A source halt at a return preserves write permission. -/
theorem SHaltsTo_writable {s : SState} {v : Val} {m' : Mem}
    (h : SHaltsTo s (.ret v m')) :
    ∀ (b : Block) (o len : Nat),
      m'.writable b o len = s.mem.writable b o len := by
  intro b o len
  cases h with
  | ret hrun => exact sRunN_ret_writable_private hrun rfl b o len

/-- A source halt at a return preserves every range's in-bounds predicate. -/
theorem SHaltsTo_inBounds {s : SState} {v : Val} {m' : Mem}
    (h : SHaltsTo s (.ret v m')) :
    ∀ (b : Block) (o len : Nat),
      m'.inBounds b o len = s.mem.inBounds b o len := by
  intro b o len
  cases h with
  | ret hrun => exact sRunN_ret_inBounds_private hrun rfl b o len

end Sealean.C.Source
