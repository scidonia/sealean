/-
The source-pinned C kernel for the nonzero-byte pack routine: the candidate
translation unit in `c/pack_nonzero.c` read through `candidateProgram`, its
byte-view helpers, the parameterized sequential contract and its retained-byte
postcondition, and the total-correctness theorems over the independent source
semantics.

The trusted front end (`Parser`, `Translate`, `emitProgramExpr` and
`checkProgram_sound`) turns the pinned bytes into the emitted term; the kernel
checks the emitted term's verdict and typing, not C-source or compiler
correspondence. The remaining theorems in this module prove the contract over
the emitted term using the reusable source rules in `Sealean.C.Source.Rules`
and the frame lemmas in `Sealean.Contracts.Frame`.
-/

import Sealean.External
import Sealean.C.Source.Candidate
import Sealean.C.Source.Rules
import Sealean.C.Source.SourceRun
import Sealean.Contracts.Frame
import Sealean.Contracts.Assertion
import Sealean.Contracts.Footprint

set_option maxRecDepth 1000000

namespace Sealean.C.Source

open Sealean

candidateProgram cPackProgram
  (entry := "pack_nonzero")
  (sig := ([.ptr .u8, .u64, .ptr .u8, .u64], .u64))
  (src := include_str "../../../c/pack_nonzero.c")

def packByte? (m : Mem) (b : Block) (o : Offset) : Option UInt8 :=
  match m.cell? b o with
  | some (.byte x) => some x
  | _ => none

def packBytes? (m : Mem) (b : Block) (o : Offset) : Nat → Option (List UInt8)
  | 0 => some []
  | n + 1 =>
    match packByte? m b o, packBytes? m b (o + 1) n with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- The source-side retained-byte filter for the pack postcondition. -/
def retainedBytes (x : List UInt8) : List UInt8 := x.filter (fun b => b != 0)

def cPackPre (sb db : Block) (so doff : Offset) (n cap : Nat)
    (args : List Val) (m : Mem) : Prop :=
  args = [.ptr sb so, .int (n : Int), .ptr db doff, .int (cap : Int)] ∧
  sb ≠ 0 ∧ db ≠ 0 ∧ sb ≠ db ∧ n ≤ cap ∧ cap < 2 ^ 64 ∧ n ≤ 2 ^ 63 ∧
  (∃ blkS, m.blocks sb = some blkS ∧ so + n ≤ blkS.size) ∧
  (∃ blkD, m.blocks db = some blkD ∧ doff + cap ≤ blkD.size ∧
      ∀ i, i < cap → blkD.writable (doff + i) = true) ∧
  (∀ i, i < n → ∃ b, packByte? m sb (so + i) = some b) ∧
  (∀ i, i < cap → ∃ b, packByte? m db (doff + i) = some b)

def cPackPost (sb db : Block) (so doff : Offset) (n cap : Nat)
    (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ x d : List UInt8,
    packBytes? m sb so n = some x ∧
    packBytes? m db doff cap = some d ∧
    v = .int (((retainedBytes x).length : Nat) : Int) ∧
    packBytes? m' db doff cap =
      some (retainedBytes x ++ d.drop (retainedBytes x).length) ∧
    packBytes? m' sb so n = some x

def cPackContract (sb db : Block) (so doff : Offset) (n cap : Nat) :
    Sealean.External.SequentialContract where
  pre := cPackPre sb db so doff n cap
  post := cPackPost sb db so doff n cap
  footprint := Sealean.Contracts.Footprint.range db doff cap
  faults := []
  assumptions := []

/-! ## Private proof helpers -/

private def packParams : List (String × STy) :=
  [("src", .ptr .u8), ("n", .u64), ("dst", .ptr .u8), ("cap", .u64)]

private def packInner : SStmt :=
  .seq (.decl "b" .u8 (.index (.var "src" (.ptr .u8)) (.var "i" .u64) .u8))
    (.seq
      (.ite (.cmp .ne (.var "b" .u8) (.num 0 .int))
        (.seq (.assign (.index (.var "dst" (.ptr .u8)) (.var "k" .u64) .u8)
              (.var "b" .u8))
          (.assign (.var "k" .u64)
            (.arith .add (.var "k" .u64) (.num 1 .int) .u64)))
        .skip)
      (.assign (.var "i" .u64)
        (.arith .add (.var "i" .u64) (.num 1 .int) .u64)))

private def packLoopCond : SExpr :=
  .cmp .lt (.var "i" .u64) (.var "n" .u64)

private def packLoopBody : SStmt :=
  .block packInner

private def packLoop : SStmt :=
  .loop packLoopCond packLoopBody

private def packRetStmt : SStmt :=
  .ret (some (.var "k" .u64))

private def packBody : SStmt :=
  .seq (.decl "i" .u64 (.num 0 .int))
    (.seq (.decl "k" .u64 (.num 0 .int))
      (.seq packLoop packRetStmt))

private def packFunc : SFunc where
  name := "pack_nonzero"
  ret := .u64
  params := packParams
  body := packBody

private theorem cPackProgram_lookup :
    cPackProgram.lookup "pack_nonzero" = some packFunc := by
  unfold cPackProgram
  rfl

private theorem packBody_eq :
    packFunc.body = packBody := rfl

/-! ### List and byte-view facts -/

private theorem packBytes?_succ (m : Mem) (b : Block) (o : Offset) (n : Nat) :
    packBytes? m b o (n + 1) =
      match packByte? m b o, packBytes? m b (o + 1) n with
      | some x, some xs => some (x :: xs)
      | _, _ => none := rfl

private theorem add_one_shift (o x : Nat) : o + (x + 1) = o + 1 + x := by
  rw [Nat.add_comm x 1, Nat.add_assoc]

private theorem packBytes?_congr_cells_aux (n : Nat) :
    ∀ (m m' : Mem) (b : Block) (o : Nat),
      (∀ j, j < n → m'.cell? b (o + j) = m.cell? b (o + j)) →
      packBytes? m' b o n = packBytes? m b o n := by
  induction n with
  | zero =>
      intro m m' b o _
      rfl
  | succ k ih =>
      intro m m' b o h
      have h0 : packByte? m' b o = packByte? m b o := by
        unfold packByte?
        have hh := h 0 (Nat.succ_pos k)
        have hh' : m'.cell? b o = m.cell? b o := by simpa using hh
        rw [hh']
      have hrest : ∀ j, j < k → m'.cell? b (o + 1 + j) = m.cell? b (o + 1 + j) := by
        intro j hj
        have hh := h (j + 1) (Nat.succ_lt_succ hj)
        rw [add_one_shift o j] at hh
        exact hh
      have hrec := ih m m' b (o + 1) hrest
      rw [packBytes?_succ, packBytes?_succ, h0, hrec]

private theorem packBytes?_congr_cells {n : Nat} {m m' : Mem} {b : Block} {o : Offset}
    (h : ∀ j, j < n → m'.cell? b (o + j) = m.cell? b (o + j)) :
    packBytes? m' b o n = packBytes? m b o n :=
  packBytes?_congr_cells_aux n m m' b o h

private theorem packByte?_eq_some_cell {m : Mem} {b : Block} {o : Offset} {x : UInt8}
    (h : packByte? m b o = some x) :
    m.cell? b o = some (.byte x) := by
  unfold packByte? at h
  cases hc : m.cell? b o with
  | none => simp [hc] at h
  | some v =>
      cases v with
      | undef => simp [hc] at h
      | frag _ _ _ => simp [hc] at h
      | byte c =>
          simp only [hc, Option.some.injEq] at h
          rw [h]

private theorem packBytes?_exists_of_packByte (n : Nat) :
    ∀ (m : Mem) (b : Block) (o : Nat),
      (∀ i, i < n → ∃ x : UInt8, packByte? m b (o + i) = some x) →
      ∃ xs : List UInt8, packBytes? m b o n = some xs := by
  induction n with
  | zero =>
      intro m b o _
      exact ⟨[], rfl⟩
  | succ k ih =>
      intro m b o h
      obtain ⟨x, hx0⟩ := h 0 (Nat.succ_pos k)
      have hx : packByte? m b o = some x := by simpa using hx0
      have hrest : ∀ i, i < k → ∃ y : UInt8, packByte? m b (o + 1 + i) = some y := by
        intro i hi
        obtain ⟨y, hy⟩ := h (i + 1) (Nat.succ_lt_succ hi)
        rw [add_one_shift o i] at hy
        exact ⟨y, hy⟩
      obtain ⟨xs, hxs⟩ := ih m b (o + 1) hrest
      refine ⟨x :: xs, ?_⟩
      rw [packBytes?_succ, hx, hxs]

private theorem packBytes?_length (n : Nat) :
    ∀ {m : Mem} {b : Block} {o : Nat} {xs : List UInt8},
      packBytes? m b o n = some xs → xs.length = n := by
  induction n with
  | zero =>
      intro m b o xs h
      simp only [packBytes?] at h
      have hxs : xs = [] := (Option.some.inj h).symm
      simp [hxs]
  | succ k ih =>
      intro m b o xs h
      rw [packBytes?_succ] at h
      cases hb : packByte? m b o with
      | none => simp [hb] at h
      | some x =>
          cases hr : packBytes? m b (o + 1) k with
          | none => simp [hb, hr] at h
          | some xs' =>
              simp only [hb, hr, Option.some.injEq] at h
              subst h
              simp [ih hr]

private theorem packBytes?_getByte (n : Nat) :
    ∀ {m : Mem} {b : Block} {o : Nat} {xs : List UInt8} {i : Nat},
      packBytes? m b o n = some xs → i < n →
      packByte? m b (o + i) = some (xs.getD i 0) := by
  induction n with
  | zero =>
      intro m b o xs i _ hi
      omega
  | succ k ih =>
      intro m b o xs i h hi
      rw [packBytes?_succ] at h
      cases hb : packByte? m b o with
      | none => simp [hb] at h
      | some x =>
          cases hr : packBytes? m b (o + 1) k with
          | none => simp [hb, hr] at h
          | some xs' =>
              simp only [hb, hr, Option.some.injEq] at h
              subst h
              cases i with
              | zero =>
                  simpa using hb
              | succ j =>
                  have hj : j < k := Nat.succ_lt_succ_iff.mp hi
                  have hrec := ih hr hj
                  rw [add_one_shift o j, hrec]
                  simp [List.getD]

private theorem packBytes?_of_packByte (n : Nat) :
    ∀ {m : Mem} {b : Block} {o : Nat} {xs : List UInt8},
      xs.length = n →
      (∀ i, i < n → packByte? m b (o + i) = some (xs.getD i 0)) →
      packBytes? m b o n = some xs := by
  induction n with
  | zero =>
      intro m b o xs hlen _
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hlen
  | succ k ih =>
      intro m b o xs hlen h
      cases xs with
      | nil => simp at hlen
      | cons x xs' =>
          have hlen' : xs'.length = k := by simpa using hlen
          have h0 : packByte? m b o = some x := by
            have hh := h 0 (Nat.succ_pos k)
            simpa using hh
          have hrest : ∀ i, i < k →
              packByte? m b (o + 1 + i) = some (xs'.getD i 0) := by
            intro i hi
            have hh := h (i + 1) (Nat.succ_lt_succ hi)
            rw [add_one_shift o i] at hh
            simpa using hh
          have hrec := ih hlen' hrest
          rw [packBytes?_succ, h0, hrec]

private theorem packBytes?_set_byte (n : Nat) :
    ∀ {m m' : Mem} {b : Block} {o : Nat} {L : List UInt8} {k : Nat} {y : UInt8},
      packBytes? m b o n = some L → k < n →
      m'.cell? b (o + k) = some (.byte y) →
      (∀ j, j < n → j ≠ k → m'.cell? b (o + j) = m.cell? b (o + j)) →
      packBytes? m' b o n = some (L.take k ++ y :: L.drop (k + 1)) := by
  induction n with
  | zero =>
      intro m m' b o L k y _ hk _ _
      omega
  | succ n ih =>
      intro m m' b o L k y hL hk hcell hother
      rw [packBytes?_succ] at hL
      cases hb : packByte? m b o with
      | none => simp [hb] at hL
      | some x =>
          cases hr : packBytes? m b (o + 1) n with
          | none => simp [hb, hr] at hL
          | some xs =>
              simp only [hb, hr, Option.some.injEq] at hL
              subst hL
              cases k with
              | zero =>
                  have hc0 : m'.cell? b o = some (.byte y) := by simpa using hcell
                  have hb0 : packByte? m' b o = some y := by
                    unfold packByte?
                    rw [hc0]
                  have hrest : ∀ j, j < n →
                      m'.cell? b (o + 1 + j) = m.cell? b (o + 1 + j) := by
                    intro j hj
                    have hh := hother (j + 1) (by omega) (by omega)
                    rw [add_one_shift o j] at hh
                    exact hh
                  have hrec : packBytes? m' b (o + 1) n = some xs := by
                    rw [packBytes?_congr_cells hrest]
                    exact hr
                  rw [packBytes?_succ, hb0, hrec]
                  simp
              | succ k' =>
                  have hk' : k' < n := by omega
                  have hc0 : packByte? m' b o = packByte? m b o := by
                    have hh := hother 0 (Nat.succ_pos n) (by omega)
                    have hh' : m'.cell? b o = m.cell? b o := by simpa using hh
                    unfold packByte?
                    rw [hh']
                  have hcell' : m'.cell? b (o + 1 + k') = some (.byte y) := by
                    have hh := hcell
                    rw [add_one_shift o k'] at hh
                    exact hh
                  have hother' : ∀ j, j < n → j ≠ k' →
                      m'.cell? b (o + 1 + j) = m.cell? b (o + 1 + j) := by
                    intro j hj hne
                    have hh := hother (j + 1) (by omega) (by omega)
                    rw [add_one_shift o j] at hh
                    exact hh
                  have hrec := ih hr hk' hcell' hother'
                  rw [packBytes?_succ, hc0, hb, hrec]
                  simp [List.take_cons, List.drop_cons, List.take, List.drop, Nat.add_assoc]

private theorem packBytes?_frame_other {m m' : Mem} {db sb : Block}
    {doff cap so n : Nat} {xs : List UInt8}
    (h : Sealean.Contracts.Frame.agreesOutside m m' db doff cap)
    (hne : sb ≠ db) (hb : packBytes? m sb so n = some xs) :
    packBytes? m' sb so n = some xs := by
  have hcells : ∀ j, j < n → m'.cell? sb (so + j) = m.cell? sb (so + j) := by
    intro j _
    exact Sealean.Contracts.Frame.cell_other h sb (so + j) hne
  rw [packBytes?_congr_cells hcells]
  exact hb

private theorem encode_u8_byte (y : UInt8) :
    Chunk.encode .u8 (.int (y.toNat : Int)) = [MemVal.byte y] := by
  simp [Chunk.encode, Chunk.encodeInt, Chunk.size]
  apply UInt8.toNat_inj.mp
  simp [UInt8.toNat_ofNat]
  have h0 : (0 : Int) ≤ (y.toNat : Int) := Int.natCast_nonneg _
  have hlt : (y.toNat : Int) < 256 := by exact_mod_cast y.toNat_lt
  rw [Int.emod_eq_of_lt h0 hlt, Int.toNat_natCast]
  exact Nat.mod_eq_of_lt y.toNat_lt

private theorem take_succ_eq_append_getD (x : List UInt8) (i : Nat) (hi : i < x.length) :
    x.take (i + 1) = x.take i ++ [x.getD i 0] := by
  induction x generalizing i with
  | nil => simp at hi
  | cons a as ih =>
      cases i with
      | zero => simp
      | succ j =>
          have hj : j < as.length := by simpa using hi
          have hrec := ih j hj
          simp [List.take, hrec, List.getD]

private theorem retainedBytes_append_singleton (xs : List UInt8) (b : UInt8) :
    retainedBytes (xs ++ [b]) = retainedBytes xs ++ (if b = 0 then [] else [b]) := by
  unfold retainedBytes
  rw [List.filter_append, List.filter_cons, List.filter_nil]
  by_cases hb : b = 0
  · subst hb
    have h0 : ((0 : UInt8) != 0) = false := by decide
    simp [h0]
  · have h1 : (b != 0) = true := (bne_iff_ne).mpr hb
    simp [h1, hb]

private theorem retainedBytes_take_succ_zero {x : List UInt8} {i : Nat}
    (hi : i < x.length) (h0 : x.getD i 0 = 0) :
    retainedBytes (x.take (i + 1)) = retainedBytes (x.take i) := by
  rw [take_succ_eq_append_getD x i hi, retainedBytes_append_singleton, h0]
  simp

private theorem retainedBytes_take_succ_nonzero {x : List UInt8} {i : Nat}
    (hi : i < x.length) (hb : x.getD i 0 ≠ 0) :
    retainedBytes (x.take (i + 1)) = retainedBytes (x.take i) ++ [x.getD i 0] := by
  rw [take_succ_eq_append_getD x i hi, retainedBytes_append_singleton]
  have hb' : x[i]?.getD 0 ≠ 0 := by
    rw [← List.getD_eq_getElem?_getD]
    exact hb
  simp [hb']

private theorem retainedBytes_length_le (x : List UInt8) (i : Nat) :
    (retainedBytes (x.take i)).length ≤ i := by
  unfold retainedBytes
  calc (List.filter (fun b => b != 0) (x.take i)).length ≤ (x.take i).length :=
        List.length_filter_le _ _
    _ ≤ i := List.length_take_le _ _

private theorem drop_eq_getD_cons {d : List UInt8} {k : Nat} (hk : k < d.length) :
    d.drop k = d.getD k 0 :: d.drop (k + 1) := by
  induction d generalizing k with
  | nil => simp at hk
  | cons a as ih =>
      cases k with
      | zero => rfl
      | succ j =>
          have hj : j < as.length := by simpa using hk
          simp [List.drop, ih hj]

private def packDest (x d : List UInt8) (i : Nat) : List UInt8 :=
  retainedBytes (x.take i) ++ d.drop (retainedBytes (x.take i)).length

private theorem packDest_zero (x d : List UInt8) :
    packDest x d 0 = d := by
  simp [packDest, retainedBytes]

private theorem packDest_succ_zero {x d : List UInt8} {i : Nat}
    (hi : i < x.length) (h0 : x.getD i 0 = 0) :
    packDest x d (i + 1) = packDest x d i := by
  unfold packDest
  rw [retainedBytes_take_succ_zero hi h0]

private theorem packDest_succ_nonzero {x d : List UInt8} {i : Nat}
    (hi : i < x.length)
    (hk : (retainedBytes (x.take i)).length < d.length)
    (hb : x.getD i 0 ≠ 0) :
    (packDest x d i).take (retainedBytes (x.take i)).length ++
        x.getD i 0 :: (packDest x d i).drop ((retainedBytes (x.take i)).length + 1) =
      packDest x d (i + 1) := by
  let P := retainedBytes (x.take i)
  let k := P.length
  have hdrop := drop_eq_getD_cons (d := d) (k := k) hk
  have htake : (packDest x d i).take k = P := by
    change List.take P.length (P ++ d.drop P.length) = P
    exact List.take_left
  have hkdrop : (packDest x d i).drop k = d.drop k := by
    change List.drop P.length (P ++ d.drop P.length) = d.drop P.length
    exact List.drop_left
  have hdropL : (packDest x d i).drop (k + 1) =
      (d.drop k).drop 1 := by
    rw [← List.drop_drop (i := 1) (j := k) (l := packDest x d i)]
    rw [hkdrop]
  have hdrop1 : (d.drop k).drop 1 = d.drop (k + 1) := by
    rw [← List.drop_drop (i := 1) (j := k) (l := d)]
  rw [htake, hdropL, hdrop1]
  unfold packDest
  rw [retainedBytes_take_succ_nonzero hi hb]
  have hlenP : (P ++ [x.getD i 0]).length = k + 1 := by simp [P, k]
  rw [hlenP]
  dsimp only [P, k]
  simp [List.append_assoc]

private theorem packDest_at_length {x d : List UInt8} {n : Nat} (hn : x.length = n) :
    packDest x d n = retainedBytes x ++ d.drop (retainedBytes x).length := by
  unfold packDest
  rw [← hn]
  exact congrArg (fun z => retainedBytes z ++ d.drop (retainedBytes z).length)
    List.take_length

/-! ### Evaluator facts -/

private theorem eval_expr_var {env : Env} {m : Mem} {x : VarName} {t : STy} :
    evalExpr env m (.var x t) =
      (match env x with
       | some v => .ok v
       | none => .error .unboundVariable) := rfl

private theorem eval_expr_index {env : Env} {m : Mem} {a i : SExpr} {t : STy}
    {b : Block} {o : Offset} {k : Int}
    (ha : evalExpr env m a = .ok (.ptr b o))
    (hi : evalExpr env m i = .ok (.int k)) :
    evalExpr env m (.index a i t) =
      (match m.ptrAdd (.ptr b o)
          (Ty.interpret i.ty.target k * (Ty.sizeOf t.target : Int)) with
       | .ok (.ptr b' o') =>
           match Chunk.ofTy? t.target with
           | none => .error .badChunk
           | some c => m.load c b' o'
       | .ok _ => .error .undefinedValue
       | .error f => .error f) := by
  simp [evalExpr, ha, hi]
  rfl

private theorem eval_expr_cmp {env : Env} {m : Mem} {op : SCmpOp}
    {a b : SExpr} {tc : STy} {va vb : Val}
    (hc : STy.usualConversion a.ty b.ty = some tc)
    (ha : evalExpr env m a = .ok va) (hb : evalExpr env m b = .ok vb) :
    evalExpr env m (.cmp op a b) =
      (match castVal a.ty tc va, castVal b.ty tc vb with
       | .ok va', .ok vb' => Val.compare tc.target (cmpOpToVal op) va' vb'
       | .error f, _ => .error f
       | _, .error f => .error f) := by
  simp [evalExpr, hc, ha, hb]
  rfl

private theorem eval_expr_arith {env : Env} {m : Mem} {op : SArithOp}
    {a b : SExpr} {t : STy} {va vb : Val}
    (ha : evalExpr env m a = .ok va) (hb : evalExpr env m b = .ok vb) :
    evalExpr env m (.arith op a b t) =
      (match castVal a.ty t va, castVal b.ty t vb with
       | .ok va', .ok vb' => Val.arith t.target (arithOpToVal op) va' vb'
       | .error f, _ => .error f
       | _, .error f => .error f) := by
  simp [evalExpr, ha, hb]
  rfl

private theorem castVal_u64_self (x : Nat) (hx : x < 2 ^ 64) :
    castVal .u64 .u64 (.int (x : Int)) = .ok (.int (x : Int)) := by
  have h0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
  have hI : (x : Int) < (2 : Int) ^ 64 := by exact_mod_cast hx
  simp [castVal, Val.cast, STy.target, Ty.isInteger, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize]
  exact Int.emod_eq_of_lt h0 hI

private theorem castVal_u8_self (b : UInt8) :
    castVal .u8 .u8 (.int (b.toNat : Int)) = .ok (.int (b.toNat : Int)) := by
  have h0 : (0 : Int) ≤ (b.toNat : Int) := Int.natCast_nonneg _
  have h8 : (b.toNat : Int) < (2 : Int) ^ 8 := by
    have := b.toNat_lt
    exact_mod_cast this
  simp [castVal, Val.cast, STy.target, Ty.isInteger, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize]
  exact Int.emod_eq_of_lt h0 h8

private theorem castVal_u8_int (b : UInt8) :
    castVal .u8 .int (.int (b.toNat : Int)) = .ok (.int (b.toNat : Int)) := by
  have h0 : (0 : Int) ≤ (b.toNat : Int) := Int.natCast_nonneg _
  have h8 : (b.toNat : Int) < (2 : Int) ^ 8 := by
    have := b.toNat_lt
    exact_mod_cast this
  have h32 : (b.toNat : Int) < (2 : Int) ^ 32 := by
    have h : b.toNat < 2 ^ 32 := by
      have := b.toNat_lt
      omega
    exact_mod_cast h
  have hnorm8 : (b.toNat : Int) % 256 = (b.toNat : Int) := by
    simpa using (Int.emod_eq_of_lt h0 h8)
  have hnorm32 : (b.toNat : Int) % 4294967296 = (b.toNat : Int) := by
    simpa using (Int.emod_eq_of_lt h0 h32)
  simp [castVal, Val.cast, STy.target, Ty.isInteger, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize]
  rw [hnorm8, hnorm32]

private theorem castVal_int_int_zero :
    castVal .int .int (.int 0) = .ok (.int 0) := by
  have h0 : (0 : Int) ≤ (0 : Int) := by decide
  have hnorm32 : Val.normalize 32 (0 : Int) = 0 := by
    unfold Val.normalize
    exact Int.emod_eq_of_lt h0 (by decide)
  have hnorm64 : Val.normalize 64 (0 : Int) = 0 := by
    unfold Val.normalize
    exact Int.emod_eq_of_lt h0 (by decide)
  have hsign : Val.signedValue 32 (0 : Int) = 0 := by
    unfold Val.signedValue
    rw [hnorm32]
    simp
  have hint : Ty.interpret .i32 (0 : Int) = 0 := by
    simp [Ty.interpret, Ty.isSigned, Ty.bitWidth, hsign]
  simp [castVal, Val.cast, STy.target, Ty.isInteger, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, hint]
  exact hnorm32

private theorem castVal_int_u64_zero :
    castVal .int .u64 (.int 0) = .ok (.int 0) := by
  have h0 : (0 : Int) ≤ (0 : Int) := by decide
  have hnorm32 : Val.normalize 32 (0 : Int) = 0 := by
    unfold Val.normalize
    exact Int.emod_eq_of_lt h0 (by decide)
  have hnorm64 : Val.normalize 64 (0 : Int) = 0 := by
    unfold Val.normalize
    exact Int.emod_eq_of_lt h0 (by decide)
  have hsign : Val.signedValue 32 (0 : Int) = 0 := by
    unfold Val.signedValue
    rw [hnorm32]
    simp
  have hint : Ty.interpret .i32 (0 : Int) = 0 := by
    simp [Ty.interpret, Ty.isSigned, Ty.bitWidth, hsign]
  simp [castVal, Val.cast, STy.target, Ty.isInteger, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, hint]
  exact hnorm64

private theorem castVal_int_u64_one :
    castVal .int .u64 (.int 1) = .ok (.int 1) := by
  have h0 : (0 : Int) ≤ (1 : Int) := by decide
  have hnorm32 : Val.normalize 32 (1 : Int) = 1 := by
    unfold Val.normalize
    exact Int.emod_eq_of_lt h0 (by decide)
  have hnorm64 : Val.normalize 64 (1 : Int) = 1 := by
    unfold Val.normalize
    exact Int.emod_eq_of_lt h0 (by decide)
  have hsign : Val.signedValue 32 (1 : Int) = 1 := by
    unfold Val.signedValue
    rw [hnorm32]
    simp [show (1 : Int) < (2 : Int) ^ (32 - 1) by decide]
  have hint : Ty.interpret .i32 (1 : Int) = 1 := by
    simp [Ty.interpret, Ty.isSigned, Ty.bitWidth, hsign]
  simp [castVal, Val.cast, STy.target, Ty.isInteger, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, hint]
  exact hnorm64

private theorem val_arith_add_u64 (i k : Nat) (h : i + k < 2 ^ 64) :
    Val.arith .u64 .add (.int (i : Int)) (.int (k : Int)) =
      .ok (.int ((i + k : Nat) : Int)) := by
  have h0i : (0 : Int) ≤ (i : Int) := Int.natCast_nonneg i
  have h0k : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  have hi : (i : Int) < (2 : Int) ^ 64 := by exact_mod_cast (show i < 2 ^ 64 by omega)
  have hk : (k : Int) < (2 : Int) ^ 64 := by exact_mod_cast (show k < 2 ^ 64 by omega)
  have hik : (i : Int) + (k : Int) < (2 : Int) ^ 64 := by
    have : ((i + k : Nat) : Int) < (2 : Int) ^ 64 := by exact_mod_cast h
    omega
  have hIk : (0 : Int) ≤ (i : Int) + (k : Int) := by omega
  have hmodik : ((i : Int) + (k : Int)) % 18446744073709551616 = (i : Int) + (k : Int) := by
    simpa using (Int.emod_eq_of_lt hIk hik)
  have hsum : (i : Int) + (k : Int) = ((i + k : Nat) : Int) := by omega
  simp [Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth, Ty.interpret, Val.normalize]
  rw [hmodik, hsum]

private theorem compare_lt_u64 (i n : Nat) (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) :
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

private theorem compare_ne_i32 (x y : Int) :
    Val.compare .i32 .ne (.int x) (.int y) =
      .ok (.int (if x ≠ y then 1 else 0)) := by
  by_cases h : x = y <;> simp [Val.compare, h]

private theorem evalCond_lt_true (env : Env) (m : Mem) {i n : Nat}
    (hi : env "i" = some (.int (i : Int)))
    (hn : env "n" = some (.int (n : Int)))
    (hlt : i < n) (hn64 : n < 2 ^ 64) :
    evalCond env m packLoopCond = .ok true := by
  have hi64 : i < 2 ^ 64 := Nat.lt_trans hlt hn64
  have ha : evalExpr env m (.var "i" .u64) = .ok (.int (i : Int)) := by
    rw [eval_expr_var, hi]
  have hb : evalExpr env m (.var "n" .u64) = .ok (.int (n : Int)) := by
    rw [eval_expr_var, hn]
  have hconv : STy.usualConversion (SExpr.var "i" .u64).ty (SExpr.var "n" .u64).ty =
      some .u64 := by decide
  have hcmp : evalExpr env m packLoopCond =
      .ok (.int (if decide (i < n) then 1 else 0)) := by
    unfold packLoopCond
    rw [eval_expr_cmp hconv ha hb]
    simp only [SExpr.ty]
    rw [castVal_u64_self i hi64, castVal_u64_self n hn64]
    rw [show (STy.u64).target = Ty.u64 from rfl,
        show cmpOpToVal SCmpOp.lt = Val.CmpOp.lt from rfl]
    exact compare_lt_u64 i n hi64 hn64
  simp [evalCond, hcmp, Val.truthy, hlt]

private theorem evalCond_lt_false (env : Env) (m : Mem) {i n : Nat}
    (hi : env "i" = some (.int (i : Int)))
    (hn : env "n" = some (.int (n : Int)))
    (hge : ¬ i < n) (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalCond env m packLoopCond = .ok false := by
  have ha : evalExpr env m (.var "i" .u64) = .ok (.int (i : Int)) := by
    rw [eval_expr_var, hi]
  have hb : evalExpr env m (.var "n" .u64) = .ok (.int (n : Int)) := by
    rw [eval_expr_var, hn]
  have hconv : STy.usualConversion (SExpr.var "i" .u64).ty (SExpr.var "n" .u64).ty =
      some .u64 := by decide
  have hcmp : evalExpr env m packLoopCond =
      .ok (.int (if decide (i < n) then 1 else 0)) := by
    unfold packLoopCond
    rw [eval_expr_cmp hconv ha hb]
    simp only [SExpr.ty]
    rw [castVal_u64_self i hi64, castVal_u64_self n hn64]
    rw [show (STy.u64).target = Ty.u64 from rfl,
        show cmpOpToVal SCmpOp.lt = Val.CmpOp.lt from rfl]
    exact compare_lt_u64 i n hi64 hn64
  have hfalse : decide (i < n) = false := decide_eq_false hge
  simp [evalCond, hcmp, Val.truthy, hfalse]

private theorem evalCond_ne_zero_false (env : Env) (m : Mem) {b : UInt8}
    (hb : env "b" = some (.int (b.toNat : Int))) (h0 : b = 0) :
    evalCond env m (.cmp .ne (.var "b" .u8) (.num 0 .int)) = .ok false := by
  have hb0 : b.toNat = 0 := by rw [h0]; rfl
  have ha : evalExpr env m (.var "b" .u8) = .ok (.int (b.toNat : Int)) := by
    rw [eval_expr_var, hb]
  have hz : evalExpr env m (.num 0 .int) = .ok (.int 0) := rfl
  have hconv : STy.usualConversion (SExpr.var "b" .u8).ty (SExpr.num 0 .int).ty =
      some .int := by decide
  have hcmp : evalExpr env m (.cmp .ne (.var "b" .u8) (.num 0 .int)) =
      .ok (.int (if (b.toNat : Int) ≠ 0 then 1 else 0)) := by
    rw [eval_expr_cmp hconv ha hz]
    simp only [SExpr.ty]
    rw [castVal_u8_int b, castVal_int_int_zero]
    rw [show (STy.int).target = Ty.i32 from rfl,
        show cmpOpToVal SCmpOp.ne = Val.CmpOp.ne from rfl]
    exact compare_ne_i32 (b.toNat : Int) 0
  have hzero : (b.toNat : Int) = 0 := by rw [hb0]; rfl
  simp [evalCond, hcmp, Val.truthy, hzero]

private theorem evalCond_ne_zero_true (env : Env) (m : Mem) {b : UInt8}
    (hb : env "b" = some (.int (b.toNat : Int))) (hne : b ≠ 0) :
    evalCond env m (.cmp .ne (.var "b" .u8) (.num 0 .int)) = .ok true := by
  have hb0 : b.toNat ≠ 0 := by
    intro hz
    apply hne
    exact UInt8.toNat_inj.mp (by simpa using hz)
  have ha : evalExpr env m (.var "b" .u8) = .ok (.int (b.toNat : Int)) := by
    rw [eval_expr_var, hb]
  have hz : evalExpr env m (.num 0 .int) = .ok (.int 0) := rfl
  have hconv : STy.usualConversion (SExpr.var "b" .u8).ty (SExpr.num 0 .int).ty =
      some .int := by decide
  have hcmp : evalExpr env m (.cmp .ne (.var "b" .u8) (.num 0 .int)) =
      .ok (.int (if (b.toNat : Int) ≠ 0 then 1 else 0)) := by
    rw [eval_expr_cmp hconv ha hz]
    simp only [SExpr.ty]
    rw [castVal_u8_int b, castVal_int_int_zero]
    rw [show (STy.int).target = Ty.i32 from rfl,
        show cmpOpToVal SCmpOp.ne = Val.CmpOp.ne from rfl]
    exact compare_ne_i32 (b.toNat : Int) 0
  have hneI : (b.toNat : Int) ≠ 0 := by
    intro hzI
    exact hb0 (by exact_mod_cast hzI)
  simp [evalCond, hcmp, Val.truthy]
  exact hb0

private theorem eval_inc (env : Env) (m : Mem) (v : String) (x : Nat)
    (hv : env v = some (.int (x : Int))) (hx : x + 1 < 2 ^ 64) :
    evalExpr env m (.arith .add (.var v .u64) (.num 1 .int) .u64) =
      .ok (.int ((x + 1 : Nat) : Int)) := by
  have ha : evalExpr env m (.var v .u64) = .ok (.int (x : Int)) := by
    rw [eval_expr_var, hv]
  have hb : evalExpr env m (.num 1 .int) = .ok (.int 1) := rfl
  rw [eval_expr_arith ha hb]
  simp only [SExpr.ty]
  have hx64 : x < 2 ^ 64 := by omega
  rw [castVal_u64_self x hx64, castVal_int_u64_one]
  rw [show (STy.u64).target = Ty.u64 from rfl]
  rw [show arithOpToVal SArithOp.add = Val.ArithOp.add from rfl]
  exact val_arith_add_u64 x 1 hx

private theorem ptrAdd_nat {m : Mem} {b : Block} {o k : Nat} {blk : Alloc}
    (hblk : m.blocks b = some blk) (hk : o + k ≤ blk.size) :
    m.ptrAdd (.ptr b o) (k : Int) = .ok (.ptr b (o + k)) := by
  simp only [Mem.ptrAdd, hblk]
  have hge : ¬ ((o : Int) + (k : Int)) < 0 := by omega
  rw [if_neg hge]
  have hle : (((o : Int) + (k : Int)).toNat) ≤ blk.size := by omega
  rw [if_pos hle]
  have hto : (((o : Int) + (k : Int)).toNat) = o + k := by omega
  rw [hto]

private theorem mem_load_u8_byte {m : Mem} {b o : Nat} {c : UInt8}
    (h : m.cell? b o = some (.byte c)) :
    m.load .u8 b o = .ok (.int (c.toNat : Int)) := by
  have hnorm : Chunk.interpret .u8 (c.toNat : Int) = (c.toNat : Int) := by
    have h0 : (0 : Int) ≤ (c.toNat : Int) := Int.natCast_nonneg _
    have hlt : (c.toNat : Int) < (2 : Int) ^ 8 := by
      have := c.toNat_lt
      exact_mod_cast this
    simp [Chunk.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize]
    exact Int.emod_eq_of_lt h0 hlt
  unfold Mem.cell? at h
  split at h
  · simp at h
  · rename_i blk hb
    split at h
    · rename_i hlt
      injection h with hv
      have h1 : ¬ o + Chunk.u8.size > blk.size := by
        rw [show Chunk.u8.size = 1 from rfl]
        exact Nat.not_lt.mpr (Nat.succ_le_of_lt hlt)
      have h2 : o % Chunk.u8.align = 0 := by
        rw [show Chunk.u8.align = 1 from rfl]
        exact Nat.mod_one o
      unfold Mem.load
      rw [hb]
      dsimp only
      rw [if_neg h1]
      have h2' : ¬ o % Chunk.u8.align ≠ 0 := by
        rw [h2]
        simp
      rw [if_neg h2']
      simp [Chunk.size, hv, Chunk.decode, Chunk.decodeBytes, hnorm]
    · simp at h

private theorem eval_index_u8 (env : Env) (m : Mem) {b : Block} {o : Nat}
    {aName iName : String} {i : Nat} {c : UInt8}
    (ha : env aName = some (.ptr b o))
    (hi : env iName = some (.int (i : Int)))
    (hi64 : i < 2 ^ 64)
    (hblk : m.blocks b = some blk) (hbound : o + i ≤ blk.size)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalExpr env m (.index (.var aName (.ptr .u8)) (.var iName .u64) .u8) =
      .ok (.int (c.toNat : Int)) := by
  have ha' : evalExpr env m (.var aName (.ptr .u8)) = .ok (.ptr b o) := by
    rw [eval_expr_var, ha]
  have hi' : evalExpr env m (.var iName .u64) = .ok (.int (i : Int)) := by
    rw [eval_expr_var, hi]
  rw [eval_expr_index (t := .u8) ha' hi']
  have hptr : m.ptrAdd (.ptr b o)
      (Ty.interpret (SExpr.var iName .u64).ty.target (i : Int) *
        (Ty.sizeOf (STy.u8).target : Int)) = .ok (.ptr b (o + i)) := by
    show m.ptrAdd (.ptr b o)
      (Ty.interpret .u64 (i : Int) * (Ty.sizeOf Ty.u8 : Int)) = _
    have hiInterp : Ty.interpret .u64 (i : Int) = (i : Int) := by
      have h0 : (0 : Int) ≤ (i : Int) := Int.natCast_nonneg i
      have hI : (i : Int) < (2 : Int) ^ 64 := by exact_mod_cast hi64
      simp [Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize]
      exact Int.emod_eq_of_lt h0 hI
    have hmul : Ty.interpret .u64 (i : Int) * (Ty.sizeOf Ty.u8 : Int) = (i : Int) := by
      rw [hiInterp]
      show (i : Int) * ((Ty.sizeOf Ty.u8 : Nat) : Int) = (i : Int)
      rw [show Ty.sizeOf Ty.u8 = 1 from rfl]
      simp
    rw [hmul]
    exact ptrAdd_nat hblk hbound
  rw [hptr]
  rw [show Chunk.ofTy? (STy.u8).target = some .u8 from rfl]
  exact mem_load_u8_byte hcell

private theorem evalAddr_dst (env : Env) (m : Mem) {db : Block} {doff : Nat}
    {k : Nat} {blk : Alloc}
    (hdst : env "dst" = some (.ptr db doff))
    (hk : env "k" = some (.int (k : Int)))
    (hk64 : k < 2 ^ 64)
    (hblk : m.blocks db = some blk) (hbound : doff + k ≤ blk.size) :
    evalAddr env m (.index (.var "dst" (.ptr .u8)) (.var "k" .u64) .u8) =
      .ok (db, doff + k) := by
  have ha : evalExpr env m (.var "dst" (.ptr .u8)) = .ok (.ptr db doff) := by
    rw [eval_expr_var, hdst]
  have hi : evalExpr env m (.var "k" .u64) = .ok (.int (k : Int)) := by
    rw [eval_expr_var, hk]
  simp only [evalAddr, ha, hi]
  have hptr : m.ptrAdd (.ptr db doff)
      (Ty.interpret (SExpr.var "k" .u64).ty.target (k : Int) *
        (Ty.sizeOf (STy.u8).target : Int)) = .ok (.ptr db (doff + k)) := by
    show m.ptrAdd (.ptr db doff)
      (Ty.interpret .u64 (k : Int) * (Ty.sizeOf Ty.u8 : Int)) = _
    have hkInterp : Ty.interpret .u64 (k : Int) = (k : Int) := by
      have h0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
      have hI : (k : Int) < (2 : Int) ^ 64 := by exact_mod_cast hk64
      simp [Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize]
      exact Int.emod_eq_of_lt h0 hI
    have hmul : Ty.interpret .u64 (k : Int) * (Ty.sizeOf Ty.u8 : Int) = (k : Int) := by
      rw [hkInterp]
      show (k : Int) * ((Ty.sizeOf Ty.u8 : Nat) : Int) = (k : Int)
      rw [show Ty.sizeOf Ty.u8 = 1 from rfl]
      simp
    rw [hmul]
    exact ptrAdd_nat hblk hbound
  rw [hptr]

private theorem storeLValue_dst_eq (env : Env) (m : Mem) {db : Block} {doff : Nat}
    {k : Nat} {b : UInt8} {blk : Alloc}
    (hdst : env "dst" = some (.ptr db doff))
    (hk : env "k" = some (.int (k : Int)))
    (hk64 : k < 2 ^ 64)
    (hblk : m.blocks db = some blk) (hbound : doff + k ≤ blk.size) :
    storeLValue env m
        (.index (.var "dst" (.ptr .u8)) (.var "k" .u64) .u8) .u8
        (.int (b.toNat : Int)) =
      m.store .u8 db (doff + k) (.int (b.toNat : Int)) := by
  have hcast : castVal .u8 .u8 (.int (b.toNat : Int)) = .ok (.int (b.toNat : Int)) :=
    castVal_u8_self b
  have haddr : evalAddr env m
      (.index (.var "dst" (.ptr .u8)) (.var "k" .u64) .u8) = .ok (db, doff + k) :=
    evalAddr_dst env m hdst hk hk64 hblk hbound
  simp only [storeLValue, SLValue.ty, hcast, haddr]
  rw [show Chunk.ofTy? STy.u8.target = some .u8 from rfl]

private def packStoreMem (mem : Mem) (blk : Alloc) (db : Block) (o : Nat) (b : UInt8) :
    Mem :=
  { mem with
    blocks := fun x =>
      if x = db then some (blk.writeRange o (Chunk.encode .u8 (.int (b.toNat : Int))))
      else mem.blocks x }

private theorem mem_store_u8_eq {m : Mem} {blk : Alloc} {db : Block} {o : Nat}
    {b : UInt8}
    (hblk : m.blocks db = some blk) (hsize : o + 1 ≤ blk.size)
    (hw : blk.writable o = true) :
    m.store .u8 db o (.int (b.toNat : Int)) = .ok (packStoreMem m blk db o b) := by
  have hnot : ¬ o + Chunk.u8.size > blk.size := by
    rw [show Chunk.u8.size = 1 from rfl]
    exact Nat.not_lt.mpr (Nat.succ_le_of_lt (by omega))
  have hmod : o % Chunk.u8.align = 0 := by
    rw [show Chunk.u8.align = 1 from rfl]
    exact Nat.mod_one o
  have hcw : blk.canWrite o Chunk.u8.size = true := by
    unfold Alloc.canWrite
    rw [show Chunk.u8.size = 1 from rfl]
    simp [hw]
  unfold Mem.store
  rw [hblk]
  dsimp only
  rw [if_neg hnot]
  have hmod' : ¬ o % Chunk.u8.align ≠ 0 := by rw [hmod]; simp
  rw [if_neg hmod']
  have hcf : ¬ ((!blk.canWrite o Chunk.u8.size) = true) := by rw [hcw]; decide
  rw [if_neg hcf]
  rfl

private theorem packStoreMem_cell_at {mem : Mem} {blk : Alloc} {db : Block}
    {o : Nat} {b : UInt8}
    (hblk : mem.blocks db = some blk) (hsize : o + 1 ≤ blk.size)
    (hw : blk.writable o = true) :
    (packStoreMem mem blk db o b).cell? db o = some (.byte b) := by
  have hlt : o < blk.size := by omega
  have hsize' : o < (blk.writeRange o (Chunk.encode .u8 (.int (b.toNat : Int)))).size := by
    rw [Alloc.writeRange_size]; exact hlt
  unfold Mem.cell?
  have hblocks : (packStoreMem mem blk db o b).blocks db =
      some (blk.writeRange o (Chunk.encode .u8 (.int (b.toNat : Int)))) := by
    simp [packStoreMem]
  rw [hblocks]
  dsimp only
  rw [if_pos hsize']
  have hlen : 0 < (Chunk.encode .u8 (.int (b.toNat : Int))).length := by
    rw [encode_u8_byte]; simp
  rw [encode_u8_byte, Alloc.writeRange_zero blk o [MemVal.byte b] hlen]
  simp

private theorem packStoreMem_cell_other {mem : Mem} {blk : Alloc} {db : Block}
    {o : Nat} {b : UInt8} {j : Nat}
    (hblk : mem.blocks db = some blk) (hj : j ≠ o) :
    (packStoreMem mem blk db o b).cell? db j = mem.cell? db j := by
  have hlen : (Chunk.encode .u8 (.int (b.toNat : Int))).length = 1 := by
    rw [encode_u8_byte]; rfl
  have hout : ¬ (o ≤ j ∧ j < o + (Chunk.encode .u8 (.int (b.toNat : Int))).length) := by
    rw [hlen]; intro h; omega
  unfold Mem.cell?
  have hblocks : (packStoreMem mem blk db o b).blocks db =
      some (blk.writeRange o (Chunk.encode .u8 (.int (b.toNat : Int)))) := by
    simp [packStoreMem]
  rw [hblocks, hblk]
  dsimp only
  by_cases hlt : j < blk.size
  · have hlt' : j < (blk.writeRange o (Chunk.encode .u8 (.int (b.toNat : Int)))).size := by
      rw [Alloc.writeRange_size]; exact hlt
    simp only [hlt, hlt', ite_true]
    rw [Alloc.writeRange_out blk o _ hout]
  · have hlt' : ¬ j < (blk.writeRange o (Chunk.encode .u8 (.int (b.toNat : Int)))).size := by
      rw [Alloc.writeRange_size]; exact hlt
    simp [hlt, hlt']

private theorem packBytes?_packStoreMem_other {mem : Mem} {blk : Alloc} {db sb : Block}
    {o so : Nat} {b : UInt8} {n : Nat} {xs : List UInt8}
    (hne : sb ≠ db) (h : packBytes? mem sb so n = some xs) :
    packBytes? (packStoreMem mem blk db o b) sb so n = some xs := by
  have hcells : ∀ j, j < n → (packStoreMem mem blk db o b).cell? sb (so + j) =
      mem.cell? sb (so + j) := by
    intro j _
    unfold Mem.cell? packStoreMem
    dsimp only
    rw [if_neg hne]
  rw [packBytes?_congr_cells hcells]
  exact h

private theorem packStoreMem_block {mem : Mem} {blk : Alloc} {db : Block}
    {o : Nat} {b : UInt8} :
    (packStoreMem mem blk db o b).blocks db =
      some (blk.writeRange o (Chunk.encode .u8 (.int (b.toNat : Int)))) := by
  unfold packStoreMem
  simp

private theorem packStoreMem_writable {blk : Alloc} {o : Nat} {b : UInt8} {j : Nat} :
    (blk.writeRange o (Chunk.encode .u8 (.int (b.toNat : Int)))).writable j =
      blk.writable j := rfl

private theorem packStoreMem_size {blk : Alloc} {o : Nat} {b : UInt8} :
    (blk.writeRange o (Chunk.encode .u8 (.int (b.toNat : Int)))).size = blk.size := rfl

private theorem frame_to_contracts {m m' : Mem} {db doff cap : Nat}
    (h : Sealean.Contracts.Frame.agreesOutside m m' db doff cap) :
    Sealean.Contracts.agreesOutside m m'
      (Sealean.Contracts.Footprint.range db doff cap) := by
  intro b o hnot
  by_cases hb : b = db
  · have hout : ¬ (doff ≤ o ∧ o < doff + cap) := by
      intro hmem
      apply hnot
      rw [Sealean.Contracts.Footprint.mem_range_iff]
      exact ⟨hb, hmem.1, hmem.2⟩
    rw [hb]
    exact (h.2 o hout).symm
  · unfold Mem.cell?
    rw [h.1 b hb]

/-! ### Initial environment and invariant -/

private def packInitEnv (sb db : Block) (so doff : Offset) (n cap : Nat) : Env :=
  bindParams packFunc.params [.ptr sb so, .int (n : Int), .ptr db doff, .int (cap : Int)]

private theorem packInitEnv_src (sb db : Block) (so doff : Offset) (n cap : Nat) :
    packInitEnv sb db so doff n cap "src" = some (.ptr sb so) := by
  simp [packInitEnv, packFunc, packParams, bindParams]

private theorem packInitEnv_n (sb db : Block) (so doff : Offset) (n cap : Nat) :
    packInitEnv sb db so doff n cap "n" = some (.int (n : Int)) := by
  simp [packInitEnv, packFunc, packParams, bindParams]

private theorem packInitEnv_dst (sb db : Block) (so doff : Offset) (n cap : Nat) :
    packInitEnv sb db so doff n cap "dst" = some (.ptr db doff) := by
  simp [packInitEnv, packFunc, packParams, bindParams]

private theorem packInitEnv_cap (sb db : Block) (so doff : Offset) (n cap : Nat) :
    packInitEnv sb db so doff n cap "cap" = some (.int (cap : Int)) := by
  simp [packInitEnv, packFunc, packParams, bindParams]

private theorem packInitEnv_i (sb db : Block) (so doff : Offset) (n cap : Nat) :
    packInitEnv sb db so doff n cap "i" = none := by
  simp [packInitEnv, packFunc, packParams, bindParams]

private theorem packInitEnv_k (sb db : Block) (so doff : Offset) (n cap : Nat) :
    packInitEnv sb db so doff n cap "k" = none := by
  simp [packInitEnv, packFunc, packParams, bindParams]

private theorem packInitEnv_b (sb db : Block) (so doff : Offset) (n cap : Nat) :
    packInitEnv sb db so doff n cap "b" = none := by
  simp [packInitEnv, packFunc, packParams, bindParams]

private inductive PackInv (sb db : Block) (so doff n cap : Nat)
    (x d : List UInt8) (m0 : Mem) (i : Nat) (env : Env) (mem : Mem) : Prop where
  | mk
    (hsrc : env "src" = some (.ptr sb so))
    (hn : env "n" = some (.int (n : Int)))
    (hdst : env "dst" = some (.ptr db doff))
    (hcap : env "cap" = some (.int (cap : Int)))
    (hi : env "i" = some (.int (i : Int)))
    (hk : env "k" = some (.int (((retainedBytes (x.take i)).length : Nat) : Int)))
    (hile : i ≤ n)
    (hsrcBytes : packBytes? mem sb so n = some x)
    (hdstBytes : packBytes? mem db doff cap = some (packDest x d i))
    (hframe : Sealean.Contracts.Frame.agreesOutside m0 mem db doff cap)
    (hdstBlk : ∃ blkD, mem.blocks db = some blkD ∧ doff + cap ≤ blkD.size ∧
      ∀ j, j < cap → blkD.writable (doff + j) = true)

private theorem env_update_ne_val (env : Env) {x y : VarName} (v : Val) (h : y ≠ x) :
    Env.update env x v y = env y := by
  simp [Env.update, h]

private theorem env_update_same_val (env : Env) (x : VarName) (v : Val) :
    Env.update env x v x = some v := by
  simp [Env.update]

/-! ### One counted-loop body iteration -/

private theorem packLoopStep
    {sb db : Block} {so doff n cap : Nat} {x d : List UInt8} {m0 : Mem}
    {blkS : Alloc} (hblkS : m0.blocks sb = some blkS) (hsizeS : so + n ≤ blkS.size)
    (hsbdb : sb ≠ db) (hle : n ≤ cap) (hcap64 : cap < 2 ^ 64)
    (hxlen : x.length = n) (hdlen : d.length = cap)
    {j : Nat} (hj : j < n) {env : Env} {mem : Mem}
    (hI : PackInv sb db so doff n cap x d m0 j env mem) :
    ∃ (nj : Nat) (env' : Env) (m' : Mem),
      (j + 1 < n ∧ evalCond env' m' packLoopCond = .ok true ∧
        PackInv sb db so doff n cap x d m0 (j + 1) env' m' ∧
        SRunN ⟨env, mem, cPackProgram, .u64, packLoopBody,
              .loop packLoopCond packLoopBody (.seq packRetStmt .stop)⟩ nj
          (.step ⟨env', m', cPackProgram, .u64, packLoopBody,
              .loop packLoopCond packLoopBody (.seq packRetStmt .stop)⟩)) ∨
      (j + 1 = n ∧ evalCond env' m' packLoopCond = .ok false ∧
        PackInv sb db so doff n cap x d m0 n env' m' ∧
        ∃ o : SOutcome,
          SResume env' m' cPackProgram .u64 (.seq packRetStmt .stop) o ∧
          SRunN ⟨env, mem, cPackProgram, .u64, packLoopBody,
              .loop packLoopCond packLoopBody (.seq packRetStmt .stop)⟩ nj o) := by
  -- unpack invariant
  cases hI with
  | mk hsrc hn hdst hcap hi hk hile hsrcBytes hdstBytes hframe hdstBlk =>
  let L : SCont := .loop packLoopCond packLoopBody (.seq packRetStmt .stop)
  let b : UInt8 := x.getD j 0
  have hj64 : j < 2 ^ 64 := by
    have : n < 2 ^ 64 := by omega
    omega
  have hn64 : n < 2 ^ 64 := by omega
  -- source block in current heap
  have hblkSmem : mem.blocks sb = some blkS := by
    have h1 := hframe.1 sb hsbdb
    rw [h1]
    exact hblkS
  have hblkDmem : ∃ blk, mem.blocks db = some blk := by
    obtain ⟨blk, hb, _, _⟩ := hdstBlk
    exact ⟨blk, hb⟩
  -- source byte at position j
  have hsrcByte : packByte? mem sb (so + j) = some b := by
    have h := packBytes?_getByte n hsrcBytes hj
    simpa [b] using h
  have hcellS : mem.cell? sb (so + j) = some (.byte b) := packByte?_eq_some_cell hsrcByte
  have hsourceBound : so + j ≤ blkS.size := by
    have : so + j < so + n := Nat.add_lt_add_left hj so
    omega
  -- evaluate source index and declare b
  have heSrc : evalExpr env mem
      (.index (.var "src" (.ptr .u8)) (.var "i" .u64) .u8) =
      .ok (.int (b.toNat : Int)) :=
    eval_index_u8 env mem hsrc hi hj64 hblkSmem hsourceBound hcellS
  have hcastB : castVal .u8 .u8 (.int (b.toNat : Int)) = .ok (.int (b.toNat : Int)) :=
    castVal_u8_self b
  let envB : Env := Env.update env "b" (.int (b.toNat : Int))
  let rest : SStmt :=
    .seq (.ite (.cmp .ne (.var "b" .u8) (.num 0 .int))
      (.seq (.assign (.index (.var "dst" (.ptr .u8)) (.var "k" .u64) .u8) (.var "b" .u8))
        (.assign (.var "k" .u64) (.arith .add (.var "k" .u64) (.num 1 .int) .u64)))
      .skip)
      (.assign (.var "i" .u64) (.arith .add (.var "i" .u64) (.num 1 .int) .u64))
  let assignI : SStmt :=
    .assign (.var "i" .u64) (.arith .add (.var "i" .u64) (.num 1 .int) .u64)
  have hstep1 : SStep ⟨env, mem, cPackProgram, .u64, packLoopBody, L⟩
      (.step ⟨env, mem, cPackProgram, .u64, packInner, L⟩) := sStep_block
  have hstep2 : SStep ⟨env, mem, cPackProgram, .u64, packInner, L⟩
      (.step ⟨env, mem, cPackProgram, .u64, .decl "b" .u8
        (.index (.var "src" (.ptr .u8)) (.var "i" .u64) .u8),
          .seq rest L⟩) := sStep_seq
  have hstep3 : SStep ⟨env, mem, cPackProgram, .u64,
      .decl "b" .u8 (.index (.var "src" (.ptr .u8)) (.var "i" .u64) .u8),
        .seq rest L⟩
      (.step ⟨envB, mem, cPackProgram, .u64, rest, L⟩) :=
    sStep_decl_seq heSrc hcastB
  have hstep4 : SStep ⟨envB, mem, cPackProgram, .u64, rest, L⟩
      (.step ⟨envB, mem, cPackProgram, .u64,
        .ite (.cmp .ne (.var "b" .u8) (.num 0 .int))
          (.seq (.assign (.index (.var "dst" (.ptr .u8)) (.var "k" .u64) .u8) (.var "b" .u8))
            (.assign (.var "k" .u64) (.arith .add (.var "k" .u64) (.num 1 .int) .u64)))
          .skip,
        .seq assignI L⟩) := sStep_seq
  have hkEnv : envB "k" = some (.int (((retainedBytes (x.take j)).length : Nat) : Int)) := by
    rw [show envB "k" = env "k" from env_update_ne_val env (.int (b.toNat : Int)) (by decide)]
    exact hk
  have hdstEnv : envB "dst" = some (.ptr db doff) := by
    rw [show envB "dst" = env "dst" from env_update_ne_val env (.int (b.toNat : Int)) (by decide)]
    exact hdst
  have hiEnv : envB "i" = some (.int (j : Int)) := by
    rw [show envB "i" = env "i" from env_update_ne_val env (.int (b.toNat : Int)) (by decide)]
    exact hi
  have hnEnv : envB "n" = some (.int (n : Int)) := by
    rw [show envB "n" = env "n" from env_update_ne_val env (.int (b.toNat : Int)) (by decide)]
    exact hn
  have hsrcEnv : envB "src" = some (.ptr sb so) := by
    rw [show envB "src" = env "src" from env_update_ne_val env (.int (b.toNat : Int)) (by decide)]
    exact hsrc
  have hcapEnv : envB "cap" = some (.int (cap : Int)) := by
    rw [show envB "cap" = env "cap" from env_update_ne_val env (.int (b.toNat : Int)) (by decide)]
    exact hcap
  have hbEnv : envB "b" = some (.int (b.toNat : Int)) := env_update_same_val env "b" _
  --
  by_cases hb0 : b = 0
  · -- zero byte: no store, i increments
    let envZ : Env := envB
    let envNext : Env := Env.update envZ "i" (.int ((j + 1 : Nat) : Int))
    have hcondFalse : evalCond envB mem
        (.cmp .ne (.var "b" .u8) (.num 0 .int)) = .ok false :=
      evalCond_ne_zero_false envB mem hbEnv hb0
    have hstep5 : SStep ⟨envB, mem, cPackProgram, .u64,
        .ite (.cmp .ne (.var "b" .u8) (.num 0 .int))
          (.seq (.assign (.index (.var "dst" (.ptr .u8)) (.var "k" .u64) .u8) (.var "b" .u8))
            (.assign (.var "k" .u64) (.arith .add (.var "k" .u64) (.num 1 .int) .u64)))
          .skip,
        .seq assignI L⟩
        (.step ⟨envB, mem, cPackProgram, .u64, .skip, .seq assignI L⟩) :=
      sStep_ite_false hcondFalse
    have hstep6 : SStep ⟨envB, mem, cPackProgram, .u64, .skip, .seq assignI L⟩
        (.step ⟨envB, mem, cPackProgram, .u64, assignI, L⟩) :=
      SStep.skipStep SResume.seq
    let s0 : SState := ⟨env, mem, cPackProgram, .u64, packLoopBody, L⟩
    let sAssignI : SState := ⟨envB, mem, cPackProgram, .u64, assignI, L⟩
    have hprefix : SRunN s0 6 (.step sAssignI) :=
      SRunN.step hstep1 (SRunN.step hstep2 (SRunN.step hstep3
        (SRunN.step hstep4 (SRunN.step hstep5 (SRunN.step hstep6
          (SRunN.zero sAssignI))))))
    -- invariant at j+1
    have hret0 : retainedBytes (x.take (j + 1)) = retainedBytes (x.take j) :=
      retainedBytes_take_succ_zero (by rw [hxlen]; exact hj) hb0
    have henvNext_src : envNext "src" = some (.ptr sb so) := by
      change Env.update envB "i" (.int ((j + 1 : Nat) : Int)) "src" = _
      rw [env_update_ne_val _ _ (by decide)]
      exact hsrcEnv
    have henvNext_n : envNext "n" = some (.int (n : Int)) := by
      change Env.update envB "i" (.int ((j + 1 : Nat) : Int)) "n" = _
      rw [env_update_ne_val _ _ (by decide)]
      exact hnEnv
    have henvNext_dst : envNext "dst" = some (.ptr db doff) := by
      change Env.update envB "i" (.int ((j + 1 : Nat) : Int)) "dst" = _
      rw [env_update_ne_val _ _ (by decide)]
      exact hdstEnv
    have henvNext_cap : envNext "cap" = some (.int (cap : Int)) := by
      change Env.update envB "i" (.int ((j + 1 : Nat) : Int)) "cap" = _
      rw [env_update_ne_val _ _ (by decide)]
      exact hcapEnv
    have henvNext_i : envNext "i" = some (.int ((j + 1 : Nat) : Int)) := by
      change Env.update envB "i" (.int ((j + 1 : Nat) : Int)) "i" = _
      exact env_update_same_val envB "i" _
    have henvNext_k : envNext "k" =
        some (.int (((retainedBytes (x.take (j + 1))).length : Nat) : Int)) := by
      change Env.update envB "i" (.int ((j + 1 : Nat) : Int)) "k" = _
      rw [env_update_ne_val _ _ (by decide), hret0]
      exact hkEnv
    have hinvNext : PackInv sb db so doff n cap x d m0 (j + 1) envNext mem := by
      refine PackInv.mk henvNext_src henvNext_n henvNext_dst henvNext_cap
        henvNext_i henvNext_k ?_ hsrcBytes ?_ hframe hdstBlk
      · omega
      · have hpd : packDest x d (j + 1) = packDest x d j := by
          apply packDest_succ_zero
          · rw [hxlen]; exact hj
          · exact hb0
        rw [hpd]
        exact hdstBytes
    have hincEval : evalExpr envB mem
        (.arith .add (.var "i" .u64) (.num 1 .int) .u64) =
        .ok (.int ((j + 1 : Nat) : Int)) := by
      apply eval_inc envB mem "i" j hiEnv
      omega
    have hincCast : castVal
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u64) (SExpr.num 1 STy.int) STy.u64).ty
        STy.u64 (.int ((j + 1 : Nat) : Int)) = .ok (.int ((j + 1 : Nat) : Int)) := by
      rw [show (SExpr.arith SArithOp.add (SExpr.var "i" STy.u64)
          (SExpr.num 1 STy.int) STy.u64).ty = STy.u64 from rfl]
      apply castVal_u64_self
      omega
    by_cases hlt : j + 1 < n
    · have hcondNext : evalCond envNext mem packLoopCond = .ok true :=
        evalCond_lt_true envNext mem henvNext_i henvNext_n hlt hn64
      have hresNext : SResume envNext mem cPackProgram .u64 L
          (.step ⟨envNext, mem, cPackProgram, .u64, packLoopBody, L⟩) :=
        SResume.loopTrue hcondNext
      have hstep7 : SStep ⟨envB, mem, cPackProgram, .u64, assignI, L⟩
          (.step ⟨envNext, mem, cPackProgram, .u64, packLoopBody, L⟩) :=
        SStep.assignLocal hincEval hincCast hresNext
      have hfinal : SRunN sAssignI 1
          (.step ⟨envNext, mem, cPackProgram, .u64, packLoopBody, L⟩) :=
        SRunN.step hstep7 (SRunN.zero _)
      have hrun := sRunN_append hprefix hfinal
      refine ⟨7, envNext, mem, Or.inl ⟨hlt, hcondNext, hinvNext, ?_⟩⟩
      exact hrun
    · have heq : j + 1 = n := by omega
      have hn64' : (j + 1) < 2 ^ 64 := by omega
      have hcondNext : evalCond envNext mem packLoopCond = .ok false :=
        evalCond_lt_false envNext mem henvNext_i henvNext_n (by omega) hn64' hn64
      let retState : SState := ⟨envNext, mem, cPackProgram, .u64, packRetStmt, .stop⟩
      have hresK : SResume envNext mem cPackProgram .u64 (.seq packRetStmt .stop)
          (.step retState) := SResume.seq
      have hresNext : SResume envNext mem cPackProgram .u64 L (.step retState) :=
        SResume.loopFalse hcondNext hresK
      have hstep7 : SStep ⟨envB, mem, cPackProgram, .u64, assignI, L⟩ (.step retState) :=
        SStep.assignLocal hincEval hincCast hresNext
      have hfinal : SRunN sAssignI 1 (.step retState) :=
        SRunN.step hstep7 (SRunN.zero _)
      have hrun := sRunN_append hprefix hfinal
      have hinvN : PackInv sb db so doff n cap x d m0 n envNext mem := by
        rw [heq] at hinvNext
        exact hinvNext
      refine ⟨7, envNext, mem, Or.inr ⟨heq, hcondNext, hinvN, ?_⟩⟩
      exact ⟨.step retState, hresK, hrun⟩
  · -- nonzero byte: store dst[k], increment k, increment i
    let kNat : Nat := (retainedBytes (x.take j)).length
    have hkLe : kNat ≤ j := retainedBytes_length_le x j
    have hkCap : kNat < cap := by omega
    have hk64 : kNat < 2 ^ 64 := by omega
    have hblkDfacts := hdstBlk
    obtain ⟨blkD, hblkD, hsizeD, hwrD⟩ := hdstBlk
    have hboundD : doff + kNat ≤ blkD.size := by
      have : doff + kNat < doff + cap := Nat.add_lt_add_left hkCap doff
      omega
    have hwK : blkD.writable (doff + kNat) = true := hwrD kNat hkCap
    have hstoreEq : mem.store .u8 db (doff + kNat) (.int (b.toNat : Int)) =
        .ok (packStoreMem mem blkD db (doff + kNat) b) :=
      mem_store_u8_eq hblkD (by omega) hwK
    have hstoreLV : storeLValue envB mem
        (.index (.var "dst" (.ptr .u8)) (.var "k" .u64) .u8) .u8
        (.int (b.toNat : Int)) =
        .ok (packStoreMem mem blkD db (doff + kNat) b) := by
      rw [storeLValue_dst_eq envB mem hdstEnv hkEnv hk64 hblkD hboundD]
      exact hstoreEq
    have heB : evalExpr envB mem (.var "b" .u8) = .ok (.int (b.toNat : Int)) := by
      rw [eval_expr_var, hbEnv]
    have hcondTrue : evalCond envB mem
        (.cmp .ne (.var "b" .u8) (.num 0 .int)) = .ok true :=
      evalCond_ne_zero_true envB mem hbEnv hb0
    let thenSeq : SStmt :=
      .seq (.assign (.index (.var "dst" (.ptr .u8)) (.var "k" .u64) .u8) (.var "b" .u8))
        (.assign (.var "k" .u64) (.arith .add (.var "k" .u64) (.num 1 .int) .u64))
    let assignK : SStmt :=
      .assign (.var "k" .u64) (.arith .add (.var "k" .u64) (.num 1 .int) .u64)
    let assignDst : SStmt :=
      .assign (.index (.var "dst" (.ptr .u8)) (.var "k" .u64) .u8) (.var "b" .u8)
    have hstep5 : SStep ⟨envB, mem, cPackProgram, .u64,
        .ite (.cmp .ne (.var "b" .u8) (.num 0 .int)) thenSeq .skip,
        .seq assignI L⟩
        (.step ⟨envB, mem, cPackProgram, .u64, thenSeq, .seq assignI L⟩) :=
      sStep_ite_true hcondTrue
    have hstep6 : SStep ⟨envB, mem, cPackProgram, .u64, thenSeq, .seq assignI L⟩
        (.step ⟨envB, mem, cPackProgram, .u64, assignDst,
          .seq assignK (.seq assignI L)⟩) := sStep_seq
    have hstep7 : SStep ⟨envB, mem, cPackProgram, .u64, assignDst,
        .seq assignK (.seq assignI L)⟩
        (.step ⟨envB, packStoreMem mem blkD db (doff + kNat) b, cPackProgram, .u64,
          assignK, .seq assignI L⟩) := sStep_assignHeap_seq heB hstoreLV
    let mem1 : Mem := packStoreMem mem blkD db (doff + kNat) b
    have hk1Eval : evalExpr envB mem1
        (.arith .add (.var "k" .u64) (.num 1 .int) .u64) =
        .ok (.int ((kNat + 1 : Nat) : Int)) := by
      apply eval_inc envB mem1 "k" kNat hkEnv
      omega
    have hk1Cast : castVal
        (SExpr.arith SArithOp.add (SExpr.var "k" STy.u64) (SExpr.num 1 STy.int) STy.u64).ty
        STy.u64 (.int ((kNat + 1 : Nat) : Int)) = .ok (.int ((kNat + 1 : Nat) : Int)) := by
      rw [show (SExpr.arith SArithOp.add (SExpr.var "k" STy.u64)
          (SExpr.num 1 STy.int) STy.u64).ty = STy.u64 from rfl]
      apply castVal_u64_self
      omega
    let envK : Env := Env.update envB "k" (.int ((kNat + 1 : Nat) : Int))
    have hstep8 : SStep ⟨envB, mem1, cPackProgram, .u64, assignK, .seq assignI L⟩
        (.step ⟨envK, mem1, cPackProgram, .u64, assignI, L⟩) :=
      sStep_assignLocal_seq hk1Eval hk1Cast
    let s0 : SState := ⟨env, mem, cPackProgram, .u64, packLoopBody, L⟩
    let sAssignI : SState := ⟨envK, mem1, cPackProgram, .u64, assignI, L⟩
    have hprefix : SRunN s0 8 (.step sAssignI) :=
      SRunN.step hstep1 (SRunN.step hstep2 (SRunN.step hstep3
        (SRunN.step hstep4 (SRunN.step hstep5 (SRunN.step hstep6
          (SRunN.step hstep7 (SRunN.step hstep8 (SRunN.zero sAssignI))))))))
    -- next invariant fields
    have hretNonzero : retainedBytes (x.take (j + 1)) =
        retainedBytes (x.take j) ++ [b] := by
      have hbne : x.getD j 0 ≠ 0 := by
        intro hz
        exact hb0 (by simpa [b] using hz)
      exact retainedBytes_take_succ_nonzero (by rw [hxlen]; exact hj) hbne
    have hkNext : (retainedBytes (x.take (j + 1))).length = kNat + 1 := by
      rw [hretNonzero]
      simp [kNat]
    have hdestSet : packBytes? mem1 db doff cap =
        some ((packDest x d j).take kNat ++ b :: (packDest x d j).drop (kNat + 1)) :=
      packBytes?_set_byte cap hdstBytes hkCap
        (packStoreMem_cell_at (mem := mem) (blk := blkD) hblkD (by omega) hwK)
        (by
          intro jj hjj hne
          exact packStoreMem_cell_other (mem := mem) (blk := blkD) hblkD
            (by intro heq; apply hne; omega))
    have hdestNext : packBytes? mem1 db doff cap = some (packDest x d (j + 1)) := by
      rw [hdestSet]
      have hlenD : kNat < d.length := by
        rw [hdlen]; exact hkCap
      congr 1
      have hbne : x.getD j 0 ≠ 0 := by
        intro hz
        exact hb0 (by simpa [b] using hz)
      exact packDest_succ_nonzero (by rw [hxlen]; exact hj) hlenD hbne
    have hsrcNext : packBytes? mem1 sb so n = some x :=
      packBytes?_packStoreMem_other (mem := mem) (blk := blkD) hsbdb hsrcBytes
    have hframeNext : Sealean.Contracts.Frame.agreesOutside m0 mem1 db doff cap := by
      have hst : mem.store .u8 db (doff + kNat) (.int (b.toNat : Int)) =
          .ok mem1 := hstoreEq
      have ho : doff ≤ doff + kNat ∧ doff + kNat + Chunk.size .u8 ≤ doff + cap := by
        simp [Chunk.size]; omega
      exact Sealean.Contracts.Frame.mem_store hframe hst ho
    have hdstBlkNext : ∃ blkD', mem1.blocks db = some blkD' ∧
        doff + cap ≤ blkD'.size ∧ ∀ jj, jj < cap → blkD'.writable (doff + jj) = true := by
      refine ⟨blkD.writeRange (doff + kNat) (Chunk.encode .u8 (.int (b.toNat : Int))), ?_, ?_, ?_⟩
      · exact packStoreMem_block (mem := mem) (blk := blkD) (db := db) (o := doff + kNat) (b := b)
      · rw [packStoreMem_size]; exact hsizeD
      · intro jj hjj
        rw [packStoreMem_writable]; exact hwrD jj hjj
    let envNext : Env := Env.update envK "i" (.int ((j + 1 : Nat) : Int))
    have henvNext_src : envNext "src" = some (.ptr sb so) := by
      change Env.update envK "i" (.int ((j + 1 : Nat) : Int)) "src" = _
      rw [env_update_ne_val _ _ (by decide)]
      change Env.update envB "k" (.int ((kNat + 1 : Nat) : Int)) "src" = _
      rw [env_update_ne_val _ _ (by decide)]
      exact hsrcEnv
    have henvNext_n : envNext "n" = some (.int (n : Int)) := by
      change Env.update envK "i" (.int ((j + 1 : Nat) : Int)) "n" = _
      rw [env_update_ne_val _ _ (by decide)]
      change Env.update envB "k" (.int ((kNat + 1 : Nat) : Int)) "n" = _
      rw [env_update_ne_val _ _ (by decide)]
      exact hnEnv
    have henvNext_dst : envNext "dst" = some (.ptr db doff) := by
      change Env.update envK "i" (.int ((j + 1 : Nat) : Int)) "dst" = _
      rw [env_update_ne_val _ _ (by decide)]
      change Env.update envB "k" (.int ((kNat + 1 : Nat) : Int)) "dst" = _
      rw [env_update_ne_val _ _ (by decide)]
      exact hdstEnv
    have henvNext_cap : envNext "cap" = some (.int (cap : Int)) := by
      change Env.update envK "i" (.int ((j + 1 : Nat) : Int)) "cap" = _
      rw [env_update_ne_val _ _ (by decide)]
      change Env.update envB "k" (.int ((kNat + 1 : Nat) : Int)) "cap" = _
      rw [env_update_ne_val _ _ (by decide)]
      exact hcapEnv
    have henvNext_i : envNext "i" = some (.int ((j + 1 : Nat) : Int)) := by
      change Env.update envK "i" (.int ((j + 1 : Nat) : Int)) "i" = _
      exact env_update_same_val envK "i" _
    have henvNext_k : envNext "k" =
        some (.int (((retainedBytes (x.take (j + 1))).length : Nat) : Int)) := by
      change Env.update envK "i" (.int ((j + 1 : Nat) : Int)) "k" = _
      rw [env_update_ne_val _ _ (by decide)]
      change Env.update envB "k" (.int ((kNat + 1 : Nat) : Int)) "k" = _
      rw [env_update_same_val, hkNext]
    have hinvNext : PackInv sb db so doff n cap x d m0 (j + 1) envNext mem1 := by
      refine PackInv.mk henvNext_src henvNext_n henvNext_dst henvNext_cap
        henvNext_i henvNext_k ?_ hsrcNext hdestNext hframeNext hdstBlkNext
      omega
    have hiK : envK "i" = some (.int (j : Int)) := by
      change Env.update envB "k" (.int ((kNat + 1 : Nat) : Int)) "i" = _
      rw [env_update_ne_val _ _ (by decide)]
      exact hiEnv
    have hincEval : evalExpr envK mem1
        (.arith .add (.var "i" .u64) (.num 1 .int) .u64) =
        .ok (.int ((j + 1 : Nat) : Int)) := by
      apply eval_inc envK mem1 "i" j hiK
      omega
    have hincCast : castVal
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u64) (SExpr.num 1 STy.int) STy.u64).ty
        STy.u64 (.int ((j + 1 : Nat) : Int)) = .ok (.int ((j + 1 : Nat) : Int)) := by
      rw [show (SExpr.arith SArithOp.add (SExpr.var "i" STy.u64)
          (SExpr.num 1 STy.int) STy.u64).ty = STy.u64 from rfl]
      apply castVal_u64_self
      omega
    by_cases hlt : j + 1 < n
    · have hcondNext : evalCond envNext mem1 packLoopCond = .ok true :=
        evalCond_lt_true envNext mem1 henvNext_i henvNext_n hlt hn64
      have hresNext : SResume envNext mem1 cPackProgram .u64 L
          (.step ⟨envNext, mem1, cPackProgram, .u64, packLoopBody, L⟩) :=
        SResume.loopTrue hcondNext
      have hstep9 : SStep ⟨envK, mem1, cPackProgram, .u64, assignI, L⟩
          (.step ⟨envNext, mem1, cPackProgram, .u64, packLoopBody, L⟩) :=
        SStep.assignLocal hincEval hincCast hresNext
      have hfinal : SRunN sAssignI 1
          (.step ⟨envNext, mem1, cPackProgram, .u64, packLoopBody, L⟩) :=
        SRunN.step hstep9 (SRunN.zero _)
      have hrun := sRunN_append hprefix hfinal
      refine ⟨9, envNext, mem1, Or.inl ⟨hlt, hcondNext, hinvNext, ?_⟩⟩
      exact hrun
    · have heq : j + 1 = n := by omega
      have hn64' : (j + 1) < 2 ^ 64 := by omega
      have hcondNext : evalCond envNext mem1 packLoopCond = .ok false :=
        evalCond_lt_false envNext mem1 henvNext_i henvNext_n (by omega) hn64' hn64
      let retState : SState := ⟨envNext, mem1, cPackProgram, .u64, packRetStmt, .stop⟩
      have hresK : SResume envNext mem1 cPackProgram .u64 (.seq packRetStmt .stop)
          (.step retState) := SResume.seq
      have hresNext : SResume envNext mem1 cPackProgram .u64 L (.step retState) :=
        SResume.loopFalse hcondNext hresK
      have hstep9 : SStep ⟨envK, mem1, cPackProgram, .u64, assignI, L⟩ (.step retState) :=
        SStep.assignLocal hincEval hincCast hresNext
      have hfinal : SRunN sAssignI 1 (.step retState) :=
        SRunN.step hstep9 (SRunN.zero _)
      have hrun := sRunN_append hprefix hfinal
      have hinvN : PackInv sb db so doff n cap x d m0 n envNext mem1 := by
        rw [heq] at hinvNext
        exact hinvNext
      refine ⟨9, envNext, mem1, Or.inr ⟨heq, hcondNext, hinvN, ?_⟩⟩
      exact ⟨.step retState, hresK, hrun⟩

/-! ### Contract satisfaction and retained result -/

private theorem packInitInv
    (sb db : Block) (so doff n cap : Nat) (x d : List UInt8) (m : Mem)
    (hblkD : ∃ blkD, m.blocks db = some blkD ∧ doff + cap ≤ blkD.size ∧
      ∀ j, j < cap → blkD.writable (doff + j) = true)
    (hx : packBytes? m sb so n = some x)
    (hd : packBytes? m db doff cap = some d) :
    PackInv sb db so doff n cap x d m 0
      (Env.update (Env.update (packInitEnv sb db so doff n cap) "i" (.int 0))
        "k" (.int 0)) m := by
  have henv_i : (Env.update (Env.update (packInitEnv sb db so doff n cap) "i" (.int 0))
      "k" (.int 0)) "i" = some (.int 0) := by
    rw [env_update_ne_val _ _ (by decide)]
    exact env_update_same_val _ _ _
  have henv_k : (Env.update (Env.update (packInitEnv sb db so doff n cap) "i" (.int 0))
      "k" (.int 0)) "k" = some (.int 0) := env_update_same_val _ _ _
  have henv_src : (Env.update (Env.update (packInitEnv sb db so doff n cap) "i" (.int 0))
      "k" (.int 0)) "src" = some (.ptr sb so) := by
    rw [env_update_ne_val _ _ (by decide), env_update_ne_val _ _ (by decide)]
    exact packInitEnv_src sb db so doff n cap
  have henv_n : (Env.update (Env.update (packInitEnv sb db so doff n cap) "i" (.int 0))
      "k" (.int 0)) "n" = some (.int (n : Int)) := by
    rw [env_update_ne_val _ _ (by decide), env_update_ne_val _ _ (by decide)]
    exact packInitEnv_n sb db so doff n cap
  have henv_dst : (Env.update (Env.update (packInitEnv sb db so doff n cap) "i" (.int 0))
      "k" (.int 0)) "dst" = some (.ptr db doff) := by
    rw [env_update_ne_val _ _ (by decide), env_update_ne_val _ _ (by decide)]
    exact packInitEnv_dst sb db so doff n cap
  have henv_cap : (Env.update (Env.update (packInitEnv sb db so doff n cap) "i" (.int 0))
      "k" (.int 0)) "cap" = some (.int (cap : Int)) := by
    rw [env_update_ne_val _ _ (by decide), env_update_ne_val _ _ (by decide)]
    exact packInitEnv_cap sb db so doff n cap
  refine PackInv.mk henv_src henv_n henv_dst henv_cap henv_i ?_ (by omega) hx ?_
    (Sealean.Contracts.Frame.refl m db doff cap) hblkD
  · have hret : retainedBytes (x.take 0) = [] := by simp [retainedBytes]
    rw [hret]
    simpa using henv_k
  · have hd0 : packDest x d 0 = d := packDest_zero x d
    rw [hd0]
    exact hd

private theorem packLoopRun
    (sb db : Block) (so doff n cap : Nat) {args : List Val} {m : Mem}
    (hpre : cPackPre sb db so doff n cap args m) :
    ∃ (r : SourceResult),
      CReturns cPackProgram "pack_nonzero" args m r ∧
      cPackPost sb db so doff n cap args m r.v r.mem ∧
      Sealean.Contracts.agreesOutside m r.mem
        (Sealean.Contracts.Footprint.range db doff cap) := by
  obtain ⟨hargs, hsb0, hdb0, hsbdb, hle, hcap64, hn63, hblkS, hblkD, hsrcBytes,
    hdstBytes⟩ := hpre
  obtain ⟨blkS, hblkSm, hsizeS⟩ := hblkS
  obtain ⟨blkD, hblkDm, hsizeD, hwrD⟩ := hblkD
  obtain ⟨x, hx⟩ := packBytes?_exists_of_packByte n m sb so hsrcBytes
  obtain ⟨d, hd⟩ := packBytes?_exists_of_packByte cap m db doff hdstBytes
  have hxlen : x.length = n := packBytes?_length n hx
  have hdlen : d.length = cap := packBytes?_length cap hd
  have hn64 : n < 2 ^ 64 := by omega
  have hblkD' : ∃ blkD, m.blocks db = some blkD ∧ doff + cap ≤ blkD.size ∧
      ∀ j, j < cap → blkD.writable (doff + j) = true := ⟨blkD, hblkDm, hsizeD, hwrD⟩
  let env0 := packInitEnv sb db so doff n cap
  let env1 := Env.update env0 "i" (.int 0)
  let env2 := Env.update env1 "k" (.int 0)
  let kLoop : SCont := .seq packRetStmt .stop
  let loopState : SState := ⟨env2, m, cPackProgram, .u64, packLoop, kLoop⟩
  have hinitState : initState packFunc cPackProgram
      [.ptr sb so, .int (n : Int), .ptr db doff, .int (cap : Int)] m =
      ⟨env0, m, cPackProgram, .u64, packBody, .stop⟩ := rfl
  -- initial five steps to the loop state
  have h1 : SStep ⟨env0, m, cPackProgram, .u64, packBody, .stop⟩
      (.step ⟨env0, m, cPackProgram, .u64,
        .decl "i" .u64 (.num 0 .int),
        .seq (.seq (.decl "k" .u64 (.num 0 .int))
            (.seq packLoop packRetStmt)) .stop⟩) := sStep_seq
  have h2 : SStep ⟨env0, m, cPackProgram, .u64,
      .decl "i" .u64 (.num 0 .int),
      .seq (.seq (.decl "k" .u64 (.num 0 .int))
          (.seq packLoop packRetStmt)) .stop⟩
      (.step ⟨env1, m, cPackProgram, .u64,
        .seq (.decl "k" .u64 (.num 0 .int)) (.seq packLoop packRetStmt),
        .stop⟩) :=
    sStep_decl_seq (v := .int 0) (v' := .int 0) rfl castVal_int_u64_zero
  have h3 : SStep ⟨env1, m, cPackProgram, .u64,
      .seq (.decl "k" .u64 (.num 0 .int)) (.seq packLoop packRetStmt), .stop⟩
      (.step ⟨env1, m, cPackProgram, .u64,
        .decl "k" .u64 (.num 0 .int), .seq (.seq packLoop packRetStmt) .stop⟩) :=
    sStep_seq
  have h4 : SStep ⟨env1, m, cPackProgram, .u64,
      .decl "k" .u64 (.num 0 .int), .seq (.seq packLoop packRetStmt) .stop⟩
      (.step ⟨env2, m, cPackProgram, .u64,
        .seq packLoop packRetStmt, .stop⟩) :=
    sStep_decl_seq (v := .int 0) (v' := .int 0) rfl castVal_int_u64_zero
  have h5 : SStep ⟨env2, m, cPackProgram, .u64,
      .seq packLoop packRetStmt, .stop⟩
      (.step loopState) := sStep_seq
  have hprefix5 : SRunN ⟨env0, m, cPackProgram, .u64, packBody, .stop⟩ 5
      (.step loopState) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3
      (SRunN.step h4 (SRunN.step h5 (SRunN.zero loopState)))))
  have hinv0 : PackInv sb db so doff n cap x d m 0 env2 m :=
    packInitInv sb db so doff n cap x d m hblkD' hx hd
  -- evaluate the loop and the return
  have hloopResult : ∃ (nL : Nat) (envN : Env) (mN : Mem) (o : SOutcome),
      PackInv sb db so doff n cap x d m n envN mN ∧
      evalCond envN mN packLoopCond = .ok false ∧
      SResume envN mN cPackProgram .u64 kLoop o ∧
      SRunN loopState nL o := by
    by_cases hn0 : n = 0
    · subst hn0
      have hiEnv2 : env2 "i" = some (.int 0) := by
        unfold env2 env1
        rw [env_update_ne_val _ _ (by decide)]
        exact env_update_same_val _ _ _
      have hnEnv2 : env2 "n" = some (.int (0 : Int)) := by
        unfold env2 env1
        rw [env_update_ne_val _ _ (by decide), env_update_ne_val _ _ (by decide)]
        exact packInitEnv_n sb db so doff 0 cap
      have hcondF : evalCond env2 m packLoopCond = .ok false :=
        evalCond_lt_false env2 m hiEnv2 hnEnv2 (by decide) (by decide) (by decide)
      let retState : SState := ⟨env2, m, cPackProgram, .u64, packRetStmt, .stop⟩
      have hresK : SResume env2 m cPackProgram .u64 kLoop (.step retState) := SResume.seq
      obtain ⟨nL, hrun⟩ := sRunN_loop_exit (c := packLoopCond) (body := packLoopBody)
        (k := kLoop) (o := .step retState) hcondF hresK
      exact ⟨nL, env2, m, .step retState, hinv0, hcondF, hresK, hrun⟩
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hiEnv2 : env2 "i" = some (.int 0) := by
        unfold env2 env1
        rw [env_update_ne_val _ _ (by decide)]
        exact env_update_same_val _ _ _
      have hnEnv2 : env2 "n" = some (.int (n : Int)) := by
        unfold env2 env1
        rw [env_update_ne_val _ _ (by decide), env_update_ne_val _ _ (by decide)]
        exact packInitEnv_n sb db so doff n cap
      have hcond0 : evalCond env2 m packLoopCond = .ok true :=
        evalCond_lt_true env2 m hiEnv2 hnEnv2 hnpos hn64
      obtain ⟨nL, envN, mN, o, hinvN, hcondN, hresN, hrunL⟩ :=
        sRunN_loop_counted
          (fun i env mem => PackInv sb db so doff n cap x d m i env mem)
          hnpos hcond0 hinv0
          (fun j envj mj hj hI =>
            packLoopStep hblkSm hsizeS hsbdb hle hcap64 hxlen hdlen hj hI)
      exact ⟨nL, envN, mN, o, hinvN, hcondN, hresN, hrunL⟩
  obtain ⟨nL, envN, mN, o, hinvN, hcondN, hresK, hrunL⟩ := hloopResult
  -- unpack final invariant
  cases hinvN with
  | mk hsrc hn hdst hcap hi hk hile hsrcBytesN hdstBytesN hframeN hdstBlkN =>
  have hkN : (retainedBytes (x.take n)).length = (retainedBytes x).length := by
    have htake : x.take n = x := by rw [← hxlen]; exact List.take_length
    rw [htake]
  have hkVal : envN "k" = some (.int (((retainedBytes x).length : Nat) : Int)) := by
    rw [← hkN]
    exact hk
  -- resumption through ret k
  have heRet : evalExpr envN mN (.var "k" .u64) =
      .ok (.int (((retainedBytes x).length : Nat) : Int)) := by
    rw [eval_expr_var, hkVal]
  have hlen64 : (retainedBytes x).length < 2 ^ 64 := by
    have h1 : (retainedBytes x).length ≤ x.length := by
      unfold retainedBytes
      exact List.length_filter_le _ _
    rw [hxlen] at h1
    omega
  have hcRet : castVal (SExpr.var "k" STy.u64).ty STy.u64
      (.int (((retainedBytes x).length : Nat) : Int)) =
      .ok (.int (((retainedBytes x).length : Nat) : Int)) := by
    rw [show (SExpr.var "k" STy.u64).ty = STy.u64 from rfl]
    apply castVal_u64_self
    exact hlen64
  have hloopRet : ∃ (nR : Nat),
      SRunN loopState nR (.ret (.int (((retainedBytes x).length : Nat) : Int)) mN) := by
    have hresK' : SResume envN mN cPackProgram STy.u64 (.seq packRetStmt SCont.stop) o := by
      simpa [kLoop] using hresK
    cases hresK' with
    | seq =>
        have hretStep : SStep ⟨envN, mN, cPackProgram, .u64, packRetStmt, .stop⟩
            (.ret (.int (((retainedBytes x).length : Nat) : Int)) mN) :=
          sStep_retSome_stop heRet hcRet
        have hrunRet := sRunN_append (h := hrunL) (SRunN.ret hretStep)
        exact ⟨_, hrunRet⟩
  obtain ⟨nR, hrunRet⟩ := hloopRet
  have hfull : SRunN ⟨env0, m, cPackProgram, .u64, packBody, .stop⟩ (5 + nR)
      (.ret (.int (((retainedBytes x).length : Nat) : Int)) mN) :=
    sRunN_append hprefix5 hrunRet
  let r : SourceResult := ⟨.int (((retainedBytes x).length : Nat) : Int), mN⟩
  have hCR : CReturns cPackProgram "pack_nonzero" args m r := by
    refine ⟨packFunc, cPackProgram_lookup, ?_⟩
    have hstate : initState packFunc cPackProgram args m =
        ⟨env0, m, cPackProgram, .u64, packBody, .stop⟩ := by
      rw [hargs]
      exact hinitState
    rw [hstate]
    exact SHaltsTo.ret hfull
  have hPost : cPackPost sb db so doff n cap args m r.v r.mem := by
    refine ⟨x, d, hx, hd, rfl, ?_, ?_⟩
    · have hpd : packDest x d n = retainedBytes x ++ d.drop (retainedBytes x).length :=
        packDest_at_length hxlen
      rw [← hpd]
      exact hdstBytesN
    · exact hsrcBytesN
  have hFrame : Sealean.Contracts.agreesOutside m mN
      (Sealean.Contracts.Footprint.range db doff cap) := frame_to_contracts hframeN
  exact ⟨r, hCR, hPost, hFrame⟩

theorem cPack_satisfies (sb db : Sealean.Block) (so doff : Sealean.Offset)
    (n cap : Nat) :
    Sealean.External.SequentialContract.Satisfies
      (Sealean.C.Source.cPackContract sb db so doff n cap)
      Sealean.C.Source.defaultExternRegistry Sealean.C.Source.cPackProgram
      "pack_nonzero" := by
  intro args m hpre
  obtain ⟨r, hCR, hPost, hFrame⟩ := packLoopRun sb db so doff n cap hpre
  refine ⟨r, hCR, hPost, hFrame, ?_, ?_⟩
  · intro fl hfaults
    rcases hfaults with ⟨f, hlookup, hfaultHalt⟩
    have hf : f = packFunc := by
      rw [cPackProgram_lookup] at hlookup
      exact (Option.some.inj hlookup).symm
    rw [hf] at hfaultHalt
    rcases hCR with ⟨f', hlookup', hretHalt⟩
    have hf' : f' = packFunc := by
      rw [cPackProgram_lookup] at hlookup'
      exact (Option.some.inj hlookup').symm
    rw [hf'] at hretHalt
    have heq := SHaltsTo_deterministic hfaultHalt hretHalt
    cases heq
  · intro pair hpair
    simp [cPackContract] at hpair ⊢

theorem cPack_result (sb db : Sealean.Block) (so doff : Sealean.Offset)
    (n cap : Nat) {args : List Sealean.Val} {m : Sealean.Mem}
    (hpre : Sealean.C.Source.cPackPre sb db so doff n cap args m) :
    ∃ r : Sealean.C.Source.SourceResult,
      Sealean.C.Source.AllMaximalSourceRunsReturn Sealean.C.Source.cPackProgram
        "pack_nonzero" args m r ∧
      Sealean.C.Source.cPackPost sb db so doff n cap args m r.v r.mem ∧
      Sealean.Contracts.agreesOutside m r.mem
        (Sealean.Contracts.Footprint.range db doff cap) := by
  have hs := cPack_satisfies sb db so doff n cap
  have hsingle := Sealean.External.SequentialContract.toSingleThreadTheorem
    (c := cPackContract sb db so doff n cap) hs rfl
  unfold Sealean.External.SingleThreadTheorem at hsingle
  obtain ⟨r, hCRall, hAll⟩ := hsingle args m hpre
  obtain ⟨r₀, hCR, hPost0, hFrame0, _, _⟩ := hs args m hpre
  -- hCR and hAll agree on the unique return
  have hAllKeep := hAll
  rcases hCR with ⟨f, hlookup, hhalts⟩
  rcases hAll with ⟨g, hlookupg, hhaltsg, _, _, _⟩
  rw [cPackProgram_lookup] at hlookup
  rw [cPackProgram_lookup] at hlookupg
  have hfg : f = packFunc := (Option.some.inj hlookup).symm
  have hgg : g = packFunc := (Option.some.inj hlookupg).symm
  rw [hfg] at hhalts
  rw [hgg] at hhaltsg
  have heq := SHaltsTo_deterministic hhalts hhaltsg
  injection heq with hv hm
  exact ⟨r, hAllKeep, by simpa [hv, hm, cPackContract] using hPost0,
    by simpa [hm, cPackContract] using hFrame0⟩

/-! ## Concrete non-vacuity witnesses -/

private def packWitnessSourceAlloc : Alloc :=
  { size := 3
    data := fun j => match j with
      | 0 => .byte 7
      | 1 => .byte 0
      | 2 => .byte 9
      | _ => .undef
    writable := fun _ => true }

private def packWitnessDestAlloc : Alloc :=
  { size := 4
    data := fun j => match j with
      | 0 => .byte 40
      | 1 => .byte 41
      | 2 => .byte 42
      | 3 => .byte 43
      | _ => .undef
    writable := fun _ => true }

private def packWitnessMem : Mem :=
  { blocks := fun b =>
      if b = 1 then some packWitnessSourceAlloc
      else if b = 2 then some packWitnessDestAlloc
      else none
    next := 3 }

private def packEmptyAlloc : Alloc :=
  { size := 0, data := fun _ => .undef, writable := fun _ => true }

private def packEmptyMem : Mem :=
  { blocks := fun b =>
      if b = 1 then some packEmptyAlloc
      else if b = 2 then some packEmptyAlloc
      else none
    next := 3 }

private def packWitnessArgs : List Val :=
  [.ptr 1 0, .int 3, .ptr 2 0, .int 4]

private def packEmptyArgs : List Val :=
  [.ptr 1 0, .int 0, .ptr 2 0, .int 0]

private theorem packWitness_source_bytes :
    packBytes? packWitnessMem 1 0 3 = some [7, 0, 9] := by decide

private theorem packWitness_dest_bytes :
    packBytes? packWitnessMem 2 0 4 = some [40, 41, 42, 43] := by decide

private theorem packWitness_pre :
    cPackPre 1 2 0 0 3 4 packWitnessArgs packWitnessMem := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_⟩
  · exact ⟨packWitnessSourceAlloc, by simp [packWitnessMem], by decide⟩
  · refine ⟨packWitnessDestAlloc, ?_, by decide, ?_⟩
    · simp [packWitnessMem]
    · intro i _
      rfl
  · intro i hi
    exact ⟨_, packBytes?_getByte 3 (m := packWitnessMem) (b := 1) (o := 0)
      (xs := [7, 0, 9]) packWitness_source_bytes hi⟩
  · intro i hi
    exact ⟨_, packBytes?_getByte 4 (m := packWitnessMem) (b := 2) (o := 0)
      (xs := [40, 41, 42, 43]) packWitness_dest_bytes hi⟩

private theorem packEmpty_pre :
    cPackPre 1 2 0 0 0 0 packEmptyArgs packEmptyMem := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_⟩
  · exact ⟨packEmptyAlloc, by simp [packEmptyMem], by decide⟩
  · refine ⟨packEmptyAlloc, ?_, by decide, ?_⟩
    · simp [packEmptyMem]
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)

private theorem packEmptyHalts :
    SHaltsTo (initState packFunc cPackProgram packEmptyArgs packEmptyMem)
      (.ret (.int 0) packEmptyMem) := by
  let env0 := packInitEnv 1 2 0 0 0 0
  let env1 := Env.update env0 "i" (.int 0)
  let env2 := Env.update env1 "k" (.int 0)
  let kLoop : SCont := .seq packRetStmt .stop
  let s0 : SState := ⟨env0, packEmptyMem, cPackProgram, .u64, packBody, .stop⟩
  let loopState : SState := ⟨env2, packEmptyMem, cPackProgram, .u64, packLoop, kLoop⟩
  have hinit : initState packFunc cPackProgram packEmptyArgs packEmptyMem = s0 := rfl
  have h1 : SStep s0 (.step ⟨env0, packEmptyMem, cPackProgram, .u64,
      .decl "i" .u64 (.num 0 .int),
      .seq (.seq (.decl "k" .u64 (.num 0 .int))
          (.seq packLoop packRetStmt)) .stop⟩) := sStep_seq
  have h2 : SStep ⟨env0, packEmptyMem, cPackProgram, .u64,
      .decl "i" .u64 (.num 0 .int),
      .seq (.seq (.decl "k" .u64 (.num 0 .int))
          (.seq packLoop packRetStmt)) .stop⟩
      (.step ⟨env1, packEmptyMem, cPackProgram, .u64,
        .seq (.decl "k" .u64 (.num 0 .int)) (.seq packLoop packRetStmt),
        .stop⟩) :=
    sStep_decl_seq (v := .int 0) (v' := .int 0) rfl castVal_int_u64_zero
  have h3 : SStep ⟨env1, packEmptyMem, cPackProgram, .u64,
      .seq (.decl "k" .u64 (.num 0 .int)) (.seq packLoop packRetStmt), .stop⟩
      (.step ⟨env1, packEmptyMem, cPackProgram, .u64,
        .decl "k" .u64 (.num 0 .int), .seq (.seq packLoop packRetStmt) .stop⟩) :=
    sStep_seq
  have h4 : SStep ⟨env1, packEmptyMem, cPackProgram, .u64,
      .decl "k" .u64 (.num 0 .int), .seq (.seq packLoop packRetStmt) .stop⟩
      (.step ⟨env2, packEmptyMem, cPackProgram, .u64,
        .seq packLoop packRetStmt, .stop⟩) :=
    sStep_decl_seq (v := .int 0) (v' := .int 0) rfl castVal_int_u64_zero
  have h5 : SStep ⟨env2, packEmptyMem, cPackProgram, .u64,
      .seq packLoop packRetStmt, .stop⟩
      (.step loopState) := sStep_seq
  have hrun5 : SRunN s0 5 (.step loopState) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3
      (SRunN.step h4 (SRunN.step h5 (SRunN.zero loopState)))))
  have hi2 : env2 "i" = some (.int 0) := by
    change Env.update (Env.update env0 "i" (.int 0)) "k" (.int 0) "i" = _
    rw [env_update_ne_val _ _ (by decide)]
    exact env_update_same_val env0 "i" (.int 0)
  have hn2 : env2 "n" = some (.int (0 : Int)) := by
    change Env.update (Env.update env0 "i" (.int 0)) "k" (.int 0) "n" = _
    rw [env_update_ne_val _ _ (by decide)]
    change Env.update env0 "i" (.int 0) "n" = _
    rw [env_update_ne_val _ _ (by decide)]
    exact packInitEnv_n 1 2 0 0 0 0
  have hk2 : env2 "k" = some (.int 0) := by
    change Env.update (Env.update env0 "i" (.int 0)) "k" (.int 0) "k" = _
    exact env_update_same_val _ _ _
  have hcondF : evalCond env2 packEmptyMem packLoopCond = .ok false :=
    evalCond_lt_false env2 packEmptyMem hi2 hn2 (by decide) (by decide) (by decide)
  let retState : SState := ⟨env2, packEmptyMem, cPackProgram, .u64, packRetStmt, .stop⟩
  have hresK : SResume env2 packEmptyMem cPackProgram .u64 kLoop (.step retState) :=
    SResume.seq
  have hstepLoop : SStep loopState (.step retState) :=
    sStep_loop_false (c := packLoopCond) (body := packLoopBody) (k := kLoop)
      hcondF hresK
  have heRet : evalExpr env2 packEmptyMem (.var "k" .u64) = .ok (.int 0) := by
    rw [eval_expr_var, hk2]
  have hcRet : castVal (SExpr.var "k" STy.u64).ty STy.u64 (.int 0) = .ok (.int 0) := by
    rw [show (SExpr.var "k" STy.u64).ty = STy.u64 from rfl]
    apply castVal_u64_self
    decide
  have hstepRet : SStep retState (.ret (.int 0) packEmptyMem) :=
    sStep_retSome_stop heRet hcRet
  have hrunLoop : SRunN loopState 1 (.step retState) :=
    SRunN.step hstepLoop (SRunN.zero retState)
  have hrunRet : SRunN retState 1 (.ret (.int 0) packEmptyMem) :=
    SRunN.ret hstepRet
  have hrunAll : SRunN s0 (5 + 1 + 1) (.ret (.int 0) packEmptyMem) :=
    sRunN_append (sRunN_append hrun5 hrunLoop) hrunRet
  have hhalts : SHaltsTo s0 (.ret (.int 0) packEmptyMem) := SHaltsTo.ret hrunAll
  rw [hinit]
  exact hhalts

example :
    ∃ r : SourceResult,
      AllMaximalSourceRunsReturn cPackProgram "pack_nonzero" packWitnessArgs packWitnessMem r ∧
      CReturns cPackProgram "pack_nonzero" packWitnessArgs packWitnessMem r ∧
      r.v = .int 2 ∧
      packBytes? r.mem 2 0 4 = some [7, 9, 42, 43] ∧
      packBytes? r.mem 1 0 3 = some [7, 0, 9] ∧
      Sealean.Contracts.agreesOutside packWitnessMem r.mem
        (Sealean.Contracts.Footprint.range 2 0 4) := by
  obtain ⟨r, hAll, hPost, hFrame⟩ :=
    cPack_result 1 2 0 0 3 4 packWitness_pre
  obtain ⟨x, d, hx, hd, hv, hdst, hsrc⟩ := hPost
  have hxW : packBytes? packWitnessMem 1 0 3 = some x := hx
  have hxEq : x = [7, 0, 9] := by
    rw [packWitness_source_bytes] at hxW
    exact (Option.some.inj hxW).symm
  have hdW : packBytes? packWitnessMem 2 0 4 = some d := hd
  have hdEq : d = [40, 41, 42, 43] := by
    rw [packWitness_dest_bytes] at hdW
    exact (Option.some.inj hdW).symm
  have hvW : r.v = .int 2 := by
    rw [hv, hxEq]
    decide
  have hdstW : packBytes? r.mem 2 0 4 = some [7, 9, 42, 43] := by
    rw [hdst, hxEq, hdEq]
    decide
  have hsrcW : packBytes? r.mem 1 0 3 = some [7, 0, 9] := by
    rw [hsrc, hxEq]
  have hCR : CReturns cPackProgram "pack_nonzero" packWitnessArgs packWitnessMem r := by
    rcases hAll with ⟨f, hlookup, hhalts, _, _, _⟩
    exact ⟨f, hlookup, hhalts⟩
  exact ⟨r, hAll, hCR, hvW, hdstW, hsrcW, hFrame⟩

example :
    ∃ r : SourceResult,
      AllMaximalSourceRunsReturn cPackProgram "pack_nonzero" packEmptyArgs packEmptyMem r ∧
      CReturns cPackProgram "pack_nonzero" packEmptyArgs packEmptyMem r ∧
      r.v = .int 0 ∧
      r.mem = packEmptyMem ∧
      packBytes? r.mem 1 0 0 = some [] ∧
      packBytes? r.mem 2 0 0 = some [] := by
  obtain ⟨r, hAll, _, _⟩ := cPack_result 1 2 0 0 0 0 packEmpty_pre
  have hAllKeep := hAll
  rcases hAll with ⟨f, hlookup, hhalts, _, _, _⟩
  have hf : f = packFunc := by
    rw [cPackProgram_lookup] at hlookup
    exact (Option.some.inj hlookup).symm
  rw [hf] at hhalts
  have heq := SHaltsTo_deterministic hhalts packEmptyHalts
  injection heq with hv hm
  have hCR : CReturns cPackProgram "pack_nonzero" packEmptyArgs packEmptyMem r :=
    ⟨packFunc, cPackProgram_lookup, hhalts⟩
  refine ⟨r, hAllKeep, hCR, hv, hm, ?_, ?_⟩
  · rw [hm]; rfl
  · rw [hm]; rfl

example :
    ProgramTyping cPackProgram ∧
    (cPackProgram.lookup "pack_nonzero").map
      (fun f => (f.params.map (·.1), f.params.map (·.2), f.ret)) =
      some (["src", "n", "dst", "cap"],
        [.ptr .u8, .u64, .ptr .u8, .u64], .u64) :=
  ⟨cPackProgram_typed, by rw [cPackProgram_lookup]; rfl⟩

end Sealean.C.Source
