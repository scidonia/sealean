/-
Scalar values: the shipped entry's string, number and literal arms, the
`rfc_number` helper and the RFC-number recognizer it implements, and the
contract the scalar slice is stated against.

The entry's `Func` extends the first slice's body with the three scalar arms
after the `null` arm. A helper call is an external kernel built by
`Kernel.ofContract` from the helper's proved total-correctness contract, so the
entry proof composes contracts instead of replaying a helper's step tree. The
helper transcripts, the C source and the canonical source lines are bound by
`include_str` guards.
-/

import Sealean.Examples.ParserSlice
import Sealean.Examples.String
import Sealean.Examples.Number
import Sealean.Examples.Literal
import Sealean.Examples.FullGrammar
import Sealean.Examples.Grammar
import Sealean.Json.Walk

namespace Sealean

open Sealean.Contracts

/-- The contract view of a proved total-correctness theorem as a verified
kernel: the decidable reading of the contract precondition, the contract
witness selected classically, and the named postcondition. -/
noncomputable def Kernel.ofContract (f : Func) (c : Contract)
    (h : SatisfiesTotal f c) : VerifiedKernel :=
  letI := Classical.propDecidable
  ⟨{ name := f.name
     pre := fun args m => @decide (c.pre args m) (Classical.propDecidable _)
     exec := fun args m =>
       if hp : c.pre args m then
         .ok (Classical.choose (h args m hp))
             (Classical.choose (Classical.choose_spec (h args m hp)))
       else .fault .undefinedValue
     post := c.post },
   by
     intro args m hpre
     have hp : c.pre args m := of_decide_eq_true hpre
     refine ⟨Classical.choose (h args m hp),
       Classical.choose (Classical.choose_spec (h args m hp)), ?_, ?_⟩
     · dsimp only
       rw [dif_pos hp]
     · exact (Classical.choose_spec
         (Classical.choose_spec (h args m hp))).2⟩

end Sealean

namespace Sealean.Examples

open Sealean Sealean.Contracts Sealean.Json Sealean.Proofs Sealean.Json.Walk

/-! ## Helper kernels -/

/-- The string helper's contract, existential over the buffer's byte list. -/
def scanGenericPre (args : List Val) (m : Mem) : Prop :=
  ∃ bs : List UInt8, scanPre bs args m
def scanGenericPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (bs : List UInt8) (b : Block) (o start n : Nat),
    args = [.ptr b o, .int (start : Int), .int (n : Int)] ∧
      scanPost bs args m v m' ∧
        (Assertion.bytes b o bs).holds m
def scanGenericContract : Contract :=
  { pre := scanGenericPre, post := scanGenericPost }

private theorem scanString_generic : SatisfiesTotal scanStringFunc scanGenericContract := by
  intro args m hpre
  obtain ⟨bs, hpre'⟩ := hpre
  obtain ⟨v, m', hhalt, hpost⟩ := scanString_totalCorrect bs args m hpre'
  obtain ⟨b, o, start, n, hargs, hlen, hstart, hn64, hn66, hblk, hbytes, hq⟩ := hpre'
  exact ⟨v, m', hhalt, bs, b, o, start, n, hargs, hpost, hbytes⟩

noncomputable def stringKernel : VerifiedKernel :=
  Kernel.ofContract scanStringFunc scanGenericContract scanString_generic

noncomputable def numberKernel : VerifiedKernel :=
  Kernel.ofContract numberFunc numberContract number_totalCorrect

/-- A bounded digit with initialized cells satisfies the digit-run helper's
kernel contract, so a digit-run call is legal. -/
theorem numberKernel_pre {b o n i : Nat} {m : Mem}
    (hin : i < n) (hn64 : n < 2 ^ 64)
    (hcell : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c))
    (hdig : isDigitNat (byteOf m b o i)) :
    numberKernel.kernel.pre [.ptr b o, .int (n : Int), .int (i : Int)] m = true := by
  classical
  have hpre : numberPre [.ptr b o, .int (n : Int), .int (i : Int)] m :=
    ⟨b, o, n, i, rfl, hin, hn64, hcell, hdig⟩
  dsimp only [numberKernel, Kernel.ofContract]
  exact decide_eq_true hpre

noncomputable def literalKernel : VerifiedKernel :=
  Kernel.ofContract literalFunc literalContract literal_totalCorrect

/-- An external call to a function with a proved total-correctness contract
steps to a state satisfying the contract's postcondition. -/
theorem extern_step_ofContract {f : Func} {c : Contract}
    (h : SatisfiesTotal f c) {env : Env} {m : Mem} {args : List Expr}
    {dest : Option VarName} {k : Cont} {vs : List Val}
    (hargs : evalExprs env m args = .ok vs) (hpre : c.pre vs m) :
    ∃ v m', c.post vs m v m' ∧
      Step ⟨env, m, .extern (Kernel.ofContract f c h) args dest, k⟩
        (finish (bindDest env dest v) m' k) := by
  classical
  let v := Classical.choose (h vs m hpre)
  let m' := Classical.choose (Classical.choose_spec (h vs m hpre))
  have hpost : c.post vs m v m' :=
    (Classical.choose_spec (Classical.choose_spec (h vs m hpre))).2
  refine ⟨v, m', hpost, ?_⟩
  refine Step.extern hargs (decide_eq_true hpre) ?_
    (Resume_finish (bindDest env dest v) m' k)
  dsimp only [Kernel.ofContract]
  rw [dif_pos hpre]

/-! ## The RFC-number recognizer -/

/-- The end index of the reference number token at `i`, or `0` when the
canonical tokenizer does not find a number there. Reading the recognizer from
`tokenAt` makes its span the reference's token span by construction. -/
def rfcEnd (bs : Json.Bytes) (i : Nat) : Nat :=
  match tokenAt bs i with
  | some tk => if tk.kind = .number then tk.stop else 0
  | none => 0

/-- A token `tokenAt` reports as a number is the number branch's token: its
stop is the scalar run's end and its span spells an RFC 8259 number. -/
private theorem tokenAt_number_spec {bs : Json.Bytes} {i : Nat} {tk : Json.Token}
    (h : tokenAt bs i = some tk) (hk : tk.kind = .number) :
    tk.stop = scalarEnd bs i ∧ RfcNumber (runOf bs i) = true := by
  cases hb : bs.get? i with
  | none => simp [tokenAt, hb] at h
  | some b =>
      simp only [tokenAt, hb] at h
      by_cases h1 : (b == 0x5B) = true
      · rw [if_pos h1] at h
        cases h
        exact absurd hk (by simp)
      · rw [if_neg h1] at h
        by_cases h2 : (b == 0x5D) = true
        · rw [if_pos h2] at h
          cases h
          exact absurd hk (by simp)
        · rw [if_neg h2] at h
          by_cases h3 : (b == 0x7B) = true
          · rw [if_pos h3] at h
            cases h
            exact absurd hk (by simp)
          · rw [if_neg h3] at h
            by_cases h4 : (b == 0x7D) = true
            · rw [if_pos h4] at h
              cases h
              exact absurd hk (by simp)
            · rw [if_neg h4] at h
              by_cases h5 : (b == 0x2C) = true
              · rw [if_pos h5] at h
                cases h
                exact absurd hk (by simp)
              · rw [if_neg h5] at h
                by_cases h6 : (b == 0x3A) = true
                · rw [if_pos h6] at h
                  cases h
                  exact absurd hk (by simp)
                · rw [if_neg h6] at h
                  by_cases h7 : isQuoteB b = true
                  · rw [if_pos h7] at h
                    cases hs : scanAhead (bs.drop (i + 1)) with
                    | none =>
                        simp only [hs] at h
                        simp at h
                    | some k =>
                        simp only [hs] at h
                        by_cases hg : i + 1 + k ≤ bs.length
                        · rw [if_pos hg] at h
                          cases h
                          exact absurd hk (by simp)
                        · rw [if_neg hg] at h
                          simp at h
                  · rw [if_neg h7] at h
                    by_cases h8 : (b == 0x74) = true
                    · rw [if_pos h8] at h
                      by_cases hr : runOf bs i = [0x74, 0x72, 0x75, 0x65]
                      · rw [if_pos hr] at h
                        cases h
                        exact absurd hk (by simp)
                      · rw [if_neg hr] at h
                        simp at h
                    · rw [if_neg h8] at h
                      by_cases h9 : (b == 0x66) = true
                      · rw [if_pos h9] at h
                        by_cases hr : runOf bs i = [0x66, 0x61, 0x6C, 0x73, 0x65]
                        · rw [if_pos hr] at h
                          cases h
                          exact absurd hk (by simp)
                        · rw [if_neg hr] at h
                          simp at h
                      · rw [if_neg h9] at h
                        by_cases h10 : (b == 0x6E) = true
                        · rw [if_pos h10] at h
                          by_cases hr : runOf bs i = [0x6E, 0x75, 0x6C, 0x6C]
                          · rw [if_pos hr] at h
                            cases h
                            exact absurd hk (by simp)
                          · rw [if_neg hr] at h
                            simp at h
                        · rw [if_neg h10] at h
                          by_cases h11 : (b == 0x2D || isDigitByte b) = true
                          · rw [if_pos h11] at h
                            by_cases hr : RfcNumber (runOf bs i) = true
                            · rw [if_pos hr] at h
                              cases h
                              exact ⟨rfl, hr⟩
                            · rw [if_neg hr] at h
                              simp at h
                          · rw [if_neg h11] at h
                            simp at h

/-- The head byte of a nonempty scalar run is the buffer byte at the cursor. -/
private theorem runOf_head {bs : Json.Bytes} {i : Nat} {c : UInt8}
    (hne : runOf bs i ≠ []) (hc : (runOf bs i).head? = some c) :
    bs.get? i = some c := by
  have hd : scalarEnd bs i - i ≠ 0 := by
    intro h0
    apply hne
    unfold runOf
    rw [h0]
    rfl
  have htake : ((bs.drop i).take (scalarEnd bs i - i)).head? = (bs.drop i).head? := by
    rw [List.head?_take]
    simp [hd]
  have hch : ((bs.drop i).take (scalarEnd bs i - i)).head? = some c := by
    simpa [runOf] using hc
  simp only [List.get?]
  rw [← List.head?_drop]
  rw [← htake]
  exact hch

/-- A nonzero helper end is a real number span: it starts at the cursor, lies
inside the scalar run, and spells an RFC 8259 number. -/
theorem rfcEnd_sound {bs : List UInt8} {i : Nat} (h : rfcEnd bs i ≠ 0) :
    i < rfcEnd bs i ∧ rfcEnd bs i ≤ scalarEnd bs i ∧
      RfcNumber ((bs.drop i).take (rfcEnd bs i - i)) = true := by
  unfold rfcEnd at h ⊢
  cases ht : tokenAt bs i with
  | none => simp [ht] at h
  | some tk =>
      simp only [ht] at h ⊢
      by_cases hk : tk.kind = .number
      · simp [hk] at h ⊢
        obtain ⟨hstop, hR⟩ := tokenAt_number_spec ht hk
        have hb := tokenAt_stop_bounds ht
        rw [hstop] at hb ⊢
        exact ⟨hb.1, by omega, by simpa [runOf] using hR⟩
      · simp [hk] at h

/-- Where the reference recognizes a number, the helper's end is the scalar
run's end. -/
theorem rfcEnd_complete {bs : List UInt8} {i : Nat}
    (h : RfcNumber (runOf bs i) = true) : rfcEnd bs i = scalarEnd bs i := by
  have hne : runOf bs i ≠ [] := by
    intro hnil
    rw [hnil, RfcNumber_nil] at h
    exact Bool.noConfusion h
  obtain ⟨c, hc, hdig⟩ :
      ∃ c : UInt8, bs.get? i = some c ∧ (isDigitByte c = true ∨ c = 0x2D) := by
    cases hr : runOf bs i with
    | nil => exact absurd hr hne
    | cons d ds =>
        have hhead : (runOf bs i).head? = some d := by rw [hr]; rfl
        have hget := runOf_head hne hhead
        have hR : RfcNumber (d :: ds) = true := by rw [← hr]; exact h
        exact ⟨d, hget, RfcNumber_head_digit_or_minus hR d rfl⟩
  rcases number_branch_facts hdig with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have htk : tokenAt bs i = some ⟨.number, i, scalarEnd bs i⟩ :=
    tokenAt_number_aux hc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h rfl
  unfold rfcEnd
  rw [htk]
  rfl

/-- For a nonempty scalar run, the recognizer's end reaches the run end exactly
when the run is a valid number. -/
theorem rfcEnd_eq_scalarEnd_iff {bs : List UInt8} {i : Nat}
    (hne : 0 < scalarEnd bs i - i) :
    rfcEnd bs i = scalarEnd bs i ↔ RfcNumber (runOf bs i) = true := by
  constructor
  · intro he
    have hne0 : rfcEnd bs i ≠ 0 := by
      rw [he]
      intro h0
      omega
    obtain ⟨-, -, hR⟩ := rfcEnd_sound hne0
    rw [he] at hR
    simpa [runOf] using hR
  · intro hR
    exact rfcEnd_complete hR

/-- The helper's end never exceeds the scalar run. -/
theorem rfcEnd_le_scalarEnd (bs : List UInt8) (i : Nat) :
    rfcEnd bs i ≤ scalarEnd bs i := by
  unfold rfcEnd
  cases ht : tokenAt bs i with
  | none => simp [ht]
  | some tk =>
      simp only [ht]
      by_cases hk : tk.kind = .number
      · simp [hk]
        have hstop := (tokenAt_number_spec ht hk).1
        omega
      · simp [hk]

/-! ### The `rfc_number` transcription -/

/-- `idx < n`. -/
def rfcInBounds (idx : Expr) : Expr :=
  .cmp .lt idx (.var "n" .u64)

/-- `data[idx] == c`. -/
def rfcByteIs (idx : Expr) (c : Nat) : Expr :=
  .cmp .eq (byteAt idx) (.const (.int (c : Int)) .u8)

/-- `idx < n && 48 <= data[idx] && data[idx] <= 57`. -/
def rfcDigitAt (idx : Expr) : Expr :=
  .andThen (rfcInBounds idx) (numberDigit idx)

/-- `return 0` on the current local state. -/
def rfcRetZero : Stmt := .ret (some (.const (.int 0) .u64))

/-- `data[idx]` is not a scalar-run boundary: not a quote, comma, colon,
bracket, brace or whitespace byte. -/
def scalarBoundaryAt (idx : Expr) : Expr :=
  ([34, 44, 58, 91, 93, 123, 125, 32, 9, 10, 13] : List Int).foldr
    (fun c acc => .andThen (.cmp .ne (byteAt idx) (.const (.int c) .u8)) acc)
    (.const (.int 1) .bool)

/-- The trailing guard: a scalar byte after the number refuses the token. -/
def rfcBoundaryGuard : Stmt :=
  .ite (.andThen (rfcInBounds (.var "e" .u64)) (scalarBoundaryAt (.var "e" .u64)))
    rfcRetZero .skip

/-- The digit-run call at `idx`: `d = scan_number(data, n, idx)`. -/
noncomputable def rfcScanAt (idx : Expr) : Stmt :=
  .extern numberKernel [.var "data" (.ptr .u8), .var "n" .u64, idx] (some "d")

/-- `if (e < n && data[e] == '.') { ... }`: a fraction needs a digit after the
dot, then the second digit run, and its end becomes `e`. -/
noncomputable def rfcFracBranch : Stmt :=
  .ite (.andThen (rfcInBounds (.var "e" .u64)) (rfcByteIs (.var "e" .u64) 46))
    (.seq (.ite (rfcDigitAt (.arith .add (.var "e" .u64)
              (.const (.int 1) .u64) .u64)) .skip rfcRetZero)
      (.seq (rfcScanAt (.arith .add (.var "e" .u64) (.const (.int 1) .u64) .u64))
        (.seq (.ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64))
                rfcRetZero .skip)
          (.assign (.local "e") (.var "d" .u64)))))
    .skip

/-- `if (e < n && (data[e] == 'e' || data[e] == 'E')) { ... }`: an exponent's
optional sign, its digit run, and its end becomes `e`. -/
noncomputable def rfcExpBranch : Stmt :=
  .ite (.andThen (rfcInBounds (.var "e" .u64))
      (.orElse (rfcByteIs (.var "e" .u64) 101) (rfcByteIs (.var "e" .u64) 69)))
    (.seq (.assign (.local "e") (.arith .add (.var "e" .u64)
              (.const (.int 1) .u64) .u64))
      (.seq (.ite (.andThen (rfcInBounds (.var "e" .u64))
                (.orElse (rfcByteIs (.var "e" .u64) 43)
                  (rfcByteIs (.var "e" .u64) 45)))
              (.assign (.local "e") (.arith .add (.var "e" .u64)
                (.const (.int 1) .u64) .u64)) .skip)
        (.seq (.ite (rfcDigitAt (.var "e" .u64)) .skip rfcRetZero)
          (.seq (rfcScanAt (.var "e" .u64))
            (.seq (.ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64))
                    rfcRetZero .skip)
              (.assign (.local "e") (.var "d" .u64)))))))
    .skip

/-- `uint64_t rfc_number(const uint8_t *data, uint64_t i, uint64_t n)`: an
optional minus, the integer digit run, an optional fraction and an optional
signed exponent, refusing when the number's end is followed by a scalar byte,
and returning the end index or `0`. -/
noncomputable def rfcNumberFunc : Func where
  name := "rfc_number"
  params := [{ name := "data", ty := .ptr .u8 },
             { name := "i", ty := .u64 }, { name := "n", ty := .u64 }]
  ret := .u64
  body :=
    List.foldr Stmt.seq (.ret (some (.var "e" .u64)))
      [ .assign (.local "s") (.var "i" .u64),
        .assign (.local "d") (.const (.int 0) .u64),
        .assign (.local "e") (.const (.int 0) .u64),
        .ite (.andThen (rfcInBounds (.var "s" .u64)) (rfcByteIs (.var "s" .u64) 45))
          (.assign (.local "s") (.arith .add (.var "s" .u64)
            (.const (.int 1) .u64) .u64)) .skip,
        .ite (rfcDigitAt (.var "s" .u64)) .skip rfcRetZero,
        rfcScanAt (.var "s" .u64),
        .ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) rfcRetZero .skip,
        .ite (.andThen (rfcByteIs (.var "s" .u64) 48)
            (.cmp .gt (.var "d" .u64)
              (.arith .add (.var "s" .u64) (.const (.int 1) .u64) .u64)))
          rfcRetZero .skip,
        .assign (.local "e") (.var "d" .u64),
        rfcFracBranch,
        rfcExpBranch,
        rfcBoundaryGuard ]

/-- The helper's precondition: a live `n`-byte buffer whose starting byte is a
minus or a digit. -/
def rfcNumberPre (bs : Json.Bytes) (args : List Val) (m : Mem) : Prop :=
  ∃ (b : Block) (o i n : Nat),
    args = [.ptr b o, .int (i : Int), .int (n : Int)] ∧
      bs.length = n ∧ i < n ∧ n < 2 ^ 64 ∧ n ≤ 8 ∧
      (Assertion.bytes b o bs).holds m ∧
      (bs.get? i = some 0x2D ∨
        ∃ d : UInt8, bs.get? i = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57)

/-- The helper's postcondition: the RFC end index on the buffer's bytes, and
the heap unchanged. -/
def rfcNumberPost (bs : Json.Bytes) (args : List Val) (m : Mem) (v : Val)
    (m' : Mem) : Prop :=
  ∃ (b : Block) (o i n : Nat),
    args = [.ptr b o, .int (i : Int), .int (n : Int)] ∧
      bs.length = n ∧ m' = m ∧ v = .int (rfcEnd bs i : Int)

def rfcNumberContract (bs : Json.Bytes) : Contract :=
  { pre := rfcNumberPre bs, post := rfcNumberPost bs }

set_option maxRecDepth 1000000

noncomputable section

/-! ## Byte-class bridges -/

private theorem get?_cons_zero' (a : UInt8) (l : List UInt8) : (a :: l).get? 0 = some a := by
  simp [List.get?]

private theorem get?_cons_succ' (a : UInt8) (l : List UInt8) (n : Nat) :
    (a :: l).get? (n + 1) = l.get? n := by
  simp [List.get?]

attribute [local simp] get?_cons_zero' get?_cons_succ'

private theorem isDigitByte_true_iff (c : UInt8) :
    isDigitByte c = true ↔ isDigitNat c.toNat := by
  simp [isDigitByte, isDigitNat]

private theorem isScalarByte_true_nat (c : UInt8) :
    isScalarByte c = true ↔
      (c ≠ 0x22 ∧ c ≠ 0x2C ∧ c ≠ 0x3A ∧ c ≠ 0x5B ∧ c ≠ 0x5D ∧
        c ≠ 0x7B ∧ c ≠ 0x7D ∧ c ≠ 0x20 ∧ c ≠ 0x09 ∧ c ≠ 0x0A ∧ c ≠ 0x0D) := by
  simp [isScalarByte, Sealean.Json.Stage1.isSpace, Sealean.Json.Stage1.isDelim,
    Sealean.Json.Stage1.isQuote, Bool.not_eq_true, Bool.or_eq_false_iff,
    Bool.eq_false_iff, beq_iff_eq, and_assoc]

/-! ## `digitRun` -/

private theorem digitRun_cons_pos {c : UInt8} {cs : List UInt8}
    (h : isDigitByte c = true) :
    digitRun (c :: cs) = (c :: (digitRun cs).1, (digitRun cs).2) := by
  simp [digitRun, h]

private theorem digitRun_cons_neg {c : UInt8} {cs : List UInt8}
    (h : isDigitByte c = false) : digitRun (c :: cs) = ([], c :: cs) := by
  simp [digitRun, h]

private theorem digitRun_length (l : List UInt8) :
    l.length = (digitRun l).1.length + (digitRun l).2.length := by
  have h := (digitRun_spec l).1
  rw [show l.length = ((digitRun l).1 ++ (digitRun l).2).length from congrArg List.length h]
  rw [List.length_append]

private theorem digitRun_len_le (l : List UInt8) :
    (digitRun l).1.length ≤ l.length := by
  have h2 := digitRun_length l
  omega

private theorem digitRun_append_head {u t : List UInt8}
    (ht : ∀ c, t.get? 0 = some c → isDigitByte c = false) :
    digitRun (u ++ t) = ((digitRun u).1, (digitRun u).2 ++ t) := by
  induction u with
  | nil =>
      cases t with
      | nil => rfl
      | cons c cs =>
          have hc : isDigitByte c = false := ht c rfl
          rw [List.nil_append, digitRun_cons_neg hc]
          rfl
  | cons a as ih =>
      by_cases ha : isDigitByte a = true
      · rw [List.cons_append, digitRun_cons_pos ha, digitRun_cons_pos ha, ih]
      · have ha' : isDigitByte a = false := by simpa using ha
        rw [List.cons_append, digitRun_cons_neg ha', digitRun_cons_neg ha']
        rfl

/-! ## `takeWhile` and `runOf` -/

private theorem take_length_takeWhile (l : List UInt8) (p : UInt8 → Bool) :
    l.take (l.takeWhile p).length = l.takeWhile p := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      by_cases h : p a = true
      · rw [List.takeWhile_cons_of_pos h]
        rw [List.length_cons, List.take_succ_cons, ih]
      · rw [List.takeWhile_cons_of_neg h]
        rfl

private theorem takeWhile_stop {p : UInt8 → Bool} {l : List UInt8} {k : Nat} {c : UInt8}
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

private theorem runOf_eq_takeWhile (bs : List UInt8) (i : Nat) :
    runOf bs i = (bs.drop i).takeWhile isScalarByte := by
  unfold runOf scalarEnd
  rw [Nat.add_sub_cancel_left]
  exact take_length_takeWhile _ _

private theorem takeWhile_scalar (bs : List UInt8) (i : Nat) :
    ∀ c ∈ runOf bs i, isScalarByte c = true := by
  intro c hc
  rw [runOf_eq_takeWhile] at hc
  exact mem_takeWhile hc

private theorem drop_runOf_tail (bs : List UInt8) (i : Nat) :
    bs.drop i = runOf bs i ++ bs.drop (scalarEnd bs i) := by
  rw [← List.take_append_drop (scalarEnd bs i - i) (bs.drop i), runOf]
  congr 1
  rw [List.drop_drop]
  congr 1
  have hle : i ≤ scalarEnd bs i := by unfold scalarEnd; omega
  omega

private theorem tail_nonscalar_head (bs : List UInt8) (i : Nat) :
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
  exact takeWhile_stop (p := isScalarByte) (l := bs.drop i) (k := scalarEnd bs i - i)
    (c := c) hlen htake

/-! ## `scanStop` -/

private theorem scanStop_digitRun {bs : List UInt8} {b o : Nat} {m : Mem}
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
            rw [isDigitByte_true_iff, ← hbo]
            exact hcond.2
          rw [List.drop_eq_getElem_cons hcond.1, digitRun_cons_pos hdig]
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
                  exact hcond ⟨hlt, by rw [hbo]; exact (isDigitByte_true_iff _).mp h'⟩
                · simpa using h' 
              rw [List.drop_eq_getElem_cons hlt, digitRun_cons_neg hdig]
              rfl
            · have hnil : bs.drop s = [] := List.drop_eq_nil_of_le (by omega)
              rw [hnil]
              rfl
          rw [hzero]
          omega
  intro s hs
  exact H (bs.length - s) s rfl hs


/-! ## The transcription's environment and body decomposition -/

private def rfcInitEnv (b o i n : Nat) : Env :=
  bindArgs rfcNumberFunc.params [.ptr b o, .int (i : Int), .int (n : Int)]

private theorem rfcInitEnv_data (b o i n : Nat) :
    rfcInitEnv b o i n "data" = some (.ptr b o) := by
  simp [rfcInitEnv, rfcNumberFunc, bindArgs]

private theorem rfcInitEnv_i (b o i n : Nat) :
    rfcInitEnv b o i n "i" = some (.int (i : Int)) := by
  simp [rfcInitEnv, rfcNumberFunc, bindArgs]

private theorem rfcInitEnv_n (b o i n : Nat) :
    rfcInitEnv b o i n "n" = some (.int (n : Int)) := by
  simp [rfcInitEnv, rfcNumberFunc, bindArgs]

private abbrev rfcRetE : Stmt := .ret (some (.var "e" .u64))
private abbrev rfcAssignS : Stmt := .assign (.local "s") (.var "i" .u64)
private abbrev rfcAssignD0 : Stmt := .assign (.local "d") (.const (.int 0) .u64)
private abbrev rfcAssignE0 : Stmt := .assign (.local "e") (.const (.int 0) .u64)
private abbrev rfcMinusIf : Stmt :=
  .ite (.andThen (rfcInBounds (.var "s" .u64)) (rfcByteIs (.var "s" .u64) 45))
    (.assign (.local "s") (.arith .add (.var "s" .u64)
      (.const (.int 1) .u64) .u64)) .skip
private abbrev rfcDigitIf : Stmt := .ite (rfcDigitAt (.var "s" .u64)) .skip rfcRetZero
private abbrev rfcScanS : Stmt := rfcScanAt (.var "s" .u64)
private abbrev rfcDZeroIf : Stmt :=
  .ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) rfcRetZero .skip
private abbrev rfcLeadIf : Stmt :=
  .ite (.andThen (rfcByteIs (.var "s" .u64) 48)
      (.cmp .gt (.var "d" .u64)
        (.arith .add (.var "s" .u64) (.const (.int 1) .u64) .u64)))
    rfcRetZero .skip
private abbrev rfcAssignED : Stmt := .assign (.local "e") (.var "d" .u64)

private abbrev rfcB11 : Stmt := rfcRetE
private abbrev rfcB10 : Stmt := .seq rfcBoundaryGuard rfcB11
private abbrev rfcB9 : Stmt := .seq rfcExpBranch rfcB10
private abbrev rfcB8 : Stmt := .seq rfcFracBranch rfcB9
private abbrev rfcB7 : Stmt := .seq rfcAssignED rfcB8
private abbrev rfcB6 : Stmt := .seq rfcLeadIf rfcB7
private abbrev rfcB5 : Stmt := .seq rfcDZeroIf rfcB6
private abbrev rfcB4 : Stmt := .seq rfcScanS rfcB5
private abbrev rfcB3 : Stmt := .seq rfcDigitIf rfcB4
private abbrev rfcB2 : Stmt := .seq rfcMinusIf rfcB3
private abbrev rfcB1 : Stmt := .seq rfcAssignE0 rfcB2
private abbrev rfcB0 : Stmt := .seq rfcAssignD0 rfcB1
private abbrev rfcBody : Stmt := .seq rfcAssignS rfcB0

private theorem rfcBody_eq : rfcNumberFunc.body = rfcBody := rfl

/-! ## Memory and arithmetic evaluations -/

private theorem interpret_u64_of {x : Int} (h0 : 0 ≤ x) (h : x < 2 ^ 64) :
    Ty.interpret .u64 x = x := by
  show Val.normalize 64 x = x
  unfold Val.normalize
  rw [Int.emod_eq_of_lt h0 h]

private theorem interpret_u8_of {x : Int} (h0 : 0 ≤ x) (h : x < 256) :
    Ty.interpret .u8 x = x := by
  show Val.normalize 8 x = x
  unfold Val.normalize
  have h' : (2 : Int) ^ 8 = 256 := by decide
  rw [h', Int.emod_eq_of_lt h0 h]

private theorem mem_load_u8_byte {m : Mem} {b o : Nat} {c : UInt8}
    (h : m.cell? b o = some (.byte c)) :
    m.load .u8 b o = .ok (.int (c.toNat : Int)) := by
  unfold Mem.cell? at h
  split at h
  · simp at h
  · rename_i blk hb
    split at h
    · rename_i hlt
      injection h with hv
      have h1 : ¬ o + 1 > blk.size := Nat.not_lt.mpr (Nat.succ_le_of_lt hlt)
      have h2 : ¬ o % 1 ≠ 0 := by rw [Nat.mod_one]; simp
      simp [Mem.load, hb, h1, h2, hv, Chunk.size, Chunk.align,
        Chunk.decode, Chunk.decodeBytes, interpret_u8_nat]
    · simp at h

private theorem rfc_eval_var {E : Env} {m : Mem} {x : VarName} {ty : Ty} {v : Val}
    (h : E x = some v) : evalExpr E m (.var x ty) = .ok v := by
  simp [evalExpr, h]

private theorem uint64_add1 (a : Nat) (h : a + 1 < 2 ^ 64) :
    Val.arith .u64 .add (.int (a : Int)) (.int 1) =
      .ok (.int ((a + 1 : Nat) : Int)) := by
  simp [Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth, Ty.interpret, Val.normalize]
  omega

private theorem rfc_eval_add1 {E : Env} {m : Mem} {x : VarName} {k : Nat}
    (hx : E x = some (.int (k : Int))) (hk : k + 1 < 2 ^ 64) :
    evalExpr E m (.arith .add (.var x .u64) (.const (.int 1) .u64) .u64) =
      .ok (.int ((k + 1 : Nat) : Int)) := by
  simp only [evalExpr, hx]
  rw [uint64_add1 k hk]

private theorem rfc_eval_byteAt {E : Env} {m : Mem} {b o : Nat} {idx : Expr} {k : Nat}
    {c : UInt8}
    (hdata : E "data" = some (.ptr b o))
    (hidxty : idx.ty = .u64)
    (hidx : evalExpr E m idx = .ok (.int (k : Int)))
    (hk64 : k < 2 ^ 64)
    (hcell : m.cell? b (o + k) = some (.byte c)) :
    evalExpr E m (byteAt idx) = .ok (.int (c.toNat : Int)) := by
  have hcell' : ∃ blk, m.blocks b = some blk ∧ o + k < blk.size ∧
      blk.data (o + k) = .byte c := by
    cases hblk : m.blocks b with
    | none => simp [Mem.cell?, hblk] at hcell
    | some blk =>
        by_cases hlt' : o + k < blk.size
        · exact ⟨blk, rfl, hlt', by simpa [Mem.cell?, hblk, hlt'] using hcell⟩
        · simp [Mem.cell?, hblk, hlt'] at hcell
  obtain ⟨blk, hblk, hsize, hdat⟩ := hcell'
  have hadd : m.ptrAdd (.ptr b o) (Ty.interpret .u64 (k : Int)) = .ok (.ptr b (o + k)) := by
    rw [interpret_u64_of (Int.natCast_nonneg k) (by exact_mod_cast hk64)]
    unfold Mem.ptrAdd
    simp [hblk]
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
    simp only [h1, h2, h3, ite_false, ite_true]
  have hload : m.load .u8 b (o + k) = .ok (.int (c.toNat : Int)) :=
    mem_load_u8_byte (m := m) (b := b) (o := o + k) (c := c) hcell
  simp [byteAt, evalExpr, evalAddr, hdata, hidx, hidxty, hadd, Chunk.ofTy?, hload]

private theorem rfc_eval_byteIs {E : Env} {m : Mem} {idx : Expr} {c : UInt8}
    (hbyte : evalExpr E m (byteAt idx) = .ok (.int (c.toNat : Int))) :
    ∀ d : Nat, evalExpr E m (rfcByteIs idx d) =
      .ok (.int (if c.toNat = d then 1 else 0)) := by
  intro d
  simp [rfcByteIs, evalExpr, hbyte, Val.compare]
  by_cases h : c.toNat = d
  · have h' : (c.toNat : Int) = (d : Int) := by exact_mod_cast h
    simp [h, h']
  · have h' : ¬ ((c.toNat : Int) = (d : Int)) := by
      intro hh; exact h (by exact_mod_cast hh)
    simp [h, h']

private theorem rfc_eval_byteNe_int {E : Env} {m : Mem} {idx : Expr} {c : UInt8}
    (hbyte : evalExpr E m (byteAt idx) = .ok (.int (c.toNat : Int))) :
    ∀ d : Int, evalExpr E m (.cmp .ne (byteAt idx) (.const (.int d) .u8)) =
      .ok (.int (if (c.toNat : Int) = d then 0 else 1)) := by
  intro d
  simp [evalExpr, hbyte, Val.compare]

private theorem rfc_eval_le_const {E : Env} {m : Mem} {idx : Expr} {c : UInt8} {d : Nat}
    (hbyte : evalExpr E m (byteAt idx) = .ok (.int (c.toNat : Int)))
    (hd : d < 256) :
    evalExpr E m (.cmp .le (.const (.int (d : Int)) .u8) (byteAt idx)) =
      .ok (.int (if d ≤ c.toNat then 1 else 0)) := by
  simp only [evalExpr, hbyte, Val.compare]
  have hd' : Ty.interpret .u8 (d : Int) = (d : Int) :=
    interpret_u8_of (Int.natCast_nonneg d) (by exact_mod_cast hd)
  have hc' : Ty.interpret .u8 (c.toNat : Int) = (c.toNat : Int) :=
    interpret_u8_of (Int.natCast_nonneg _) (by exact_mod_cast c.toNat_lt)
  try rw [show (Expr.const (.int (d : Int)) .u8).ty = .u8 from rfl]
  try rw [show (byteAt idx).ty = .u8 from rfl]
  rw [hd', hc']
  by_cases h : d ≤ c.toNat
  · have h' : (d : Int) ≤ (c.toNat : Int) := by exact_mod_cast h
    simp [h, h']
  · have h' : ¬ (d : Int) ≤ (c.toNat : Int) := by omega
    simp [h, h']

private theorem rfc_eval_le_const57 {E : Env} {m : Mem} {idx : Expr} {c : UInt8} {d : Nat}
    (hbyte : evalExpr E m (byteAt idx) = .ok (.int (c.toNat : Int)))
    (hd : d < 256) :
    evalExpr E m (.cmp .le (byteAt idx) (.const (.int (d : Int)) .u8)) =
      .ok (.int (if c.toNat ≤ d then 1 else 0)) := by
  simp only [evalExpr, hbyte, Val.compare]
  have hd' : Ty.interpret .u8 (d : Int) = (d : Int) :=
    interpret_u8_of (Int.natCast_nonneg d) (by exact_mod_cast hd)
  have hc' : Ty.interpret .u8 (c.toNat : Int) = (c.toNat : Int) :=
    interpret_u8_of (Int.natCast_nonneg _) (by exact_mod_cast c.toNat_lt)
  try rw [show (Expr.const (.int (d : Int)) .u8).ty = .u8 from rfl]
  try rw [show (byteAt idx).ty = .u8 from rfl]
  rw [hd', hc']
  by_cases h : c.toNat ≤ d
  · have h' : (c.toNat : Int) ≤ (d : Int) := by exact_mod_cast h
    simp [h, h']
  · have h' : ¬ (c.toNat : Int) ≤ (d : Int) := by omega
    simp [h, h']

private theorem rfc_eval_numberDigit {E : Env} {m : Mem} {idx : Expr} {c : UInt8}
    (hbyte : evalExpr E m (byteAt idx) = .ok (.int (c.toNat : Int))) :
    evalExpr E m (numberDigit idx) =
      .ok (.int (if isDigitNat c.toNat then 1 else 0)) := by
  have h1 := rfc_eval_le_const (E := E) (m := m) (idx := idx) (c := c) (d := 48)
    hbyte (by decide)
  have h2 := rfc_eval_le_const57 (E := E) (m := m) (idx := idx) (c := c) (d := 57)
    hbyte (by decide)
  simp only [numberDigit]
  rw [eval_andThen_of (env := E) (m := m)
    (a := .cmp .le (.const (.int 48) .u8) (byteAt idx))
    (b := .cmp .le (byteAt idx) (.const (.int 57) .u8))
    (x := if 48 ≤ c.toNat then 1 else 0)
    (y := if c.toNat ≤ 57 then 1 else 0)
    (by split <;> simp) (by split <;> simp) h1 h2]
  by_cases h48 : 48 ≤ c.toNat <;> by_cases h57 : c.toNat ≤ 57 <;>
    simp [h48, h57, isDigitNat]

private theorem rfc_eval_inBounds {E : Env} {m : Mem} {idx : Expr} {k n : Nat}
    (hidxty : idx.ty = .u64)
    (hidx : evalExpr E m idx = .ok (.int (k : Int)))
    (hn : E "n" = some (.int (n : Int)))
    (hk64 : k < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalExpr E m (rfcInBounds idx) = .ok (.int (if k < n then 1 else 0)) := by
  have hki : Ty.interpret .u64 (k : Int) = (k : Int) :=
    interpret_u64_of (Int.natCast_nonneg k) (by exact_mod_cast hk64)
  have hni : Ty.interpret .u64 (n : Int) = (n : Int) :=
    interpret_u64_of (Int.natCast_nonneg n) (by exact_mod_cast hn64)
  simp only [rfcInBounds, evalExpr, hidx, hn, hidxty, Val.compare, hki, hni]
  by_cases h : k < n
  · have h' : (k : Int) < (n : Int) := by exact_mod_cast h
    simp [h, h']
  · have h' : ¬ (k : Int) < (n : Int) := by omega
    simp [h, h']


/-! ## The pure transcription function and its specification -/

private def cNumDigit (l : List UInt8) (k : Nat) : Bool :=
  match l.get? k with
  | some c => isDigitByte c
  | none => false

private def cNumRunEnd (l : List UInt8) (k : Nat) : Nat :=
  k + (digitRun (l.drop k)).1.length

private def cNumGuard (l : List UInt8) (k : Nat) : Option Nat :=
  match l.get? k with
  | some c => if isScalarByte c then none else some k
  | none => some k

private def cNumExpQ (l : List UInt8) : Nat :=
  if l.get? 1 = some 0x2B ∨ l.get? 1 = some 0x2D then 2 else 1

private def cNumExp (l : List UInt8) : Option Nat :=
  if l.get? 0 = some 0x65 ∨ l.get? 0 = some 0x45 then
    (if cNumDigit l (cNumExpQ l) then
      let e3 := cNumRunEnd l (cNumExpQ l)
      if e3 = 0 then none else cNumGuard l e3
    else none)
  else cNumGuard l 0

private def cNumTail (l : List UInt8) : Option Nat :=
  if l.get? 0 = some 0x2E then
    (if cNumDigit l 1 then
      let e2 := cNumRunEnd l 1
      if e2 = 0 then none
      else match cNumExp (l.drop e2) with
        | some k => some (e2 + k)
        | none => none
    else none)
  else cNumExp l

private def cNumEnd (l : List UInt8) : Option Nat :=
  let s := if l.get? 0 = some 0x2D then 1 else 0
  if cNumDigit l s then
    let e1 := cNumRunEnd l s
    if l.get? s = some 0x30 ∧ s + 1 < e1 then none
    else if e1 = 0 then none
    else match cNumTail (l.drop e1) with
      | some k => some (e1 + k)
      | none => none
  else none

/-- The value the transcription returns for the buffer tail `l` and cursor `i`. -/
private def cNumVal (l : List UInt8) (i : Nat) : Nat :=
  match cNumEnd l with
  | some k => i + k
  | none => 0

private def RfcExpTail (r : List UInt8) : Bool :=
  match expPart? r with
  | some r3 => r3.isEmpty
  | none => false

private def RfcNumberTail (r : List UInt8) : Bool :=
  match fracPart? r with
  | some r2 => RfcExpTail r2
  | none => false

/-! ### List facts -/

private theorem not_some_of_nonscalar {t : List UInt8} {v : UInt8}
    (ht : ∀ c, t.get? 0 = some c → isScalarByte c = false) (hv : isScalarByte v = true) :
    t.get? 0 ≠ some v := by
  intro h
  have hc := ht v h
  rw [hv] at hc
  exact Bool.noConfusion hc

private theorem not_digit_of_nonscalar {c : UInt8} (h : isScalarByte c = false) :
    isDigitByte c = false := by
  cases hb : isDigitByte c with
  | false => rfl
  | true =>
      have hs : isScalarByte c = true := isScalarByte_of_digit hb
      rw [h] at hs
      exact Bool.noConfusion hs

private theorem digitrun_rest_scalar {l : List UInt8}
    (hl : ∀ c ∈ l, isScalarByte c = true) :
    ∀ c ∈ (digitRun l).2, isScalarByte c = true := by
  intro c hc
  have hdec := (digitRun_spec l).1
  exact hl c (by rw [hdec]; exact List.mem_append_right _ hc)

private theorem digitrun_rest_scalar_cons {a : UInt8} {ds : List UInt8}
    (hr : ∀ y ∈ a :: ds, isScalarByte y = true) :
    ∀ y ∈ (digitRun ds).2, isScalarByte y = true := by
  intro y hy
  apply hr
  rw [(digitRun_spec ds).1]
  exact List.mem_cons_of_mem a (List.mem_append_right (digitRun ds).1 hy)

private theorem cNumDigit_at {x : List UInt8} {k : Nat} {c : UInt8}
    (h : x.get? k = some c) : cNumDigit x k = isDigitByte c := by
  simp [cNumDigit, h]

private theorem cNumDigit_t0_false {x : List UInt8} {k : Nat} {t : List UInt8}
    (hx : x.get? k = t.get? 0) (ht : ∀ c, t.get? 0 = some c → isScalarByte c = false) :
    cNumDigit x k = false := by
  cases h : t.get? 0 with
  | none => simpa [cNumDigit, hx, h]
  | some c => simpa [cNumDigit, hx, h] using not_digit_of_nonscalar (ht c h)

private theorem cNumGuard_none {l : List UInt8} {k : Nat} {c : UInt8}
    (h : l.get? k = some c) (hc : isScalarByte c = true) : cNumGuard l k = none := by
  simp [cNumGuard, h, hc]

private theorem cNumGuard_some {l : List UInt8} {k : Nat} (h : l.get? k = none) :
    cNumGuard l k = some k := by
  simp [cNumGuard, h]

private theorem cNumGuard_some' {l : List UInt8} {k : Nat} {c : UInt8}
    (h : l.get? k = some c) (hc : isScalarByte c = false) : cNumGuard l k = some k := by
  simp [cNumGuard, h, hc]

/-! ### Parser-shape helper lemmas -/

private theorem RfcExpTail_expPart {r r3 : List UInt8} (h : expPart? r = some r3) :
    RfcExpTail r = r3.isEmpty := by
  unfold RfcExpTail
  rw [h]

private theorem RfcExpTail_none {r : List UInt8} (h : expPart? r = none) :
    RfcExpTail r = false := by
  unfold RfcExpTail
  rw [h]

private theorem RfcNumberTail_fracPart {r r2 : List UInt8} (h : fracPart? r = some r2) :
    RfcNumberTail r = RfcExpTail r2 := by
  unfold RfcNumberTail
  rw [h]

private theorem RfcNumberTail_none {r : List UInt8} (h : fracPart? r = none) :
    RfcNumberTail r = false := by
  unfold RfcNumberTail
  rw [h]

private theorem expPart?_e_cons {c : UInt8} {u : List UInt8}
    (hc : (c == 0x65 || c == 0x45) = true) :
    expPart? (c :: u) =
      (let r := digitRun (dropExpSign u)
       if r.1.isEmpty then none else some r.2) := by
  rw [expPart?.eq_1, if_pos hc]

private theorem expPart?_not_e {c : UInt8} {u : List UInt8}
    (hc : (c == 0x65 || c == 0x45) = false) :
    expPart? (c :: u) = some (c :: u) := by
  rw [expPart?.eq_1, if_neg (by simpa using hc)]

/-! ### The exponent stage -/

private theorem cNumRunEnd_zero (y : List UInt8) :
    cNumRunEnd y 0 = (digitRun y).1.length := by
  unfold cNumRunEnd
  simp

private theorem cNumRunEnd_one (a : UInt8) (y : List UInt8) :
    cNumRunEnd (a :: y) 1 = 1 + (digitRun y).1.length := by
  unfold cNumRunEnd
  simp

private theorem cNumRunEnd_two (a b : UInt8) (y : List UInt8) :
    cNumRunEnd (a :: b :: y) 2 = 2 + (digitRun y).1.length := by
  unfold cNumRunEnd
  simp

private theorem get?_eq_drop_zero {x : List UInt8} {e : Nat} :
    x.get? e = (x.drop e).get? 0 := by
  simp only [List.get?]
  rw [List.getElem?_drop]
  simp

private theorem drop_digitRun (u t : List UInt8) :
    (u ++ t).drop (digitRun u).1.length = (digitRun u).2 ++ t := by
  have h : u = (digitRun u).1 ++ (digitRun u).2 := (digitRun_spec u).1
  have hp : digitRun ((digitRun u).1 ++ (digitRun u).2) = digitRun u := by rw [← h]
  rw [h, hp, List.append_assoc, List.drop_append_of_le_length (by omega),
    List.drop_length, List.nil_append]

private theorem drop_cons_digitRun (a : UInt8) (u t : List UInt8) :
    (a :: (u ++ t)).drop (1 + (digitRun u).1.length) = (digitRun u).2 ++ t := by
  rw [show 1 + (digitRun u).1.length = (digitRun u).1.length + 1 by omega]
  rw [List.drop_succ_cons]
  exact drop_digitRun u t

private theorem drop_cons2_digitRun (a b : UInt8) (u t : List UInt8) :
    (a :: b :: (u ++ t)).drop (2 + (digitRun u).1.length) = (digitRun u).2 ++ t := by
  rw [show 2 + (digitRun u).1.length = (1 + (digitRun u).1.length) + 1 by omega]
  rw [List.drop_succ_cons]
  exact drop_cons_digitRun b u t

private theorem cNumExp_spec {r t : List UInt8}
    (hr : ∀ c ∈ r, isScalarByte c = true)
    (ht : ∀ c, t.get? 0 = some c → isScalarByte c = false) :
    cNumExp (r ++ t) = if RfcExpTail r then some r.length else none := by
  rcases r with _ | ⟨c, cs⟩
  · have hne : ¬ ((([] : List UInt8) ++ t).get? 0 = some 0x65 ∨
        (([] : List UInt8) ++ t).get? 0 = some 0x45) := by
      rintro (h | h)
      · exact not_some_of_nonscalar ht isScalarByte_e h
      · exact not_some_of_nonscalar ht isScalarByte_E h
    rw [cNumExp, if_neg hne]
    have hR : RfcExpTail ([] : List UInt8) = true := by
      rw [RfcExpTail_expPart (r := []) (r3 := []) rfl]
      rfl
    rw [hR]
    change cNumGuard t 0 = some 0
    cases h0 : t.get? 0 with
    | none => exact cNumGuard_some h0
    | some d => exact cNumGuard_some' h0 (ht d h0)
  · have hx0 : (c :: cs ++ t).get? 0 = some c := rfl
    by_cases hc : c = 0x65 ∨ c = 0x45
    · have hbeq : (c == 0x65 || c == 0x45) = true := by
        rcases hc with h | h <;> subst h <;> rfl
      have hcond : ((c :: cs ++ t).get? 0 = some 0x65 ∨
          (c :: cs ++ t).get? 0 = some 0x45) := by
        rw [hx0]
        simpa using hc
      rw [cNumExp, if_pos hcond]
      have hpart0 := expPart?_e_cons (c := c) (u := cs) hbeq
      cases cs with
      | nil =>
          have hx1 : (c :: ([] : List UInt8) ++ t).get? 1 = t.get? 0 := by
            show ((c :: ([] : List UInt8)) ++ t).get? 1 = t.get? 0
            simp
          have hnosign : ¬ ((c :: ([] : List UInt8) ++ t).get? 1 = some 0x2B ∨
              (c :: ([] : List UInt8) ++ t).get? 1 = some 0x2D) := by
            rw [hx1]
            rintro (h | h)
            · exact not_some_of_nonscalar ht isScalarByte_plus h
            · exact not_some_of_nonscalar ht isScalarByte_minus h
          have hq : cNumExpQ (c :: ([] : List UInt8) ++ t) = 1 := by
            rw [cNumExpQ, if_neg hnosign]
          have hdig : cNumDigit (c :: ([] : List UInt8) ++ t) 1 = false :=
            cNumDigit_t0_false hx1 ht
          have hdn : ¬ (cNumDigit (c :: ([] : List UInt8) ++ t) 1 = true) := by
            rw [hdig]; decide
          have hpart : expPart? (c :: ([] : List UInt8)) = none := by
            rw [hpart0]
            simp [dropExpSign, digitRun]
          have hR := RfcExpTail_none hpart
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
            have hq : cNumExpQ (c :: d :: ds ++ t) = 2 := by
              rw [cNumExpQ, if_pos hcond2]
            have hdrop : dropExpSign (d :: ds) = ds := by
              rcases hsign with h | h <;> subst h <;> rfl
            cases ds with
            | nil =>
                have hx2 : (c :: d :: ([] : List UInt8) ++ t).get? 2 = t.get? 0 := by
                  show ((c :: d :: ([] : List UInt8)) ++ t).get? 2 = t.get? 0
                  simp
                have hdig : cNumDigit (c :: d :: ([] : List UInt8) ++ t) 2 = false :=
                  cNumDigit_t0_false hx2 ht
                have hdn : ¬ (cNumDigit (c :: d :: ([] : List UInt8) ++ t) 2 = true) := by
                  rw [hdig]; decide
                have hpart : expPart? (c :: d :: ([] : List UInt8)) = none := by
                  rw [hpart0, hdrop]
                  simp [digitRun]
                have hR := RfcExpTail_none hpart
                rw [hq, if_neg hdn, hR]
                rfl
            | cons d2 ds2 =>
                have hx2 : (c :: d :: d2 :: ds2 ++ t).get? 2 =
                    (d2 :: ds2 ++ t).get? 0 := rfl
                by_cases hd2 : isDigitByte d2 = true
                · have hdig : cNumDigit (c :: d :: d2 :: ds2 ++ t) 2 = true := by
                    rw [cNumDigit_at hx2]
                    exact hd2
                  have he3 : cNumRunEnd (c :: d :: d2 :: ds2 ++ t) 2 =
                      2 + (digitRun (d2 :: ds2)).1.length := by
                    rw [show c :: d :: d2 :: ds2 ++ t = c :: d :: ((d2 :: ds2) ++ t) by rfl]
                    rw [cNumRunEnd_two, digitRun_append_head (fun c h => not_digit_of_nonscalar (ht c h))]
                    try simp
                  have hpos : 2 + (digitRun (d2 :: ds2)).1.length ≠ 0 := by omega
                  have hpart : expPart? (c :: d :: d2 :: ds2) = some (digitRun (d2 :: ds2)).2 := by
                    rw [hpart0, hdrop, digitRun_cons_pos hd2]
                    simp
                  have hR := RfcExpTail_expPart hpart
                  rw [hq, if_pos hdig]
                  try dsimp only
                  rw [he3, if_neg hpos]
                  have hget : (c :: d :: d2 :: ds2 ++ t).get? (2 + (digitRun (d2 :: ds2)).1.length) =
                      ((digitRun (d2 :: ds2)).2 ++ t).get? 0 := by
                    rw [get?_eq_drop_zero]
                    rw [show c :: d :: d2 :: ds2 ++ t = c :: d :: ((d2 :: ds2) ++ t) by rfl]
                    rw [drop_cons2_digitRun c d (d2 :: ds2) t]
                  have hrlen : (c :: d :: d2 :: ds2).length =
                      2 + (digitRun (d2 :: ds2)).1.length + (digitRun (d2 :: ds2)).2.length := by
                    have hsplit := digitRun_length (d2 :: ds2)
                    show (d2 :: ds2).length + 1 + 1 = 2 + (digitRun (d2 :: ds2)).1.length + (digitRun (d2 :: ds2)).2.length
                    omega
                  rw [hR]
                  by_cases hemp : (digitRun (d2 :: ds2)).2 = []
                  · have hget' : (c :: d :: d2 :: ds2 ++ t).get? (2 + (digitRun (d2 :: ds2)).1.length) =
                        t.get? 0 := by
                      rw [hget, hemp]; rfl
                    have hguard : cNumGuard (c :: d :: d2 :: ds2 ++ t)
                        (2 + (digitRun (d2 :: ds2)).1.length) =
                        some (2 + (digitRun (d2 :: ds2)).1.length) := by
                      cases h0 : t.get? 0 with
                      | none => exact cNumGuard_some (by rw [hget']; exact h0)
                      | some e' =>
                          exact cNumGuard_some' (by rw [hget']; exact h0)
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
                    have hguard : cNumGuard (c :: d :: d2 :: ds2 ++ t)
                        (2 + (digitRun (d2 :: ds2)).1.length) = none :=
                      cNumGuard_none hget' hc3
                    have hempf : ((digitRun (d2 :: ds2)).2).isEmpty = false := by
                      cases h : (digitRun (d2 :: ds2)).2 with
                      | nil => exact absurd h hemp
                      | cons _ _ => rfl
                    rw [hguard, hempf]
                    rfl
                · have hd2' : isDigitByte d2 = false := by simpa using hd2
                  have hdig : cNumDigit (c :: d :: d2 :: ds2 ++ t) 2 = false := by
                    rw [cNumDigit_at hx2]
                    exact hd2'
                  have hdn : ¬ (cNumDigit (c :: d :: d2 :: ds2 ++ t) 2 = true) := by
                    rw [hdig]; decide
                  have hpart : expPart? (c :: d :: d2 :: ds2) = none := by
                    rw [hpart0, hdrop, digitRun_cons_neg hd2']
                    simp
                  have hR := RfcExpTail_none hpart
                  rw [hq, if_neg hdn, hR]
                  rfl
          · have hnosign : ¬ ((c :: d :: ds ++ t).get? 1 = some 0x2B ∨
                (c :: d :: ds ++ t).get? 1 = some 0x2D) := by
              rw [hx1]
              rintro (h | h)
              · exact hsign (Or.inl (by simpa using h))
              · exact hsign (Or.inr (by simpa using h))
            have hq : cNumExpQ (c :: d :: ds ++ t) = 1 := by
              rw [cNumExpQ, if_neg hnosign]
            have hdrop : dropExpSign (d :: ds) = d :: ds := by
              have hp : d ≠ 0x2B := fun h => hsign (Or.inl h)
              have hm : d ≠ 0x2D := fun h => hsign (Or.inr h)
              simp [dropExpSign, hp, hm]
            by_cases hd : isDigitByte d = true
            · have hdig : cNumDigit (c :: d :: ds ++ t) 1 = true := by
                rw [cNumDigit_at hx1]
                exact hd
              have he3 : cNumRunEnd (c :: d :: ds ++ t) 1 =
                  1 + (digitRun (d :: ds)).1.length := by
                rw [show c :: d :: ds ++ t = c :: ((d :: ds) ++ t) by rfl]
                rw [cNumRunEnd_one, digitRun_append_head (fun c h => not_digit_of_nonscalar (ht c h))]
                try simp
              have hpos : 1 + (digitRun (d :: ds)).1.length ≠ 0 := by omega
              have hpart : expPart? (c :: d :: ds) = some (digitRun (d :: ds)).2 := by
                rw [hpart0, hdrop, digitRun_cons_pos hd]
                simp
              have hR := RfcExpTail_expPart hpart
              rw [hq, if_pos hdig]
              try dsimp only
              rw [he3, if_neg hpos]
              have hget : (c :: d :: ds ++ t).get? (1 + (digitRun (d :: ds)).1.length) =
                  ((digitRun (d :: ds)).2 ++ t).get? 0 := by
                rw [get?_eq_drop_zero]
                rw [show c :: d :: ds ++ t = c :: ((d :: ds) ++ t) by rfl]
                rw [drop_cons_digitRun c (d :: ds) t]
              have hrlen : (c :: d :: ds).length =
                  1 + (digitRun (d :: ds)).1.length + (digitRun (d :: ds)).2.length := by
                have hsplit := digitRun_length (d :: ds)
                show (d :: ds).length + 1 = 1 + (digitRun (d :: ds)).1.length + (digitRun (d :: ds)).2.length
                omega
              rw [hR]
              by_cases hemp : (digitRun (d :: ds)).2 = []
              · have hget' : (c :: d :: ds ++ t).get? (1 + (digitRun (d :: ds)).1.length) =
                    t.get? 0 := by
                  rw [hget, hemp]; rfl
                have hguard : cNumGuard (c :: d :: ds ++ t)
                    (1 + (digitRun (d :: ds)).1.length) =
                    some (1 + (digitRun (d :: ds)).1.length) := by
                  cases h0 : t.get? 0 with
                  | none => exact cNumGuard_some (by rw [hget']; exact h0)
                  | some e' =>
                      exact cNumGuard_some' (by rw [hget']; exact h0)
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
                have hguard : cNumGuard (c :: d :: ds ++ t)
                    (1 + (digitRun (d :: ds)).1.length) = none :=
                  cNumGuard_none hget' hc3
                have hempf : ((digitRun (d :: ds)).2).isEmpty = false := by
                  cases h : (digitRun (d :: ds)).2 with
                  | nil => exact absurd h hemp
                  | cons _ _ => rfl
                rw [hguard, hempf]
                rfl
            · have hd' : isDigitByte d = false := by simpa using hd
              have hdig : cNumDigit (c :: d :: ds ++ t) 1 = false := by
                rw [cNumDigit_at hx1]
                exact hd'
              have hdn : ¬ (cNumDigit (c :: d :: ds ++ t) 1 = true) := by
                rw [hdig]; decide
              have hpart : expPart? (c :: d :: ds) = none := by
                rw [hpart0, hdrop, digitRun_cons_neg hd']
                simp
              have hR := RfcExpTail_none hpart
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
      rw [cNumExp, if_neg hcond]
      have hcscalar : isScalarByte c = true := hr c (by simp)
      have hx0' : (c :: cs ++ t).get? 0 = some c := hx0
      have hguard : cNumGuard (c :: cs ++ t) 0 = none := cNumGuard_none hx0' hcscalar
      have hpart : expPart? (c :: cs) = some (c :: cs) := expPart?_not_e hbeq
      have hR := RfcExpTail_expPart hpart
      rw [hguard, hR]
      simp

/-! ### The fraction stage -/

private theorem fracPart?_dot_cons {u : List UInt8} :
    fracPart? (0x2E :: u) =
      (let r := digitRun u
       if r.1.isEmpty then none else some r.2) := by
  rw [fracPart?.eq_1]

private theorem fracPart?_not_dot {c : UInt8} {u : List UInt8} (hc : c ≠ 0x2E) :
    fracPart? (c :: u) = some (c :: u) := by
  rw [fracPart?.eq_2 (c :: u) (by
    intro cs heq
    exact hc (by injection heq))]

private theorem cNumTail_spec {r t : List UInt8}
    (hr : ∀ c ∈ r, isScalarByte c = true)
    (ht : ∀ c, t.get? 0 = some c → isScalarByte c = false) :
    cNumTail (r ++ t) = if RfcNumberTail r then some r.length else none := by
  rcases r with _ | ⟨c, cs⟩
  · have hne : ¬ (([] : List UInt8) ++ t).get? 0 = some 0x2E :=
      not_some_of_nonscalar ht isScalarByte_dot
    rw [cNumTail, if_neg hne]
    have hpart : fracPart? ([] : List UInt8) = some [] := rfl
    have hR := RfcNumberTail_fracPart hpart
    rw [hR]
    have hE : RfcExpTail ([] : List UInt8) = true := by
      rw [RfcExpTail_expPart (r := []) (r3 := []) rfl]
      rfl
    have hE2 := cNumExp_spec (r := ([] : List UInt8)) (t := t) (by simp) ht
    rw [hE2, hE]
    try simp
  · have hx0 : (c :: cs ++ t).get? 0 = some c := rfl
    by_cases hdot : c = 0x2E
    · subst hdot
      have hcond : ((0x2E :: cs ++ t).get? 0 = some 0x2E) := rfl
      rw [cNumTail, if_pos hcond]
      cases cs with
      | nil =>
          have hx1 : (0x2E :: ([] : List UInt8) ++ t).get? 1 = t.get? 0 := by
            show ((0x2E :: ([] : List UInt8)) ++ t).get? 1 = t.get? 0
            simp
          have hdig : cNumDigit (0x2E :: ([] : List UInt8) ++ t) 1 = false :=
            cNumDigit_t0_false hx1 ht
          have hdn : ¬ (cNumDigit (0x2E :: ([] : List UInt8) ++ t) 1 = true) := by
            rw [hdig]; decide
          have hpart : fracPart? (0x2E :: ([] : List UInt8)) = none := by
            rw [fracPart?_dot_cons]
            simp [digitRun]
          have hR := RfcNumberTail_none hpart
          rw [if_neg hdn, hR]
          rfl
      | cons d ds =>
          by_cases hd : isDigitByte d = true
          · have hdig : cNumDigit (0x2E :: d :: ds ++ t) 1 = true := by
              rw [cNumDigit_at (x := (0x2E :: d :: ds ++ t)) (k := 1) rfl]
              exact hd
            have he2 : cNumRunEnd (0x2E :: d :: ds ++ t) 1 =
                1 + (digitRun (d :: ds)).1.length := by
              rw [show 0x2E :: d :: ds ++ t = 0x2E :: ((d :: ds) ++ t) by rfl]
              rw [cNumRunEnd_one,
                digitRun_append_head (fun c h => not_digit_of_nonscalar (ht c h))]
              try simp
            have hpos : 1 + (digitRun (d :: ds)).1.length ≠ 0 := by omega
            have hpart : fracPart? (0x2E :: d :: ds) = some (digitRun (d :: ds)).2 := by
              rw [fracPart?_dot_cons, digitRun_cons_pos hd]
              simp
            have hR := RfcNumberTail_fracPart hpart
            rw [if_pos hdig]
            try dsimp only
            rw [he2, if_neg hpos]
            have hdrop : (0x2E :: d :: ds ++ t).drop
                (1 + (digitRun (d :: ds)).1.length) = (digitRun (d :: ds)).2 ++ t := by
              rw [show 0x2E :: d :: ds ++ t = 0x2E :: ((d :: ds) ++ t) by rfl]
              exact drop_cons_digitRun 0x2E (d :: ds) t
            rw [hdrop]
            rw [cNumExp_spec (r := (digitRun (d :: ds)).2) (t := t)
              (digitrun_rest_scalar_cons (a := 0x2E) hr) ht]
            rw [hR]
            have hrlen : (0x2E :: d :: ds).length =
                1 + (digitRun (d :: ds)).1.length + (digitRun (d :: ds)).2.length := by
              have h2 := digitRun_length (d :: ds)
              show (d :: ds).length + 1 = 1 + (digitRun (d :: ds)).1.length + (digitRun (d :: ds)).2.length
              omega
            by_cases hE : RfcExpTail (digitRun (d :: ds)).2
            · rw [if_pos hE, if_pos hE]
              try simp [hrlen]
            · rw [if_neg hE, if_neg hE]
              try rfl
          · have hd' : isDigitByte d = false := by simpa using hd
            have hdig : cNumDigit (0x2E :: d :: ds ++ t) 1 = false := by
              rw [cNumDigit_at (x := (0x2E :: d :: ds ++ t)) (k := 1) rfl]
              exact hd'
            have hdn : ¬ (cNumDigit (0x2E :: d :: ds ++ t) 1 = true) := by
              rw [hdig]; decide
            have hpart : fracPart? (0x2E :: d :: ds) = none := by
              rw [fracPart?_dot_cons, digitRun_cons_neg hd']
              simp
            have hR := RfcNumberTail_none hpart
            rw [if_neg hdn, hR]
            rfl
    · have hcond : ¬ ((c :: cs ++ t).get? 0 = some 0x2E) := by
        rw [hx0]; simp [hdot]
      rw [cNumTail, if_neg hcond]
      have hpart : fracPart? (c :: cs) = some (c :: cs) := fracPart?_not_dot hdot
      have hR := RfcNumberTail_fracPart hpart
      rw [hR, cNumExp_spec (r := c :: cs) (t := t) hr ht]

/-! ### The integer stage -/

private theorem intPart?_head_digit {d : UInt8} {ds : List UInt8}
    (hd : isDigitByte d = true) :
    intPart? (d :: ds) =
      (if (digitRun ds).1.length = 0 ∨ d ≠ 0x30 then
        some (digitRun (d :: ds)).2 else none) := by
  rw [intPart?.eq_1, digitRun_cons_pos hd]
  simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, List.length_cons,
    List.head?_cons]
  by_cases h1 : (digitRun ds).1.length = 0 <;> by_cases h2 : d = 0x30 <;> simp [h1, h2]

private theorem intPart?_head_nondigit {d : UInt8} {ds : List UInt8}
    (hd : isDigitByte d = false) : intPart? (d :: ds) = none := by
  rw [intPart?.eq_1, digitRun_cons_neg hd]
  simp

private theorem intPart?_head_digit_none {d : UInt8} {ds : List UInt8}
    (hd : isDigitByte d = true) (h : d = 0x30 ∧ 0 < (digitRun ds).1.length) :
    intPart? (d :: ds) = none := by
  rw [intPart?_head_digit hd]
  have hlen : (digitRun ds).1.length ≠ 0 := by omega
  simp [h.1, hlen]

private theorem intPart?_head_digit_some {d : UInt8} {ds : List UInt8}
    (hd : isDigitByte d = true)
    (h : ¬ (d = 0x30 ∧ 0 < (digitRun ds).1.length)) :
    intPart? (d :: ds) = some (digitRun (d :: ds)).2 := by
  rw [intPart?_head_digit hd]
  have hc : (digitRun ds).1.length = 0 ∨ d ≠ 0x30 := by
    by_cases h1 : d = 0x30
    · have hnot : ¬ 0 < (digitRun ds).1.length := fun hp => h ⟨h1, hp⟩
      omega
    · exact Or.inr h1
  rw [if_pos hc]

private theorem intPart?_nil : intPart? ([] : List UInt8) = none := by
  rw [intPart?.eq_1]
  simp [digitRun]

private theorem RfcNumber_eq_tail {l r1 : List UInt8}
    (h : intPart? (dropSign l) = some r1) : RfcNumber l = RfcNumberTail r1 := by
  unfold RfcNumber RfcNumberTail RfcExpTail
  rw [h]
  simp only [Option.bind]
  cases hf : fracPart? r1 with
  | none => simp [hf]
  | some r2 =>
      cases he : expPart? r2 with
      | none => simp [hf, he]
      | some r3 => simp [hf, he]

private theorem RfcNumber_eq_false {l : List UInt8}
    (h : intPart? (dropSign l) = none) : RfcNumber l = false := by
  unfold RfcNumber
  rw [h]
  simp

private theorem dropSign_minus (cs : List UInt8) : dropSign (0x2D :: cs) = cs := rfl

private theorem dropSign_other {c : UInt8} {cs : List UInt8} (h : c ≠ 0x2D) :
    dropSign (c :: cs) = c :: cs := by
  rw [dropSign]
  simp [h]

private theorem cNumEnd_spec {r t : List UInt8}
    (hr : ∀ c ∈ r, isScalarByte c = true)
    (ht : ∀ c, t.get? 0 = some c → isScalarByte c = false) :
    cNumEnd (r ++ t) = if RfcNumber r then some r.length else none := by
  rcases r with _ | ⟨c, cs⟩
  · have hne : ¬ (([] : List UInt8) ++ t).get? 0 = some 0x2D :=
      not_some_of_nonscalar ht isScalarByte_minus
    rw [cNumEnd, if_neg hne]
    dsimp only
    have hdig : cNumDigit ([] ++ t) 0 = false := cNumDigit_t0_false (by simp) ht
    have hdn : ¬ (cNumDigit ([] ++ t) 0 = true) := by rw [hdig]; decide
    rw [if_neg hdn]
    have hpart : intPart? (dropSign ([] : List UInt8)) = none := intPart?_nil
    have hR := RfcNumber_eq_false hpart
    rw [hR]
    rfl
  · have hx0 : (c :: cs ++ t).get? 0 = some c := rfl
    by_cases hminus : c = 0x2D
    · subst hminus
      have hcond : ((0x2D :: cs ++ t).get? 0 = some 0x2D) := rfl
      rw [cNumEnd, if_pos hcond]
      dsimp only
      have hsign : dropSign (0x2D :: cs) = cs := dropSign_minus cs
      cases cs with
      | nil =>
          have hx1 : (0x2D :: ([] : List UInt8) ++ t).get? 1 = t.get? 0 := by
            show ((0x2D :: ([] : List UInt8)) ++ t).get? 1 = t.get? 0
            simp
          have hdig : cNumDigit (0x2D :: ([] : List UInt8) ++ t) 1 = false :=
            cNumDigit_t0_false hx1 ht
          have hdn : ¬ (cNumDigit (0x2D :: ([] : List UInt8) ++ t) 1 = true) := by
            rw [hdig]; decide
          rw [if_neg hdn]
          have hpart : intPart? (dropSign (0x2D :: ([] : List UInt8))) = none := by
            rw [hsign]
            exact intPart?_nil
          have hR := RfcNumber_eq_false hpart
          rw [hR]
          rfl
      | cons d ds =>
          have hx1 : (0x2D :: d :: ds ++ t).get? 1 = some d := rfl
          have hdgb : cNumDigit (0x2D :: d :: ds ++ t) 1 = isDigitByte d := cNumDigit_at hx1
          by_cases hd : isDigitByte d = true
          · have hdig : cNumDigit (0x2D :: d :: ds ++ t) 1 = true := by rw [hdgb, hd]
            have he1 : cNumRunEnd (0x2D :: d :: ds ++ t) 1 =
                1 + (digitRun (d :: ds)).1.length := by
              rw [show 0x2D :: d :: ds ++ t = 0x2D :: ((d :: ds) ++ t) by rfl]
              rw [cNumRunEnd_one,
                digitRun_append_head (fun c h => not_digit_of_nonscalar (ht c h))]
              try simp
            have hpart := intPart?_head_digit (d := d) (ds := ds) hd
            rw [if_pos hdig]
            try dsimp only
            have hlead : ((0x2D :: d :: ds ++ t).get? 1 = some 0x30 ∧
                1 + 1 < cNumRunEnd (0x2D :: d :: ds ++ t) 1) ↔
                (d = 0x30 ∧ 0 < (digitRun ds).1.length) := by
              rw [hx1, he1, digitRun_cons_pos hd]
              simp only [List.length_cons]
              constructor
              · rintro ⟨h1, h2⟩
                exact ⟨by simpa using h1, by omega⟩
              · rintro ⟨h1, h2⟩
                exact ⟨by simp [h1], by omega⟩
            by_cases hld : d = 0x30 ∧ 0 < (digitRun ds).1.length
            · rw [if_pos (hlead.mpr hld)]
              have hint : intPart? (d :: ds) = none := intPart?_head_digit_none hd hld
              have hR := RfcNumber_eq_false (by rw [hsign]; exact hint)
              rw [hR]
              rfl
            · rw [if_neg (by intro h; exact hld (hlead.mp h)), he1]
              have he1pos : 1 + (digitRun (d :: ds)).1.length ≠ 0 := by omega
              rw [if_neg he1pos]
              have hint : intPart? (d :: ds) = some (digitRun (d :: ds)).2 :=
                intPart?_head_digit_some hd hld
              have hR := RfcNumber_eq_tail (l := 0x2D :: d :: ds)
                (r1 := (digitRun (d :: ds)).2) (by rw [hsign]; exact hint)
              have hdrop : (0x2D :: d :: ds ++ t).drop
                  (1 + (digitRun (d :: ds)).1.length) = (digitRun (d :: ds)).2 ++ t := by
                rw [show 0x2D :: d :: ds ++ t = 0x2D :: ((d :: ds) ++ t) by rfl]
                exact drop_cons_digitRun 0x2D (d :: ds) t
              rw [hdrop]
              rw [cNumTail_spec (r := (digitRun (d :: ds)).2) (t := t)
                (digitrun_rest_scalar_cons (a := 0x2D) hr) ht]
              rw [hR]
              have hrlen : (0x2D :: d :: ds).length =
                  1 + (digitRun (d :: ds)).1.length + (digitRun (d :: ds)).2.length := by
                have h2 := digitRun_length (d :: ds)
                show (d :: ds).length + 1 = 1 + (digitRun (d :: ds)).1.length + (digitRun (d :: ds)).2.length
                omega
              by_cases hT : RfcNumberTail (digitRun (d :: ds)).2
              · rw [if_pos hT, if_pos hT]
                try simp [hrlen]
              · rw [if_neg hT, if_neg hT]
                try rfl
          · have hd' : isDigitByte d = false := by simpa using hd
            have hdig : cNumDigit (0x2D :: d :: ds ++ t) 1 = false := by rw [hdgb, hd']
            have hdn : ¬ (cNumDigit (0x2D :: d :: ds ++ t) 1 = true) := by
              rw [hdig]; decide
            rw [if_neg hdn]
            have hpart : intPart? (d :: ds) = none := intPart?_head_nondigit hd'
            have hR := RfcNumber_eq_false (by rw [hsign]; exact hpart)
            rw [hR]
            rfl
    · have hcond : ¬ ((c :: cs ++ t).get? 0 = some 0x2D) := by
        rw [hx0]; simp [hminus]
      rw [cNumEnd, if_neg hcond]
      dsimp only
      have hsign : dropSign (c :: cs) = c :: cs := dropSign_other hminus
      have hdgb : cNumDigit (c :: cs ++ t) 0 = isDigitByte c := cNumDigit_at rfl
      by_cases hd : isDigitByte c = true
      · have hdig : cNumDigit (c :: cs ++ t) 0 = true := by rw [hdgb, hd]
        have hpart := intPart?_head_digit (d := c) (ds := cs) hd
        rw [if_pos hdig]
        try dsimp only
        cases cs with
        | nil =>
            have hdlen : (digitRun (c :: ([] : List UInt8))).1.length = 1 := by
              rw [digitRun_cons_pos hd]
              rfl
            have he1 : cNumRunEnd (c :: ([] : List UInt8) ++ t) 0 = 1 := by
              rw [cNumRunEnd_zero]
              rw [show c :: ([] : List UInt8) ++ t = (c :: ([] : List UInt8)) ++ t by rfl]
              rw [digitRun_append_head (fun c h => not_digit_of_nonscalar (ht c h)), hdlen]
            have hlead : ((c :: ([] : List UInt8) ++ t).get? 0 = some 0x30 ∧
                0 + 1 < cNumRunEnd (c :: ([] : List UInt8) ++ t) 0) ↔
                (c = 0x30 ∧ 0 < (digitRun ([] : List UInt8)).1.length) := by
              rw [he1]
              simp [digitRun]
            by_cases hld : c = 0x30 ∧ 0 < (digitRun ([] : List UInt8)).1.length
            · rw [if_pos (hlead.mpr hld)]
              have hint : intPart? (c :: ([] : List UInt8)) = none :=
                intPart?_head_digit_none hd hld
              have hR := RfcNumber_eq_false (by rw [hsign]; exact hint)
              rw [hR]
              rfl
            · rw [if_neg (by intro h; exact hld (hlead.mp h)), he1]
              have he1pos : (1 : Nat) ≠ 0 := by decide
              rw [if_neg he1pos]
              have hint : intPart? (c :: ([] : List UInt8)) =
                  some (digitRun (c :: ([] : List UInt8))).2 :=
                intPart?_head_digit_some hd hld
              have hR := RfcNumber_eq_tail (l := c :: ([] : List UInt8))
                (r1 := (digitRun (c :: ([] : List UInt8))).2)
                (by rw [hsign]; exact hint)
              have hdrop : (c :: ([] : List UInt8) ++ t).drop 1 =
                  (digitRun (c :: ([] : List UInt8))).2 ++ t := by
                rw [show (1 : Nat) = (digitRun (c :: ([] : List UInt8))).1.length
                  from hdlen.symm]
                rw [show c :: ([] : List UInt8) ++ t = (c :: ([] : List UInt8)) ++ t by rfl]
                exact drop_digitRun (c :: ([] : List UInt8)) t
              rw [hdrop]
              rw [cNumTail_spec (r := (digitRun (c :: ([] : List UInt8))).2) (t := t)
                (digitrun_rest_scalar hr) ht]
              rw [hR]
              have hrlen : (c :: ([] : List UInt8)).length =
                  (digitRun (c :: ([] : List UInt8))).1.length +
                    (digitRun (c :: ([] : List UInt8))).2.length :=
                digitRun_length (c :: ([] : List UInt8))
              by_cases hT : RfcNumberTail (digitRun (c :: ([] : List UInt8))).2
              · rw [if_pos hT, if_pos hT]
                simp [hrlen, hdlen]
              · rw [if_neg hT, if_neg hT]
        | cons d ds =>
            have he1 : cNumRunEnd (c :: d :: ds ++ t) 0 =
                1 + (digitRun (d :: ds)).1.length := by
              rw [cNumRunEnd_zero]
              rw [show c :: d :: ds ++ t = (c :: d :: ds) ++ t by rfl]
              rw [digitRun_append_head (fun c h => not_digit_of_nonscalar (ht c h)),
                digitRun_cons_pos hd]
              simp <;> omega
            have hlead : ((c :: d :: ds ++ t).get? 0 = some 0x30 ∧
                0 + 1 < cNumRunEnd (c :: d :: ds ++ t) 0) ↔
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
                intPart?_head_digit_none hd hld
              have hR := RfcNumber_eq_false (by rw [hsign]; exact hint)
              rw [hR]
              rfl
            · rw [if_neg (by intro h; exact hld (hlead.mp h)), he1]
              have he1pos : 1 + (digitRun (d :: ds)).1.length ≠ 0 := by omega
              rw [if_neg he1pos]
              have hint : intPart? (c :: d :: ds) = some (digitRun (c :: d :: ds)).2 :=
                intPart?_head_digit_some hd hld
              have hR := RfcNumber_eq_tail (l := c :: d :: ds)
                (r1 := (digitRun (c :: d :: ds)).2) (by rw [hsign]; exact hint)
              have hdrop : (c :: d :: ds ++ t).drop (1 + (digitRun (d :: ds)).1.length) =
                  (digitRun (c :: d :: ds)).2 ++ t := by
                rw [show 1 + (digitRun (d :: ds)).1.length = (digitRun (c :: d :: ds)).1.length from by
                  rw [digitRun_cons_pos hd]; simp <;> omega]
                exact drop_digitRun (c :: d :: ds) t
              rw [hdrop]
              rw [cNumTail_spec (r := (digitRun (c :: d :: ds)).2) (t := t)
                (digitrun_rest_scalar hr) ht]
              rw [hR]
              have hrlen : (c :: d :: ds).length =
                  (digitRun (c :: d :: ds)).1.length + (digitRun (c :: d :: ds)).2.length :=
                digitRun_length (c :: d :: ds)
              have hcons : (digitRun (c :: d :: ds)).1.length =
                  1 + (digitRun (d :: ds)).1.length := by
                rw [digitRun_cons_pos hd] <;> simp <;> omega
              by_cases hT : RfcNumberTail (digitRun (c :: d :: ds)).2
              · rw [if_pos hT, if_pos hT]
                rw [hrlen, hcons]
              · rw [if_neg hT, if_neg hT]
                try rfl
      · have hd' : isDigitByte c = false := by simpa using hd
        have hdig : cNumDigit (c :: cs ++ t) 0 = false := by rw [hdgb, hd']
        have hdn : ¬ (cNumDigit (c :: cs ++ t) 0 = true) := by rw [hdig]; decide
        rw [if_neg hdn]
        have hpart : intPart? (c :: cs) = none := intPart?_head_nondigit hd'
        have hR := RfcNumber_eq_false (by rw [hsign]; exact hpart)
        rw [hR]
        rfl

/-! ### The recognizer's value -/

private theorem rfcEnd_of_start {bs : List UInt8} {i : Nat}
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
    · have hbeq : isDigitByte b = true := (isDigitByte_true_iff b).mpr ⟨h1, h2⟩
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

private theorem cNumVal_eq_rfcEnd {bs : List UInt8} {i : Nat}
    (hstart : bs.get? i = some 0x2D ∨ ∃ d : UInt8, bs.get? i = some d ∧
      48 ≤ d.toNat ∧ d.toNat ≤ 57) :
    cNumVal (bs.drop i) i = rfcEnd bs i := by
  have hbs : bs.drop i = runOf bs i ++ bs.drop (scalarEnd bs i) := drop_runOf_tail bs i
  have hr : ∀ c ∈ runOf bs i, isScalarByte c = true := takeWhile_scalar bs i
  have ht : ∀ c, (bs.drop (scalarEnd bs i)).get? 0 = some c → isScalarByte c = false := tail_nonscalar_head bs i
  have hspec := cNumEnd_spec (r := runOf bs i) (t := bs.drop (scalarEnd bs i)) hr ht
  have hR := rfcEnd_of_start hstart
  unfold cNumVal
  rw [hbs, hspec, hR]
  by_cases h : RfcNumber (runOf bs i)
  · simp [h]
    have hlen : (runOf bs i).length = scalarEnd bs i - i := runOf_length bs i
    have hle : i ≤ scalarEnd bs i := by unfold scalarEnd; omega
    omega
  · simp [h]



/-! ### Stepping helpers for the transcription -/

private theorem rfcStepAssign {E : Env} {m : Mem} {x : VarName} {e : Expr} {v : Val}
    {b : Stmt} {k : Cont} (h : evalExpr E m e = .ok v) :
    Step ⟨E, m, .assign (.local x) e, .seq b k⟩ (.step ⟨E.update x v, m, b, k⟩) :=
  Step.assignLocal h (Resume.seq (E.update x v) m b k)

private theorem rfcStepIteT {E : Env} {m : Mem} {c : Expr} {t e : Stmt} {k : Cont}
    (h : evalCond E m c = .ok true) : Step ⟨E, m, .ite c t e, k⟩ (.step ⟨E, m, t, k⟩) :=
  Step.iteTrue h

private theorem rfcStepIteF {E : Env} {m : Mem} {c : Expr} {t e : Stmt} {k : Cont}
    (h : evalCond E m c = .ok false) : Step ⟨E, m, .ite c t e, k⟩ (.step ⟨E, m, e, k⟩) :=
  Step.iteFalse h

private theorem rfcStepSkip {E : Env} {m : Mem} {b : Stmt} {k : Cont} :
    Step ⟨E, m, .skip, .seq b k⟩ (.step ⟨E, m, b, k⟩) :=
  Step.skip (Resume.seq E m b k)

private theorem rfcStepRetZero {E : Env} {m : Mem} {rest : Stmt} {k : Cont}
    (hk : ResumeRet E m k (.int 0) (.ret (.int 0) m)) :
    Step ⟨E, m, rfcRetZero, .seq rest k⟩ (.ret (.int 0) m) :=
  Step.retSomeResume (by simp [evalExpr]) (ResumeRet.seq hk)

private theorem rfcStepRet {E : Env} {m : Mem} {v : Val} (h : E "e" = some v) :
    Step ⟨E, m, .ret (some (.var "e" .u64)), .stop⟩ (.ret v m) :=
  Step.retSome (by simp [evalExpr, h])

private theorem numberKernel_exec {b o n s : Nat} {m : Mem}
    (hpre : numberPre [.ptr b o, .int (n : Int), .int (s : Int)] m) :
    numberKernel.kernel.exec [.ptr b o, .int (n : Int), .int (s : Int)] m
      = .ok (.int (numberResult (byteOf m b o) n s : Int)) m := by
  classical
  have hh := number_totalCorrect [.ptr b o, .int (n : Int), .int (s : Int)] m hpre
  have hpost : numberPost [.ptr b o, .int (n : Int), .int (s : Int)] m
      (Classical.choose hh) (Classical.choose (Classical.choose_spec hh)) :=
    (Classical.choose_spec (Classical.choose_spec hh)).2
  unfold numberPost at hpost
  rcases hpost with ⟨b', o', n', i', hargs, hm', hv, -⟩
  simp only [List.cons.injEq, and_true] at hargs
  rcases hargs with ⟨h1, h2, h3⟩
  injection h1 with hb ho
  injection h2 with hn
  injection h3 with hi
  cases hb
  cases ho
  cases hn
  cases hi
  dsimp only [numberKernel, Kernel.ofContract]
  have hpre' : numberContract.pre [.ptr b o, .int (n : Int), .int (s : Int)] m := hpre
  have hstep : (if hp : numberContract.pre [.ptr b o, .int (n : Int), .int (s : Int)] m then
      KernelOutcome.ok (Classical.choose (number_totalCorrect [.ptr b o, .int (n : Int), .int (s : Int)] m hp))
        (Classical.choose (Classical.choose_spec
          (number_totalCorrect [.ptr b o, .int (n : Int), .int (s : Int)] m hp)))
    else KernelOutcome.fault Fault.undefinedValue)
      = KernelOutcome.ok (Classical.choose (number_totalCorrect [.ptr b o, .int (n : Int), .int (s : Int)] m hpre'))
          (Classical.choose (Classical.choose_spec
            (number_totalCorrect [.ptr b o, .int (n : Int), .int (s : Int)] m hpre'))) := by
    exact dif_pos hpre'
  exact hstep.trans (by rw [hm', hv])

private theorem rfcScan_step {E : Env} {m : Mem} {b o n s : Nat} {idx : Expr}
    {rest : Stmt} {k : Cont}
    (hargs : evalExprs E m [.var "data" (.ptr .u8), .var "n" .u64, idx]
      = .ok [.ptr b o, .int (n : Int), .int (s : Int)])
    (hpre : numberPre [.ptr b o, .int (n : Int), .int (s : Int)] m) :
    Step ⟨E, m, .extern numberKernel [.var "data" (.ptr .u8), .var "n" .u64, idx]
        (some "d"), .seq rest k⟩
      (.step ⟨E.update "d" (.int (numberResult (byteOf m b o) n s : Int)), m, rest, k⟩) := by
  classical
  refine Step.extern hargs (decide_eq_true hpre) (numberKernel_exec hpre) ?_
  exact Resume.seq (E.update "d" (.int (numberResult (byteOf m b o) n s : Int))) m rest k

private theorem rfc_scan_args {E : Env} {m : Mem} {b o : Nat} {idx : Expr} {s : Nat}
    (hdata : E "data" = some (.ptr b o)) (hn : E "n" = some (.int (n : Int)))
    (hidx : evalExpr E m idx = .ok (.int (s : Int))) :
    evalExprs E m [.var "data" (.ptr .u8), .var "n" .u64, idx]
      = .ok [.ptr b o, .int (n : Int), .int (s : Int)] := by
  simp [evalExprs, evalExpr, hdata, hn, hidx]

/-! ## Bridge to the transcription's run -/

private def absOpt (i : Nat) : Option Nat → Nat
  | some k => i + k
  | none => 0

private theorem lt_of_get?_eq_some {l : List UInt8} {k : Nat} {c : UInt8}
    (h : l.get? k = some c) : k < l.length := by
  simp only [List.get?] at h
  exact (List.getElem?_eq_some_iff.mp h).1

private theorem get?_nil_iff_none {l : List UInt8} {k : Nat} :
    l.get? k = none ↔ l.length ≤ k := by
  simp only [List.get?]
  exact List.getElem?_eq_none_iff

private theorem get?_drop (bs : List UInt8) (i k : Nat) :
    (bs.drop i).get? k = bs.get? (i + k) := by
  simp only [List.get?]
  rw [List.getElem?_drop]

private theorem get?_eq_some_getElem {bs : List UInt8} {s : Nat} {h : s < bs.length} {c : UInt8} :
    bs.get? s = some c ↔ bs.get ⟨s, h⟩ = c := by
  rw [List.get?]
  constructor
  · intro hc
    exact (List.getElem?_eq_some_iff.mp hc).2
  · intro hc
    exact List.getElem?_eq_some_iff.mpr ⟨h, hc⟩

private theorem cNumDigit_eq_true_iff (l : List UInt8) (k : Nat) :
    cNumDigit l k = true ↔ ∃ c, l.get? k = some c ∧ isDigitByte c = true := by
  unfold cNumDigit
  cases h : l.get? k with
  | none => simp
  | some c => simp

private theorem cNumDigit_drop (bs : List UInt8) (i k : Nat) :
    cNumDigit (bs.drop i) k = cNumDigit bs (i + k) := by
  simp only [cNumDigit, get?_drop]

/-! ## The transcription's typed locals -/

private def rfcEnvAt (b o i n s d e : Nat) : Env :=
  fun x =>
    if x = "s" then some (.int (s : Int))
    else if x = "d" then some (.int (d : Int))
    else if x = "e" then some (.int (e : Int))
    else rfcInitEnv b o i n x

private theorem rfcEnvAt_s (b o i n s d e : Nat) :
    rfcEnvAt b o i n s d e "s" = some (.int (s : Int)) := by
  simp [rfcEnvAt]

private theorem rfcEnvAt_d (b o i n s d e : Nat) :
    rfcEnvAt b o i n s d e "d" = some (.int (d : Int)) := by
  simp [rfcEnvAt]

private theorem rfcEnvAt_e (b o i n s d e : Nat) :
    rfcEnvAt b o i n s d e "e" = some (.int (e : Int)) := by
  simp [rfcEnvAt]

private theorem rfcEnvAt_data (b o i n s d e : Nat) :
    rfcEnvAt b o i n s d e "data" = some (.ptr b o) := by
  simp [rfcEnvAt, rfcInitEnv_data]

private theorem rfcEnvAt_n (b o i n s d e : Nat) :
    rfcEnvAt b o i n s d e "n" = some (.int (n : Int)) := by
  simp [rfcEnvAt, rfcInitEnv_n]

private theorem rfcEnvAt_update_s (b o i n s d e s' : Nat) :
    (rfcEnvAt b o i n s d e).update "s" (.int (s' : Int)) = rfcEnvAt b o i n s' d e := by
  funext x
  by_cases hx : x = "s"
  · subst hx
    simp [Env.update, rfcEnvAt]
  · simp [Env.update, rfcEnvAt, hx]

private theorem rfcEnvAt_update_d (b o i n s d e d' : Nat) :
    (rfcEnvAt b o i n s d e).update "d" (.int (d' : Int)) = rfcEnvAt b o i n s d' e := by
  funext x
  by_cases hx : x = "d"
  · subst hx
    simp [Env.update, rfcEnvAt]
  · simp [Env.update, rfcEnvAt, hx]

private theorem rfcEnvAt_update_e (b o i n s d e e' : Nat) :
    (rfcEnvAt b o i n s d e).update "e" (.int (e' : Int)) = rfcEnvAt b o i n s d e' := by
  funext x
  by_cases hx : x = "e"
  · subst hx
    simp [Env.update, rfcEnvAt]
  · simp [Env.update, rfcEnvAt, hx]

private theorem rfcInitEnv_updates (b o i n : Nat) :
    (((rfcInitEnv b o i n).update "s" (.int (i : Int))).update "d" (.int 0)).update "e" (.int 0)
      = rfcEnvAt b o i n i 0 0 := by
  funext x
  by_cases hx : x = "e"
  · subst hx
    simp [Env.update, rfcEnvAt]
  · by_cases hy : x = "d"
    · subst hy
      simp [Env.update, rfcEnvAt, hx]
    · by_cases hz : x = "s"
      · subst hz
        simp [Env.update, rfcEnvAt, hx, hy]
      · simp [Env.update, rfcEnvAt, hx, hy, hz]

/-! ## Expression evaluation ingredients -/

private theorem evalAndThen_gen {E : Env} {m : Mem} {a b : Expr} {P Q : Prop}
    [Decidable P] [Decidable Q]
    (ha : evalExpr E m a = .ok (.int (if P then 1 else 0)))
    (hb : P → evalExpr E m b = .ok (.int (if Q then 1 else 0))) :
    evalExpr E m (.andThen a b) = .ok (.int (if P ∧ Q then 1 else 0)) := by
  by_cases hp : P
  · have h1 : evalExpr E m a = .ok (.int 1) := by simpa [hp] using ha
    have h := eval_andThen_of E m a b 1 (if Q then 1 else 0) (by simp)
      (by split <;> simp) h1 (hb hp)
    rw [h]
    by_cases hq : Q <;> simp [hp, hq]
  · have h1 : evalExpr E m a = .ok (.int 0) := by simpa [hp] using ha
    rw [eval_andThen_zero_left E m a b h1]
    simp [hp]

private theorem evalOrElse_gen {E : Env} {m : Mem} {a b : Expr} {P Q : Prop}
    [Decidable P] [Decidable Q]
    (ha : evalExpr E m a = .ok (.int (if P then 1 else 0)))
    (hb : ¬ P → evalExpr E m b = .ok (.int (if Q then 1 else 0))) :
    evalExpr E m (.orElse a b) = .ok (.int (if P ∨ Q then 1 else 0)) := by
  by_cases hp : P
  · have h1 : evalExpr E m a = .ok (.int 1) := by simpa [hp] using ha
    have h : evalExpr E m (.orElse a b) = .ok (.int 1) := by
      simp [evalExpr, h1, Val.truthy]
    rw [h]
    simp [hp]
  · have h1 : evalExpr E m a = .ok (.int 0) := by simpa [hp] using ha
    have h := eval_orElse_of E m a b 0 (if Q then 1 else 0) (by simp)
      (by split <;> simp) h1 (hb hp)
    rw [h]
    by_cases hq : Q <;> simp [hp, hq]

private theorem evalCond_int {E : Env} {m : Mem} {c : Expr} {z : Int}
    (h : evalExpr E m c = .ok (.int z)) :
    evalCond E m c = .ok (decide (z ≠ 0)) := by
  unfold evalCond
  rw [h]
  rfl

private theorem evalCond_andThen_gen {E : Env} {m : Mem} {a b : Expr} {P Q : Prop}
    [Decidable P] [Decidable Q]
    (ha : evalExpr E m a = .ok (.int (if P then 1 else 0)))
    (hb : P → evalExpr E m b = .ok (.int (if Q then 1 else 0))) :
    evalCond E m (.andThen a b) = .ok (decide (P ∧ Q)) := by
  rw [evalCond_int (evalAndThen_gen ha hb)]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

/-! ## The byte bound and the digit-run result -/

private theorem byteOf_le (m : Mem) (b o k : Nat) : byteOf m b o k ≤ 255 := by
  unfold byteOf
  split
  · rename_i cb hc
    have h := UInt8.toNat_lt cb
    have h256 : (2 : Nat) ^ 8 = 256 := by decide
    omega
  · exact Nat.zero_le _

private theorem decVal_le_crude (get : Nat → Nat) (s k : Nat)
    (hget : ∀ j, get j ≤ 255) : decVal get s k ≤ 255 * 10 ^ k := by
  have hmain : decVal get s k ≤ 23 * (10 ^ k - 1) := by
    induction k with
    | zero => simp [decVal]
    | succ n ih =>
        have hd : get (s + n) - 48 ≤ 207 := by
          have := hget (s + n)
          omega
        have hp : (10 : Nat) ^ (n + 1) = 10 ^ n * 10 := Nat.pow_succ 10 n
        show decVal get s n * 10 + (get (s + n) - 48) ≤ 23 * (10 ^ (n + 1) - 1)
        rw [hp]
        have hm : decVal get s n * 10 ≤ 23 * (10 ^ n - 1) * 10 :=
          Nat.mul_le_mul_right 10 ih
        have h10 : 1 ≤ 10 ^ n := Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < 10))
        have hid : 23 * (10 ^ n * 10 - 1) = 23 * (10 ^ n - 1) * 10 + 207 := by omega
        rw [hid]
        exact Nat.add_le_add hm hd
  calc decVal get s k ≤ 23 * (10 ^ k - 1) := hmain
    _ ≤ 23 * 10 ^ k := Nat.mul_le_mul_left 23 (Nat.sub_le _ _)
    _ ≤ 255 * 10 ^ k := by
        have h := Nat.mul_le_mul_right (10 ^ k) (by decide : 23 ≤ 255)
        simpa [Nat.mul_comm] using h

private theorem decVal_lt_two64_crude (get : Nat → Nat) (s k : Nat) (hk : k ≤ 8)
    (hget : ∀ j, get j ≤ 255) : decVal get s k < 2 ^ 64 := by
  have h1 := decVal_le_crude get s k hget
  have h2 : 10 ^ k ≤ 10 ^ 8 := Nat.pow_le_pow_right (by decide : 1 ≤ 10) hk
  have h3 : 255 * 10 ^ k ≤ 255 * (10 ^ 8) := Nat.mul_le_mul_left 255 h2
  have h8 : (10 : Nat) ^ 8 = 100000000 := by decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  omega

private theorem numberResult_eq_runEnd {bs : List UInt8} {b o n s : Nat} {m : Mem}
    (hlen : bs.length = n) (hn8 : n ≤ 8)
    (hbytes : (Assertion.bytes b o bs).holds m) (hs : s ≤ n) :
    numberResult (byteOf m b o) n s = s + (digitRun (bs.drop s)).1.length := by
  have hstop : scanStop (byteOf m b o) n s = s + (digitRun (bs.drop s)).1.length := by
    rw [← hlen]
    exact scanStop_digitRun hbytes s (by omega)
  have hlen2 : (digitRun (bs.drop s)).1.length ≤ n - s := by
    have h1 := digitRun_len_le (bs.drop s)
    rw [List.length_drop, hlen] at h1
    omega
  have hk8 : (digitRun (bs.drop s)).1.length ≤ 8 := by omega
  unfold numberResult
  rw [hstop]
  have hlt : decVal (byteOf m b o) s
      (s + (digitRun (bs.drop s)).1.length - s) < 2 ^ 64 := by
    rw [Nat.add_sub_cancel_left]
    exact decVal_lt_two64_crude (byteOf m b o) s _ hk8 (fun j => byteOf_le m b o j)
  rw [if_pos hlt]

private theorem start_of_RfcNumber {bs : List UInt8} {i : Nat}
    (h : RfcNumber (runOf bs i) = true) :
    bs.get? i = some 0x2D ∨ ∃ d : UInt8, bs.get? i = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
  have hne : runOf bs i ≠ [] := by
    intro hnil
    rw [hnil, RfcNumber_nil] at h
    exact Bool.noConfusion h
  obtain ⟨c, hc, hdig⟩ :
      ∃ c : UInt8, bs.get? i = some c ∧ (isDigitByte c = true ∨ c = 0x2D) := by
    cases hr : runOf bs i with
    | nil => exact absurd hr hne
    | cons d ds =>
        have hhead : (runOf bs i).head? = some d := by rw [hr]; rfl
        have hget := runOf_head hne hhead
        have hR : RfcNumber (d :: ds) = true := by rw [← hr]; exact h
        exact ⟨d, hget, RfcNumber_head_digit_or_minus hR d rfl⟩
  rcases hdig with hd | hm
  · right
    have hb := (isDigitByte_true_iff c).mp hd
    exact ⟨c, hc, hb.1, hb.2⟩
  · left
    rw [hc, hm]

/-! ## The boundary fold -/

private theorem evalNeChain (l : List Int) {E : Env} {m : Mem} {idx : Expr} {c : UInt8}
    (hbyte : evalExpr E m (byteAt idx) = .ok (.int (c.toNat : Int))) :
    evalExpr E m
        (l.foldr (fun d acc => .andThen (.cmp .ne (byteAt idx) (.const (.int d) .u8)) acc)
          (.const (.int 1) .bool))
      = .ok (.int (if ∀ d ∈ l, (c.toNat : Int) ≠ d then 1 else 0)) := by
  induction l with
  | nil => simp [evalExpr]
  | cons d0 l ih =>
      simp only [List.foldr]
      have hne := rfc_eval_byteNe_int hbyte d0
      have hne' : evalExpr E m (.cmp .ne (byteAt idx) (.const (.int d0) .u8))
          = .ok (.int (if (c.toNat : Int) ≠ d0 then 1 else 0)) := by
        rw [hne]
        by_cases h : (c.toNat : Int) = d0 <;> simp [h]
      have h := evalAndThen_gen (P := (c.toNat : Int) ≠ d0)
        (Q := ∀ d ∈ l, (c.toNat : Int) ≠ d) hne' (fun _ => ih)
      rw [h]
      have hmem : (∀ d ∈ d0 :: l, (c.toNat : Int) ≠ d)
          ↔ ((c.toNat : Int) ≠ d0 ∧ ∀ d ∈ l, (c.toNat : Int) ≠ d) := by
        constructor
        · intro hall
          exact ⟨hall d0 (by simp), fun d hd => hall d (List.mem_cons_of_mem d0 hd)⟩
        · intro h d hd
          rcases List.mem_cons.mp hd with rfl | hdl
          · exact h.1
          · exact h.2 d hdl
      by_cases hP : (c.toNat : Int) ≠ d0 ∧ ∀ d ∈ l, (c.toNat : Int) ≠ d
      · have hQ : ∀ d ∈ d0 :: l, (c.toNat : Int) ≠ d := hmem.mpr hP
        simp [hP, hQ]
      · have hQ : ¬ ∀ d ∈ d0 :: l, (c.toNat : Int) ≠ d := fun hh => hP (hmem.mp hh)
        simp [hP, hQ]

private theorem boundary_iff (c : UInt8) :
    (∀ d ∈ ([34, 44, 58, 91, 93, 123, 125, 32, 9, 10, 13] : List Int), (c.toNat : Int) ≠ d)
      ↔ isScalarByte c = true := by
  rw [isScalarByte_true_nat]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hc; exact h 34 (by simp) (by rw [hc]; rfl)
    · intro hc; exact h 44 (by simp) (by rw [hc]; rfl)
    · intro hc; exact h 58 (by simp) (by rw [hc]; rfl)
    · intro hc; exact h 91 (by simp) (by rw [hc]; rfl)
    · intro hc; exact h 93 (by simp) (by rw [hc]; rfl)
    · intro hc; exact h 123 (by simp) (by rw [hc]; rfl)
    · intro hc; exact h 125 (by simp) (by rw [hc]; rfl)
    · intro hc; exact h 32 (by simp) (by rw [hc]; rfl)
    · intro hc; exact h 9 (by simp) (by rw [hc]; rfl)
    · intro hc; exact h 10 (by simp) (by rw [hc]; rfl)
    · intro hc; exact h 13 (by simp) (by rw [hc]; rfl)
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

/-! ### Byte-value bridges for the branch conditions -/

private theorem evalByteIs_gen {bs : List UInt8} {b o n : Nat} {m : Mem} {E : Env}
    {idx : Expr} {k : Nat} {d : Nat}
    (hdata : E "data" = some (.ptr b o)) (hidxty : idx.ty = .u64)
    (hidx : evalExpr E m idx = .ok (.int (k : Int))) (hk64 : k < 2 ^ 64)
    (hlen : bs.length = n) (hbytes : (Assertion.bytes b o bs).holds m)
    (hkn : k < n) (hd : d < 256) :
    evalExpr E m (rfcByteIs idx d) =
      .ok (.int (if bs.get? k = some (UInt8.ofNat d) then 1 else 0)) := by
  have hcell : m.cell? b (o + k) = some (.byte (bs.get ⟨k, by omega⟩)) :=
    hbytes k (by omega)
  have hbyte := rfc_eval_byteAt hdata hidxty hidx hk64 hcell
  rw [rfc_eval_byteIs hbyte d]
  have hget : bs.get? k = some (bs.get ⟨k, by omega⟩) :=
    (get?_eq_some_getElem (h := by omega)).mpr rfl
  rw [hget]
  simp only [Option.some.injEq]
  by_cases h : (bs.get ⟨k, by omega⟩).toNat = d
  · have hU : (bs.get ⟨k, by omega⟩) = UInt8.ofNat d := by
      rw [← UInt8.toNat_inj]
      exact h.trans (UInt8.toNat_ofNat_of_lt hd).symm
    rw [if_pos h, if_pos hU]
  · have hU : ¬ (bs.get ⟨k, by omega⟩) = UInt8.ofNat d := by
      intro hh
      apply h
      rw [hh]
      exact UInt8.toNat_ofNat_of_lt hd
    rw [if_neg h, if_neg hU]

private theorem evalDigitAt_gen {bs : List UInt8} {b o n : Nat} {m : Mem} {E : Env}
    {idx : Expr} {k : Nat}
    (hdata : E "data" = some (.ptr b o)) (hidxty : idx.ty = .u64)
    (hidx : evalExpr E m idx = .ok (.int (k : Int))) (hk64 : k < 2 ^ 64)
    (hn : E "n" = some (.int (n : Int))) (hn64 : n < 2 ^ 64)
    (hlen : bs.length = n) (hbytes : (Assertion.bytes b o bs).holds m) :
    evalExpr E m (rfcDigitAt idx)
      = .ok (.int (if k < n ∧ cNumDigit bs k = true then 1 else 0)) := by
  apply evalAndThen_gen (P := k < n) (Q := cNumDigit bs k = true)
  · exact rfc_eval_inBounds hidxty hidx hn hk64 hn64
  · intro hkn
    have hcell : m.cell? b (o + k) = some (.byte (bs.get ⟨k, by omega⟩)) := hbytes k (by omega)
    have hbyte := rfc_eval_byteAt hdata hidxty hidx hk64 hcell
    have hdigit := rfc_eval_numberDigit hbyte
    have hget : bs.get? k = some (bs.get ⟨k, by omega⟩) :=
      (get?_eq_some_getElem (h := by omega)).mpr rfl
    have hiff : isDigitNat (bs.get ⟨k, by omega⟩).toNat ↔ cNumDigit bs k = true := by
      rw [cNumDigit, hget]
      exact (isDigitByte_true_iff _).symm
    rw [hdigit]
    by_cases h : cNumDigit bs k = true
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun hh => h (hiff.mp hh)), if_neg h]

private theorem evalBoundary_gen {bs : List UInt8} {b o n : Nat} {m : Mem} {E : Env}
    {idx : Expr} {k : Nat} {c0 : UInt8}
    (hdata : E "data" = some (.ptr b o)) (hidxty : idx.ty = .u64)
    (hidx : evalExpr E m idx = .ok (.int (k : Int))) (hk64 : k < 2 ^ 64)
    (hlen : bs.length = n) (hbytes : (Assertion.bytes b o bs).holds m)
    (hkn : k < n) (hget : bs.get? k = some c0) :
    evalExpr E m (scalarBoundaryAt idx) = .ok (.int (if isScalarByte c0 then 1 else 0)) := by
  have hcell : m.cell? b (o + k) = some (.byte c0) := by
    have h := hbytes k (by omega)
    have hgc : bs.get ⟨k, by omega⟩ = c0 := (get?_eq_some_getElem (h := by omega)).mp hget
    rwa [hgc] at h
  have hbyte := rfc_eval_byteAt hdata hidxty hidx hk64 hcell
  rw [scalarBoundaryAt, evalNeChain _ hbyte]
  have hiff := boundary_iff c0
  by_cases hc : isScalarByte c0 = true
  · rw [if_pos (hiff.mpr hc), if_pos hc]
  · rw [if_neg (fun hh => hc (hiff.mp hh)), if_neg hc]

/-! ### Condition values in the transcription's branches -/

private theorem evalCond_minus {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hs : s ≤ n) :
    evalCond (rfcEnvAt b o i n s d e) m
        (.andThen (rfcInBounds (.var "s" .u64)) (rfcByteIs (.var "s" .u64) 45))
      = .ok (decide (s < n ∧ bs.get? s = some 0x2D)) := by
  have hs64 : s < 2 ^ 64 := by omega
  apply evalCond_andThen_gen (P := s < n) (Q := bs.get? s = some 0x2D)
  · exact rfc_eval_inBounds rfl (rfc_eval_var (rfcEnvAt_s b o i n s d e))
      (rfcEnvAt_n b o i n s d e) hs64 hn64
  · intro hsn
    exact evalByteIs_gen (rfcEnvAt_data b o i n s d e) rfl
      (rfc_eval_var (rfcEnvAt_s b o i n s d e)) hs64 hlen hbytes hsn (by decide)

private theorem evalCond_digit_s {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hs : s ≤ n) :
    evalCond (rfcEnvAt b o i n s d e) m (rfcDigitAt (.var "s" .u64))
      = .ok (decide (s < n ∧ cNumDigit bs s = true)) := by
  have hs64 : s < 2 ^ 64 := by omega
  rw [evalCond_int (evalDigitAt_gen (rfcEnvAt_data b o i n s d e) rfl
    (rfc_eval_var (rfcEnvAt_s b o i n s d e)) hs64
    (rfcEnvAt_n b o i n s d e) hn64 hlen hbytes)]
  by_cases h : s < n ∧ cNumDigit bs s = true <;> simp [h]

private theorem evalCond_digit_e {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) :
    evalCond (rfcEnvAt b o i n s d e) m (rfcDigitAt (.var "e" .u64))
      = .ok (decide (e < n ∧ cNumDigit bs e = true)) := by
  have he64 : e < 2 ^ 64 := by omega
  rw [evalCond_int (evalDigitAt_gen (rfcEnvAt_data b o i n s d e) rfl
    (rfc_eval_var (rfcEnvAt_e b o i n s d e)) he64
    (rfcEnvAt_n b o i n s d e) hn64 hlen hbytes)]
  by_cases h : e < n ∧ cNumDigit bs e = true <;> simp [h]

private theorem evalCond_digit_e1 {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e + 1 ≤ n) :
    evalCond (rfcEnvAt b o i n s d e) m
        (rfcDigitAt (.arith .add (.var "e" .u64) (.const (.int 1) .u64) .u64))
      = .ok (decide (e + 1 < n ∧ cNumDigit bs (e + 1) = true)) := by
  have he64 : e + 1 < 2 ^ 64 := by omega
  have hadd := rfc_eval_add1 (E := rfcEnvAt b o i n s d e) (m := m) (x := "e")
    (rfcEnvAt_e b o i n s d e) (by omega : e + 1 < 2 ^ 64)
  rw [evalCond_int (evalDigitAt_gen (rfcEnvAt_data b o i n s d e) rfl hadd he64
    (rfcEnvAt_n b o i n s d e) hn64 hlen hbytes)]
  by_cases h : e + 1 < n ∧ cNumDigit bs (e + 1) = true <;> simp [h]

private theorem evalCond_dzero {b o i n s d e : Nat} {m : Mem} :
    evalCond (rfcEnvAt b o i n s d e) m
        (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64))
      = .ok (decide (d = 0)) := by
  have hve : evalExpr (rfcEnvAt b o i n s d e) m
      (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64))
      = .ok (.int (if d = 0 then 1 else 0)) := by
    cases d with
    | zero => simp [evalExpr, rfcEnvAt_d, Val.compare]
    | succ d' =>
        have hne : ¬ ((d' : Int) + 1 = 0) := by omega
        simp [evalExpr, rfcEnvAt_d, Val.compare, hne]
  unfold evalCond
  rw [hve]
  by_cases h : d = 0
  · rw [if_pos h]; simp [Val.truthy, h]
  · rw [if_neg h]; simp [Val.truthy, h]

private theorem evalCmp_gt {E : Env} {m : Mem} {a b : Expr} {x y : Int}
    (ha : evalExpr E m a = .ok (.int x)) (hb : evalExpr E m b = .ok (.int y))
    (hx : a.ty.interpret x = x) (hy : a.ty.interpret y = y) :
    evalExpr E m (.cmp .gt a b) = .ok (.int (if x > y then 1 else 0)) := by
  simp [evalExpr, ha, hb, Val.compare, hx, hy]

private theorem evalCond_lead {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64) (hd64 : d < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (hsn : s < n) :
    evalCond (rfcEnvAt b o i n s d e) m
        (.andThen (rfcByteIs (.var "s" .u64) 48)
          (.cmp .gt (.var "d" .u64)
            (.arith .add (.var "s" .u64) (.const (.int 1) .u64) .u64)))
      = .ok (decide (bs.get? s = some 0x30 ∧ s + 1 < d)) := by
  have hs64 : s < 2 ^ 64 := by omega
  have hadd := rfc_eval_add1 (E := rfcEnvAt b o i n s d e) (m := m) (x := "s")
    (rfcEnvAt_s b o i n s d e) (by omega : s + 1 < 2 ^ 64)
  have hgt : evalExpr (rfcEnvAt b o i n s d e) m
      (.cmp .gt (.var "d" .u64)
        (.arith .add (.var "s" .u64) (.const (.int 1) .u64) .u64))
      = .ok (.int (if s + 1 < d then 1 else 0)) := by
    have hd : evalExpr (rfcEnvAt b o i n s d e) m (.var "d" .u64) = .ok (.int (d : Int)) :=
      rfc_eval_var (rfcEnvAt_d b o i n s d e)
    have hdi : Ty.interpret .u64 (d : Int) = (d : Int) :=
      interpret_u64_of (Int.natCast_nonneg d) (by exact_mod_cast hd64)
    have hsi : Ty.interpret .u64 ((s + 1 : Nat) : Int) = ((s + 1 : Nat) : Int) :=
      interpret_u64_of (Int.natCast_nonneg _) (by omega)
    have hgt' := evalCmp_gt (E := rfcEnvAt b o i n s d e) (m := m) hd hadd hdi hsi
    rw [hgt']
    have hcast : ((s + 1 : Nat) : Int) = (s : Int) + 1 := by push_cast; rfl
    rw [hcast]
    by_cases h : s + 1 < d
    · have h' : (↑s : Int) + 1 < ↑d := by omega
      simp [h, h']
    · have h' : ¬ ((↑s : Int) + 1 < ↑d) := by omega
      simp [h, h']
  apply evalCond_andThen_gen (P := bs.get? s = some 0x30) (Q := s + 1 < d)
  · exact evalByteIs_gen (rfcEnvAt_data b o i n s d e) rfl
      (rfc_eval_var (rfcEnvAt_s b o i n s d e)) hs64 hlen hbytes hsn (by decide)
  · intro _
    exact hgt

private theorem evalCond_frac {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) :
    evalCond (rfcEnvAt b o i n s d e) m
        (.andThen (rfcInBounds (.var "e" .u64)) (rfcByteIs (.var "e" .u64) 46))
      = .ok (decide (e < n ∧ bs.get? e = some 0x2E)) := by
  have he64 : e < 2 ^ 64 := by omega
  apply evalCond_andThen_gen (P := e < n) (Q := bs.get? e = some 0x2E)
  · exact rfc_eval_inBounds rfl (rfc_eval_var (rfcEnvAt_e b o i n s d e))
      (rfcEnvAt_n b o i n s d e) he64 hn64
  · intro hen
    exact evalByteIs_gen (rfcEnvAt_data b o i n s d e) rfl
      (rfc_eval_var (rfcEnvAt_e b o i n s d e)) he64 hlen hbytes hen (by decide)

private theorem evalCond_exp {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) :
    evalCond (rfcEnvAt b o i n s d e) m
        (.andThen (rfcInBounds (.var "e" .u64))
          (.orElse (rfcByteIs (.var "e" .u64) 101) (rfcByteIs (.var "e" .u64) 69)))
      = .ok (decide (e < n ∧ (bs.get? e = some 0x65 ∨ bs.get? e = some 0x45))) := by
  have he64 : e < 2 ^ 64 := by omega
  apply evalCond_andThen_gen (P := e < n)
    (Q := bs.get? e = some 0x65 ∨ bs.get? e = some 0x45)
  · exact rfc_eval_inBounds rfl (rfc_eval_var (rfcEnvAt_e b o i n s d e))
      (rfcEnvAt_n b o i n s d e) he64 hn64
  · intro hen
    apply evalOrElse_gen (P := bs.get? e = some 0x65) (Q := bs.get? e = some 0x45)
    · exact evalByteIs_gen (rfcEnvAt_data b o i n s d e) rfl
        (rfc_eval_var (rfcEnvAt_e b o i n s d e)) he64 hlen hbytes hen (by decide)
    · intro _
      exact evalByteIs_gen (rfcEnvAt_data b o i n s d e) rfl
        (rfc_eval_var (rfcEnvAt_e b o i n s d e)) he64 hlen hbytes hen (by decide)

private theorem evalCond_sign {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) :
    evalCond (rfcEnvAt b o i n s d e) m
        (.andThen (rfcInBounds (.var "e" .u64))
          (.orElse (rfcByteIs (.var "e" .u64) 43) (rfcByteIs (.var "e" .u64) 45)))
      = .ok (decide (e < n ∧ (bs.get? e = some 0x2B ∨ bs.get? e = some 0x2D))) := by
  have he64 : e < 2 ^ 64 := by omega
  apply evalCond_andThen_gen (P := e < n)
    (Q := bs.get? e = some 0x2B ∨ bs.get? e = some 0x2D)
  · exact rfc_eval_inBounds rfl (rfc_eval_var (rfcEnvAt_e b o i n s d e))
      (rfcEnvAt_n b o i n s d e) he64 hn64
  · intro hen
    apply evalOrElse_gen (P := bs.get? e = some 0x2B) (Q := bs.get? e = some 0x2D)
    · exact evalByteIs_gen (rfcEnvAt_data b o i n s d e) rfl
        (rfc_eval_var (rfcEnvAt_e b o i n s d e)) he64 hlen hbytes hen (by decide)
    · intro _
      exact evalByteIs_gen (rfcEnvAt_data b o i n s d e) rfl
        (rfc_eval_var (rfcEnvAt_e b o i n s d e)) he64 hlen hbytes hen (by decide)

private theorem evalCond_boundary_some {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    {c0 : UInt8}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) (hget : bs.get? e = some c0) :
    evalCond (rfcEnvAt b o i n s d e) m
        (.andThen (rfcInBounds (.var "e" .u64)) (scalarBoundaryAt (.var "e" .u64)))
      = .ok (decide (e < n ∧ isScalarByte c0 = true)) := by
  have he64 : e < 2 ^ 64 := by omega
  apply evalCond_andThen_gen (P := e < n) (Q := isScalarByte c0 = true)
  · exact rfc_eval_inBounds rfl (rfc_eval_var (rfcEnvAt_e b o i n s d e))
      (rfcEnvAt_n b o i n s d e) he64 hn64
  · intro hen
    exact evalBoundary_gen (rfcEnvAt_data b o i n s d e) rfl
      (rfc_eval_var (rfcEnvAt_e b o i n s d e)) he64 hlen hbytes hen hget

private theorem evalCond_boundary_none {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64) (he : e ≤ n) (hget : bs.get? e = none) :
    evalCond (rfcEnvAt b o i n s d e) m
        (.andThen (rfcInBounds (.var "e" .u64)) (scalarBoundaryAt (.var "e" .u64)))
      = .ok false := by
  have hge : n ≤ e := by
    have h := get?_nil_iff_none.mp hget
    omega
  have he64 : e < 2 ^ 64 := by omega
  have hb : evalExpr (rfcEnvAt b o i n s d e) m (rfcInBounds (.var "e" .u64))
      = .ok (.int 0) := by
    rw [rfc_eval_inBounds rfl (rfc_eval_var (rfcEnvAt_e b o i n s d e))
      (rfcEnvAt_n b o i n s d e) he64 (by omega : n < 2 ^ 64)]
    simp [hge]
  rw [evalCond_int (eval_andThen_zero_left (rfcEnvAt b o i n s d e) m _ _ hb)]
  simp

/-! ### Stepping the scan/guard segments -/

private theorem Steps_one {s s' : State} (h : Step s (.step s')) : Steps s s' :=
  Steps.step h (Steps.refl s')

private theorem rfc_scan_block_steps {bs : List UInt8} {b o i n s d k : Nat} {m : Mem}
    {next : Stmt} {K : Cont}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64) (hn8 : n ≤ 8)
    (hbytes : (Assertion.bytes b o bs).holds m) (hk : k ≤ n)
    (hdigit : k < n ∧ cNumDigit bs k = true) :
    Steps ⟨rfcEnvAt b o i n s d k, m,
        .seq (.ite (rfcDigitAt (.var "e" .u64)) .skip rfcRetZero)
          (.seq (rfcScanAt (.var "e" .u64))
            (.seq (.ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) rfcRetZero .skip)
              (.assign (.local "e") (.var "d" .u64)))),
        .seq next K⟩
      ⟨rfcEnvAt b o i n s (k + (digitRun (bs.drop k)).1.length)
        (k + (digitRun (bs.drop k)).1.length), m, next, K⟩ := by
  have hk64 : k < 2 ^ 64 := by omega
  have hpos : 0 < (digitRun (bs.drop k)).1.length := by
    obtain ⟨c, hgetk, hdig⟩ := (cNumDigit_eq_true_iff bs k).mp hdigit.2
    have hdropk : bs.drop k = c :: bs.drop (k + 1) := by
      have h := List.drop_eq_getElem_cons (l := bs) (by omega : k < bs.length)
      rw [h]
      congr 1
      exact (get?_eq_some_getElem (h := by omega)).mp hgetk
    rw [hdropk, digitRun_cons_pos hdig]
    simp
  have hcond : evalCond (rfcEnvAt b o i n s d k) m (rfcDigitAt (.var "e" .u64))
      = .ok true := by
    rw [evalCond_digit_e hlen hn64 hbytes hk]
    simp [hdigit]
  have hres : numberResult (byteOf m b o) n k = k + (digitRun (bs.drop k)).1.length :=
    numberResult_eq_runEnd hlen hn8 hbytes hk
  have hpre : numberPre [.ptr b o, .int (n : Int), .int (k : Int)] m := by
    refine ⟨b, o, n, k, rfl, hdigit.1, hn64, ?_, ?_⟩
    · intro j hj
      exact ⟨(bs.get ⟨j, by omega⟩), hbytes j (by omega)⟩
    · have hcell := hbytes k (by omega)
      have hbo : byteOf m b o k = (bs.get ⟨k, by omega⟩).toNat := by
        simp [byteOf, hcell]
      rw [hbo]
      have hdig := (cNumDigit_eq_true_iff bs k).mp hdigit.2
      obtain ⟨c, hgetk, hdig'⟩ := hdig
      have hc : (bs.get ⟨k, by omega⟩) = c :=
        (get?_eq_some_getElem (h := by omega)).mp hgetk
      rw [hc]
      exact (isDigitByte_true_iff c).mp hdig'
  have hargs : evalExprs (rfcEnvAt b o i n s d k) m
      [.var "data" (.ptr .u8), .var "n" .u64, .var "e" .u64]
      = .ok [.ptr b o, .int (n : Int), .int (k : Int)] :=
    rfc_scan_args (rfcEnvAt_data b o i n s d k) (rfcEnvAt_n b o i n s d k)
      (rfc_eval_var (rfcEnvAt_e b o i n s d k))
  have hd0 : k + (digitRun (bs.drop k)).1.length ≠ 0 := by omega
  have hzero : evalCond
      (rfcEnvAt b o i n s (k + (digitRun (bs.drop k)).1.length) k) m
      (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) = .ok false := by
    rw [evalCond_dzero]
    exact congrArg Except.ok (decide_eq_false_iff_not.mpr hd0)
  refine Steps.step Step.seq ?_
  refine Steps.step (rfcStepIteT hcond) ?_
  refine Steps.step rfcStepSkip ?_
  refine Steps.step Step.seq ?_
  refine Steps.step (rfcScan_step hargs hpre) ?_
  rw [hres, rfcEnvAt_update_d]
  refine Steps.step Step.seq ?_
  refine Steps.step (rfcStepIteF hzero) ?_
  refine Steps.step rfcStepSkip ?_
  refine Steps.step ?_ (Steps.refl _)
  simpa only [rfcEnvAt_update_e] using
    (rfcStepAssign (E := rfcEnvAt b o i n s (k + (digitRun (bs.drop k)).1.length) k)
      (m := m) (x := "e") (e := (.var "d" .u64)) (b := next) (k := K)
      (v := (.int ((k + (digitRun (bs.drop k)).1.length : Nat) : Int)))
      (rfc_eval_var (rfcEnvAt_d b o i n s
        (k + (digitRun (bs.drop k)).1.length) k)))

private theorem absOpt_map_add (e e3 : Nat) (x : Option Nat) :
    absOpt (e + e3) x = absOpt e (x.map (fun k => e3 + k)) := by
  cases x with
  | none => rfl
  | some k => simp [absOpt]; omega

private theorem absOpt_guard_shift (l : List UInt8) (e e3 : Nat) :
    absOpt (e + e3) (cNumGuard (l.drop e3) 0) = absOpt e (cNumGuard l e3) := by
  have h0 : (l.drop e3).get? 0 = l.get? e3 := (get?_eq_drop_zero (x := l) (e := e3)).symm
  cases hb : l.get? e3 with
  | none =>
      have hg : (l.drop e3).get? 0 = none := by rw [h0]; exact hb
      rw [cNumGuard_some hg, cNumGuard_some hb]
      simp [absOpt]
  | some c =>
      have hg : (l.drop e3).get? 0 = some c := by rw [h0]; exact hb
      by_cases hc : isScalarByte c = true
      · rw [cNumGuard_none hg hc, cNumGuard_none hb hc]
        simp [absOpt]
      · have hcf : isScalarByte c = false := by simpa using hc
        rw [cNumGuard_some' hg hcf, cNumGuard_some' hb hcf]
        simp [absOpt]

/-- The boundary guard halts the body with the recognizer's guarded end. -/
private theorem rfc_guard_halts {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) :
    ∃ v : Nat, HaltsTo ⟨rfcEnvAt b o i n s d e, m, rfcB10, .stop⟩
        (.ret (.int (v : Int)) m) ∧
      v = absOpt e (cNumGuard (bs.drop e) 0) := by
  have h0 : (bs.drop e).get? 0 = bs.get? e := (get?_eq_drop_zero (x := bs) (e := e)).symm
  cases hb : bs.get? e with
  | none =>
      have hg : (bs.drop e).get? 0 = none := by rw [h0]; exact hb
      refine ⟨e, ?_, ?_⟩
      · have hfalse := evalCond_boundary_none (bs := bs) (b := b) (o := o) (i := i)
          (n := n) (s := s) (d := d) (e := e) (m := m) hlen hn64 he hb
        refine HaltsTo.step Step.seq ?_
        refine HaltsTo.step (rfcStepIteF hfalse) ?_
        refine HaltsTo.step rfcStepSkip ?_
        exact HaltsTo.ret (rfcStepRet (rfcEnvAt_e b o i n s d e))
      · rw [cNumGuard_some hg]
        simp [absOpt]
  | some c =>
      have hg : (bs.drop e).get? 0 = some c := by rw [h0]; exact hb
      have hen : e < n := by
        have := lt_of_get?_eq_some hb
        rwa [hlen] at this
      by_cases hc : isScalarByte c = true
      · have hguard : cNumGuard (bs.drop e) 0 = none := cNumGuard_none hg hc
        refine ⟨0, ?_, ?_⟩
        · have htrue : evalCond (rfcEnvAt b o i n s d e) m
              (.andThen (rfcInBounds (.var "e" .u64)) (scalarBoundaryAt (.var "e" .u64)))
              = .ok true := by
            rw [evalCond_boundary_some hlen hn64 hbytes he hb]
            simp [hen, hc]
          refine HaltsTo.step Step.seq ?_
          refine HaltsTo.step (rfcStepIteT htrue) ?_
          exact HaltsTo.ret (rfcStepRetZero (rest := rfcB11) (k := .stop)
            (ResumeRet.stop (rfcEnvAt b o i n s d e) m (.int 0)))
        · rw [hguard]; simp [absOpt]
      · have hguard : cNumGuard (bs.drop e) 0 = some 0 := cNumGuard_some' hg (by simpa using hc)
        refine ⟨e, ?_, ?_⟩
        · have hfalse : evalCond (rfcEnvAt b o i n s d e) m
              (.andThen (rfcInBounds (.var "e" .u64)) (scalarBoundaryAt (.var "e" .u64)))
              = .ok false := by
            rw [evalCond_boundary_some hlen hn64 hbytes he hb]
            simp [hen, hc]
          refine HaltsTo.step Step.seq ?_
          refine HaltsTo.step (rfcStepIteF hfalse) ?_
          refine HaltsTo.step rfcStepSkip ?_
          exact HaltsTo.ret (rfcStepRet (rfcEnvAt_e b o i n s d e))
        · rw [hguard]; simp [absOpt]

/-! ### Pure value shapes for the branches -/

private def cNumS (l : List UInt8) : Nat := if l.get? 0 = some 0x2D then 1 else 0

private theorem cNumRunEnd_ne_zero {u : List UInt8} {q : Nat}
    (hd : cNumDigit u q = true) : cNumRunEnd u q ≠ 0 := by
  obtain ⟨c, hget, hdig⟩ := (cNumDigit_eq_true_iff u q).mp hd
  have hlt := lt_of_get?_eq_some hget
  have hdrop : u.drop q = c :: u.drop (q + 1) := by
    have h := List.drop_eq_getElem_cons (l := u) hlt
    rw [h]
    congr 1
    exact (get?_eq_some_getElem (h := hlt)).mp hget
  unfold cNumRunEnd
  rw [hdrop, digitRun_cons_pos hdig, List.length_cons]
  omega

private theorem cNumEnd_unfold (l : List UInt8) :
    cNumEnd l =
      (if cNumDigit l (cNumS l) then
        (if l.get? (cNumS l) = some 0x30 ∧ cNumS l + 1 < cNumRunEnd l (cNumS l) then none
         else if cNumRunEnd l (cNumS l) = 0 then none
         else match cNumTail (l.drop (cNumRunEnd l (cNumS l))) with
           | some k => some (cNumRunEnd l (cNumS l) + k)
           | none => none)
       else none) := rfl

private theorem absOpt_cNumExp_skip {u : List UInt8} {e : Nat}
    (h : ¬ (u.get? 0 = some 0x65 ∨ u.get? 0 = some 0x45)) :
    absOpt e (cNumExp u) = absOpt e (cNumGuard u 0) := by
  unfold cNumExp
  rw [if_neg h]

private theorem absOpt_cNumExp_nodigit {u : List UInt8} {e : Nat}
    (h : u.get? 0 = some 0x65 ∨ u.get? 0 = some 0x45)
    (hd : cNumDigit u (cNumExpQ u) = false) :
    absOpt e (cNumExp u) = 0 := by
  unfold cNumExp
  rw [if_pos h, hd]
  rfl

private theorem absOpt_cNumExp_go {u : List UInt8} {e : Nat}
    (h : u.get? 0 = some 0x65 ∨ u.get? 0 = some 0x45)
    (hd : cNumDigit u (cNumExpQ u) = true)
    (hpos : cNumRunEnd u (cNumExpQ u) ≠ 0) :
    absOpt (e + cNumRunEnd u (cNumExpQ u))
        (cNumGuard (u.drop (cNumRunEnd u (cNumExpQ u))) 0)
      = absOpt e (cNumExp u) := by
  rw [absOpt_guard_shift]
  unfold cNumExp
  rw [if_pos h, if_pos hd]
  dsimp only
  rw [if_neg hpos]

private theorem absOpt_cNumTail_nodot {u : List UInt8} {e : Nat}
    (h : ¬ (u.get? 0 = some 0x2E)) :
    absOpt e (cNumTail u) = absOpt e (cNumExp u) := by
  unfold cNumTail
  rw [if_neg h]

private theorem absOpt_cNumTail_nodigit {u : List UInt8} {e : Nat}
    (h : u.get? 0 = some 0x2E) (hd : cNumDigit u 1 = false) :
    absOpt e (cNumTail u) = 0 := by
  unfold cNumTail
  rw [if_pos h, hd]
  rfl

private theorem absOpt_cNumTail_dot {u : List UInt8} {e : Nat}
    (h : u.get? 0 = some 0x2E) (hd : cNumDigit u 1 = true)
    (hpos : cNumRunEnd u 1 ≠ 0) :
    absOpt (e + cNumRunEnd u 1) (cNumExp (u.drop (cNumRunEnd u 1)))
      = absOpt e (cNumTail u) := by
  rw [absOpt_map_add]
  unfold cNumTail
  rw [if_pos h, if_pos hd]
  dsimp only
  rw [if_neg hpos]
  cases cNumExp (u.drop (cNumRunEnd u 1)) <;> rfl

private theorem absOpt_cNumEnd_nodigit {l : List UInt8} {e : Nat}
    (hd : cNumDigit l (cNumS l) = false) : absOpt e (cNumEnd l) = 0 := by
  rw [cNumEnd_unfold]
  have h : ¬ (cNumDigit l (cNumS l) = true) := by rw [hd]; decide
  rw [if_neg h]
  rfl

private theorem absOpt_cNumEnd_lead {l : List UInt8} {e : Nat}
    (hd : cNumDigit l (cNumS l) = true)
    (hlead : l.get? (cNumS l) = some 0x30 ∧ cNumS l + 1 < cNumRunEnd l (cNumS l)) :
    absOpt e (cNumEnd l) = 0 := by
  rw [cNumEnd_unfold]
  rw [if_pos hd]
  rw [if_pos hlead]
  rfl

private theorem absOpt_cNumEnd_digit {l : List UInt8} {e : Nat}
    (hd : cNumDigit l (cNumS l) = true)
    (hlead : ¬ (l.get? (cNumS l) = some 0x30 ∧ cNumS l + 1 < cNumRunEnd l (cNumS l)))
    (hpos : cNumRunEnd l (cNumS l) ≠ 0) :
    absOpt (e + cNumRunEnd l (cNumS l)) (cNumTail (l.drop (cNumRunEnd l (cNumS l))))
      = absOpt e (cNumEnd l) := by
  rw [absOpt_map_add]
  rw [cNumEnd_unfold]
  rw [if_pos hd]
  rw [if_neg hlead]
  rw [if_neg hpos]
  cases cNumTail (l.drop (cNumRunEnd l (cNumS l))) <;> rfl

/-! ### Body-statement abbreviations for the composed trace -/

private abbrev rfcExpIncExpr : Expr :=
  .arith .add (.var "e" .u64) (.const (.int 1) .u64) .u64

private abbrev rfcExpHeadCond : Expr :=
  .andThen (rfcInBounds (.var "e" .u64))
    (.orElse (rfcByteIs (.var "e" .u64) 101) (rfcByteIs (.var "e" .u64) 69))

private abbrev rfcExpSignCond : Expr :=
  .andThen (rfcInBounds (.var "e" .u64))
    (.orElse (rfcByteIs (.var "e" .u64) 43) (rfcByteIs (.var "e" .u64) 45))

private abbrev rfcExpSignIf : Stmt :=
  .ite rfcExpSignCond (.assign (.local "e") rfcExpIncExpr) .skip

private abbrev rfcExpDigitRest : Stmt :=
  .seq (.ite (rfcDigitAt (.var "e" .u64)) .skip rfcRetZero)
    (.seq (rfcScanAt (.var "e" .u64))
      (.seq (.ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) rfcRetZero .skip)
        (.assign (.local "e") (.var "d" .u64))))

private abbrev rfcExpAfterInc : Stmt :=
  .seq rfcExpSignIf rfcExpDigitRest

private abbrev rfcFracCond : Expr :=
  .andThen (rfcInBounds (.var "e" .u64)) (rfcByteIs (.var "e" .u64) 46)

/-! ### The minus and integer-prefix segment -/

private theorem rfc_minus_steps {bs : List UInt8} {b o i n : Nat} {m : Mem}
    (hlen : bs.length = n) (hi : i < n) (hn64 : n < 2 ^ 64)
    (hbytes : (Assertion.bytes b o bs).holds m) :
    Steps ⟨rfcEnvAt b o i n i 0 0, m, rfcMinusIf, .seq rfcB3 .stop⟩
      ⟨rfcEnvAt b o i n (i + cNumS (bs.drop i)) 0 0, m, rfcB3, .stop⟩ := by
  have hcond := evalCond_minus (bs := bs) (b := b) (o := o) (i := i) (n := n)
    (s := i) (d := 0) (e := 0) (m := m) hlen hn64 hbytes (by omega : i ≤ n)
  have hsplit : (bs.drop i).get? 0 = bs.get? i :=
    (get?_eq_drop_zero (x := bs) (e := i)).symm
  by_cases hm : bs.get? i = some 0x2D
  · have hcondT : evalCond (rfcEnvAt b o i n i 0 0) m
        (.andThen (rfcInBounds (.var "s" .u64)) (rfcByteIs (.var "s" .u64) 45)) = .ok true := by
      rw [hcond]
      exact congrArg Except.ok (decide_eq_true_iff.mpr ⟨hi, hm⟩)
    have hs0 : cNumS (bs.drop i) = 1 := by
      unfold cNumS
      rw [hsplit, if_pos hm]
    rw [hs0]
    have hi64 : i + 1 < 2 ^ 64 := by omega
    refine Steps.step (rfcStepIteT hcondT) ?_
    refine Steps.step (rfcStepAssign (E := rfcEnvAt b o i n i 0 0) (m := m)
      (x := "s") (e := .arith .add (.var "s" .u64) (.const (.int 1) .u64) .u64)
      (b := rfcB3) (k := .stop) (v := .int ((i + 1 : Nat) : Int))
      (rfc_eval_add1 (rfcEnvAt_s b o i n i 0 0) hi64)) ?_
    rw [rfcEnvAt_update_s]
    exact Steps.refl _
  · have hcondF : evalCond (rfcEnvAt b o i n i 0 0) m
        (.andThen (rfcInBounds (.var "s" .u64)) (rfcByteIs (.var "s" .u64) 45)) = .ok false := by
      rw [hcond]
      exact congrArg Except.ok (decide_eq_false_iff_not.mpr (by
        rintro ⟨-, hh⟩
        exact hm hh))
    have hs0 : cNumS (bs.drop i) = 0 := by
      unfold cNumS
      rw [hsplit, if_neg hm]
    rw [hs0, Nat.add_zero]
    refine Steps.step (rfcStepIteF hcondF) ?_
    refine Steps.step rfcStepSkip ?_
    exact Steps.refl _

/-! ### The exponent digit-run segment -/

private theorem rfc_exp_digit_halts {bs : List UInt8} {b o i n s d e0 q : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64) (hn8 : n ≤ 8)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hgo : (bs.drop e0).get? 0 = some 0x65 ∨ (bs.drop e0).get? 0 = some 0x45)
    (hq : cNumExpQ (bs.drop e0) = q) (heq : e0 + q ≤ n) :
    HaltsTo ⟨rfcEnvAt b o i n s d (e0 + q), m, rfcExpDigitRest, .seq rfcB10 .stop⟩
      (.ret (.int (absOpt e0 (cNumExp (bs.drop e0)) : Int)) m) := by
  by_cases hd : cNumDigit (bs.drop e0) q = true
  · have hdbs : cNumDigit bs (e0 + q) = true := by
      rw [← cNumDigit_drop]; exact hd
    obtain ⟨c, hgetq, hdigq⟩ := (cNumDigit_eq_true_iff (bs.drop e0) q).mp hd
    have hqlen : q < (bs.drop e0).length := lt_of_get?_eq_some hgetq
    have hklt : e0 + q < n := by
      rw [List.length_drop, hlen] at hqlen
      omega
    have hdigit : e0 + q < n ∧ cNumDigit bs (e0 + q) = true := ⟨hklt, hdbs⟩
    have hsteps := rfc_scan_block_steps (bs := bs) (b := b) (o := o) (i := i) (n := n)
      (s := s) (d := d) (k := e0 + q) (m := m) (next := rfcB10) (K := .stop)
      hlen hn64 hn8 hbytes (by omega) hdigit
    have hlenD : (digitRun (bs.drop (e0 + q))).1.length ≤ n - (e0 + q) := by
      have h1 := digitRun_len_le (bs.drop (e0 + q))
      rw [List.length_drop, hlen] at h1
      exact h1
    have hDle : (e0 + q) + (digitRun (bs.drop (e0 + q))).1.length ≤ n := by omega
    obtain ⟨v, hhalt, hv⟩ := rfc_guard_halts (bs := bs) (b := b) (o := o) (i := i) (n := n)
      (s := s) (d := (e0 + q) + (digitRun (bs.drop (e0 + q))).1.length)
      (e := (e0 + q) + (digitRun (bs.drop (e0 + q))).1.length) (m := m)
      hlen hn64 hbytes hDle
    have hD : (e0 + q) + (digitRun (bs.drop (e0 + q))).1.length
        = e0 + cNumRunEnd (bs.drop e0) q := by
      unfold cNumRunEnd
      rw [show (digitRun ((bs.drop e0).drop q)).1.length
          = (digitRun (bs.drop (e0 + q))).1.length from by rw [List.drop_drop]]
      omega
    have hdropD : bs.drop ((e0 + q) + (digitRun (bs.drop (e0 + q))).1.length)
        = (bs.drop e0).drop (cNumRunEnd (bs.drop e0) q) := by
      rw [hD, List.drop_drop]
    have hval : v = absOpt e0 (cNumExp (bs.drop e0)) := by
      rw [hv, hdropD, hD]
      have hgo' := absOpt_cNumExp_go (u := bs.drop e0) (e := e0) hgo
        (by rw [hq]; exact hd) (by
          intro hz
          exact cNumRunEnd_ne_zero (u := bs.drop e0) (by rw [hq]; exact hd) hz)
      simpa [hq] using hgo'
    simpa [hval] using Steps.sound hsteps hhalt
  · have hdbs : cNumDigit bs (e0 + q) = false := by
      rw [← cNumDigit_drop]
      exact Bool.eq_false_iff.mpr hd
    have hnot : ¬ ((e0 + q) < n ∧ cNumDigit bs (e0 + q) = true) := by
      rintro ⟨-, htrue⟩
      rw [hdbs] at htrue
      exact Bool.noConfusion htrue
    have hcondF : evalCond (rfcEnvAt b o i n s d (e0 + q)) m
        (rfcDigitAt (.var "e" .u64)) = .ok false := by
      rw [evalCond_digit_e hlen hn64 hbytes heq]
      exact congrArg Except.ok (decide_eq_false_iff_not.mpr hnot)
    have hz : absOpt e0 (cNumExp (bs.drop e0)) = 0 :=
      absOpt_cNumExp_nodigit hgo (by rw [hq]; exact Bool.eq_false_iff.mpr hd)
    have hsteps : Steps ⟨rfcEnvAt b o i n s d (e0 + q), m, rfcExpDigitRest,
        .seq rfcB10 .stop⟩
        ⟨rfcEnvAt b o i n s d (e0 + q), m, rfcRetZero,
          .seq (.seq (rfcScanAt (.var "e" .u64))
            (.seq (.ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) rfcRetZero .skip)
              (.assign (.local "e") (.var "d" .u64)))) (.seq rfcB10 .stop)⟩ := by
      refine Steps.step Step.seq ?_
      exact Steps.step (rfcStepIteF hcondF) (Steps.refl _)
    have hk : ResumeRet (rfcEnvAt b o i n s d (e0 + q)) m
        (.seq rfcB10 .stop) (.int 0) (.ret (.int 0) m) :=
      ResumeRet.seq (b := rfcB10) (ResumeRet.stop _ _ _)
    have hhalt : HaltsTo ⟨rfcEnvAt b o i n s d (e0 + q), m, rfcRetZero,
        .seq (.seq (rfcScanAt (.var "e" .u64))
            (.seq (.ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) rfcRetZero .skip)
              (.assign (.local "e") (.var "d" .u64)))) (.seq rfcB10 .stop)⟩
        (.ret (.int 0) m) :=
      HaltsTo.ret (rfcStepRetZero
        (rest := .seq (rfcScanAt (.var "e" .u64))
            (.seq (.ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) rfcRetZero .skip)
              (.assign (.local "e") (.var "d" .u64))))
        (k := .seq rfcB10 .stop) hk)
    simpa [hz] using Steps.sound hsteps hhalt

/-! ### The exponent branch -/

private theorem rfc_exp_halts {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64) (hn8 : n ≤ 8)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) :
    HaltsTo ⟨rfcEnvAt b o i n s d e, m, rfcExpBranch, .seq rfcB10 .stop⟩
      (.ret (.int (absOpt e (cNumExp (bs.drop e)) : Int)) m) := by
  have hcond := evalCond_exp (bs := bs) (b := b) (o := o) (i := i) (n := n)
    (s := s) (d := d) (e := e) (m := m) hlen hn64 hbytes he
  by_cases hgo : e < n ∧ (bs.get? e = some 0x65 ∨ bs.get? e = some 0x45)
  · have hgo_u : (bs.drop e).get? 0 = some 0x65 ∨ (bs.drop e).get? 0 = some 0x45 := by
      rcases hgo.2 with h | h
      · left; rwa [get?_eq_drop_zero] at h
      · right; rwa [get?_eq_drop_zero] at h
    have hqeq : cNumExpQ (bs.drop e) =
        if (e + 1 < n ∧ (bs.get? (e + 1) = some 0x2B ∨ bs.get? (e + 1) = some 0x2D))
          then 2 else 1 := by
      unfold cNumExpQ
      rw [get?_drop]
      by_cases hs : e + 1 < n ∧ (bs.get? (e + 1) = some 0x2B ∨ bs.get? (e + 1) = some 0x2D)
      · rw [if_pos hs.2, if_pos hs]
      · have hns : ¬ (bs.get? (e + 1) = some 0x2B ∨ bs.get? (e + 1) = some 0x2D) := by
          intro hh
          exact hs ⟨by
            have hlt : e + 1 < bs.length := by
              rcases hh with h' | h'
              · exact lt_of_get?_eq_some h'
              · exact lt_of_get?_eq_some h'
            rwa [hlen] at hlt, hh⟩
        rw [if_neg hns, if_neg hs]
    have hhead : evalCond (rfcEnvAt b o i n s d e) m rfcExpHeadCond = .ok true := by
      rw [hcond]
      exact congrArg Except.ok (decide_eq_true_iff.mpr hgo)
    by_cases hs : e + 1 < n ∧ (bs.get? (e + 1) = some 0x2B ∨ bs.get? (e + 1) = some 0x2D)
    · have hq : cNumExpQ (bs.drop e) = 2 := by rw [hqeq]; simp [hs]
      have hsigncond : evalCond (rfcEnvAt b o i n s d (e + 1)) m rfcExpSignCond = .ok true := by
        rw [evalCond_sign hlen hn64 hbytes (by omega)]
        exact congrArg Except.ok (decide_eq_true_iff.mpr hs)
      have he1 : e + 1 < 2 ^ 64 := by omega
      have he2 : (e + 1) + 1 < 2 ^ 64 := by omega
      have hsteps : Steps ⟨rfcEnvAt b o i n s d e, m, rfcExpBranch, .seq rfcB10 .stop⟩
          ⟨rfcEnvAt b o i n s d (e + 2), m, rfcExpDigitRest, .seq rfcB10 .stop⟩ := by
        refine Steps.step (rfcStepIteT hhead) ?_
        refine Steps.step Step.seq ?_
        refine Steps.step (rfcStepAssign (E := rfcEnvAt b o i n s d e) (m := m)
          (x := "e") (e := rfcExpIncExpr) (b := rfcExpAfterInc) (k := .seq rfcB10 .stop)
          (v := .int ((e + 1 : Nat) : Int))
          (rfc_eval_add1 (rfcEnvAt_e b o i n s d e) he1)) ?_
        rw [rfcEnvAt_update_e]
        refine Steps.step Step.seq ?_
        refine Steps.step (rfcStepIteT hsigncond) ?_
        refine Steps.step (rfcStepAssign (E := rfcEnvAt b o i n s d (e + 1)) (m := m)
          (x := "e") (e := rfcExpIncExpr) (b := rfcExpDigitRest) (k := .seq rfcB10 .stop)
          (v := .int (((e + 1) + 1 : Nat) : Int))
          (rfc_eval_add1 (rfcEnvAt_e b o i n s d (e + 1)) he2)) ?_
        rw [rfcEnvAt_update_e]
        rw [show (e + 1) + 1 = e + 2 from by omega]
        exact Steps.refl _
      exact Steps.sound hsteps
        (rfc_exp_digit_halts (bs := bs) (b := b) (o := o) (i := i) (n := n)
          (s := s) (d := d) (e0 := e) (q := 2) hlen hn64 hn8 hbytes hgo_u hq
          (by omega))
    · have hq : cNumExpQ (bs.drop e) = 1 := by rw [hqeq]; simp [hs]
      have hsigncond : evalCond (rfcEnvAt b o i n s d (e + 1)) m rfcExpSignCond = .ok false := by
        rw [evalCond_sign hlen hn64 hbytes (by omega)]
        exact congrArg Except.ok (decide_eq_false_iff_not.mpr hs)
      have he1 : e + 1 < 2 ^ 64 := by omega
      have hsteps : Steps ⟨rfcEnvAt b o i n s d e, m, rfcExpBranch, .seq rfcB10 .stop⟩
          ⟨rfcEnvAt b o i n s d (e + 1), m, rfcExpDigitRest, .seq rfcB10 .stop⟩ := by
        refine Steps.step (rfcStepIteT hhead) ?_
        refine Steps.step Step.seq ?_
        refine Steps.step (rfcStepAssign (E := rfcEnvAt b o i n s d e) (m := m)
          (x := "e") (e := rfcExpIncExpr) (b := rfcExpAfterInc) (k := .seq rfcB10 .stop)
          (v := .int ((e + 1 : Nat) : Int))
          (rfc_eval_add1 (rfcEnvAt_e b o i n s d e) he1)) ?_
        rw [rfcEnvAt_update_e]
        refine Steps.step Step.seq ?_
        refine Steps.step (rfcStepIteF hsigncond) ?_
        refine Steps.step rfcStepSkip ?_
        exact Steps.refl _
      exact Steps.sound hsteps
        (rfc_exp_digit_halts (bs := bs) (b := b) (o := o) (i := i) (n := n)
          (s := s) (d := d) (e0 := e) (q := 1) hlen hn64 hn8 hbytes hgo_u hq
          (by omega))
  · have hskip : ¬ ((bs.drop e).get? 0 = some 0x65 ∨ (bs.drop e).get? 0 = some 0x45) := by
      rintro (h | h)
      · have hbs : bs.get? e = some 0x65 := by
          rw [get?_eq_drop_zero]; exact h
        exact hgo ⟨by
          have := lt_of_get?_eq_some hbs
          rwa [hlen] at this, Or.inl hbs⟩
      · have hbs : bs.get? e = some 0x45 := by
          rw [get?_eq_drop_zero]; exact h
        exact hgo ⟨by
          have := lt_of_get?_eq_some hbs
          rwa [hlen] at this, Or.inr hbs⟩
    have hcondF : evalCond (rfcEnvAt b o i n s d e) m rfcExpHeadCond = .ok false := by
      rw [hcond]
      exact congrArg Except.ok (decide_eq_false_iff_not.mpr hgo)
    have hsteps : Steps ⟨rfcEnvAt b o i n s d e, m, rfcExpBranch, .seq rfcB10 .stop⟩
        ⟨rfcEnvAt b o i n s d e, m, rfcB10, .stop⟩ := by
      refine Steps.step (rfcStepIteF hcondF) ?_
      refine Steps.step rfcStepSkip ?_
      exact Steps.refl _
    obtain ⟨v, hhalt, hv⟩ := rfc_guard_halts (bs := bs) (b := b) (o := o) (i := i)
      (n := n) (s := s) (d := d) (e := e) (m := m) hlen hn64 hbytes he
    have hval : v = absOpt e (cNumExp (bs.drop e)) := by
      rw [hv]
      exact (absOpt_cNumExp_skip hskip).symm
    simpa [hval] using Steps.sound hsteps hhalt

/-! ### The fraction branch -/

private theorem rfc_frac_halts {bs : List UInt8} {b o i n s d e : Nat} {m : Mem}
    (hlen : bs.length = n) (hn64 : n < 2 ^ 64) (hn8 : n ≤ 8)
    (hbytes : (Assertion.bytes b o bs).holds m) (he : e ≤ n) :
    HaltsTo ⟨rfcEnvAt b o i n s d e, m, rfcFracBranch, .seq rfcB9 .stop⟩
      (.ret (.int (absOpt e (cNumTail (bs.drop e)) : Int)) m) := by
  have hcond := evalCond_frac (bs := bs) (b := b) (o := o) (i := i) (n := n)
    (s := s) (d := d) (e := e) (m := m) hlen hn64 hbytes he
  by_cases hdot : e < n ∧ bs.get? e = some 0x2E
  · have hdot_u : (bs.drop e).get? 0 = some 0x2E := by
      have h := hdot.2
      rwa [get?_eq_drop_zero] at h
    have hcondT : evalCond (rfcEnvAt b o i n s d e) m rfcFracCond = .ok true := by
      rw [hcond]
      exact congrArg Except.ok (decide_eq_true_iff.mpr hdot)
    have he1 : e + 1 ≤ n := by omega
    have hdig := evalCond_digit_e1 (bs := bs) (b := b) (o := o) (i := i) (n := n)
      (s := s) (d := d) (e := e) (m := m) hlen hn64 hbytes he1
    by_cases hd : cNumDigit (bs.drop e) 1 = true
    · have hdbs : cNumDigit bs (e + 1) = true := by
        rw [← cNumDigit_drop]; exact hd
      obtain ⟨c, hgetq, hdigq⟩ := (cNumDigit_eq_true_iff (bs.drop e) 1).mp hd
      have hgetq' : bs.get? (e + 1) = some c := by
        rw [← get?_drop]; exact hgetq
      have hqlen : 1 < (bs.drop e).length := lt_of_get?_eq_some hgetq
      have hklt : e + 1 < n := by
        rw [List.length_drop, hlen] at hqlen
        omega
      have hdigitcond : evalCond (rfcEnvAt b o i n s d e) m
          (rfcDigitAt rfcExpIncExpr) = .ok true := by
        rw [hdig]
        exact congrArg Except.ok (decide_eq_true_iff.mpr ⟨hklt, hdbs⟩)
      have hpre : numberPre [.ptr b o, .int (n : Int), .int ((e + 1) : Int)] m := by
        refine ⟨b, o, n, e + 1, rfl, hklt, hn64, ?_, ?_⟩
        · intro j hj
          exact ⟨(bs.get ⟨j, by omega⟩), hbytes j (by omega)⟩
        · have hcell := hbytes (e + 1) (by omega)
          have hbo : byteOf m b o (e + 1) = (bs.get ⟨e + 1, by omega⟩).toNat := by
            simp [byteOf, hcell]
          rw [hbo]
          have hc : (bs.get ⟨e + 1, by omega⟩) = c :=
            (get?_eq_some_getElem (h := by omega)).mp hgetq'
          rw [hc]
          exact (isDigitByte_true_iff c).mp hdigq
      have hargs : evalExprs (rfcEnvAt b o i n s d e) m
          [.var "data" (.ptr .u8), .var "n" .u64, rfcExpIncExpr]
          = .ok [.ptr b o, .int (n : Int), .int ((e + 1) : Int)] :=
        rfc_scan_args (rfcEnvAt_data b o i n s d e) (rfcEnvAt_n b o i n s d e)
          (rfc_eval_add1 (rfcEnvAt_e b o i n s d e) (by omega))
      have hres : numberResult (byteOf m b o) n (e + 1)
          = (e + 1) + (digitRun (bs.drop (e + 1))).1.length :=
        numberResult_eq_runEnd hlen hn8 hbytes (by omega)
      have hD : (e + 1) + (digitRun (bs.drop (e + 1))).1.length
          = e + cNumRunEnd (bs.drop e) 1 := by
        unfold cNumRunEnd
        rw [show (digitRun ((bs.drop e).drop 1)).1.length
            = (digitRun (bs.drop (e + 1))).1.length from by rw [List.drop_drop]]
        omega
      have hdval : (e + 1) + (digitRun (bs.drop (e + 1))).1.length ≠ 0 := by
        intro hz
        have he1pos : cNumRunEnd (bs.drop e) 1 ≠ 0 := cNumRunEnd_ne_zero hd
        apply he1pos
        unfold cNumRunEnd
        rw [show (digitRun ((bs.drop e).drop 1)).1.length
            = (digitRun (bs.drop (e + 1))).1.length from by rw [List.drop_drop]]
        omega
      have hdzero : evalCond
          (rfcEnvAt b o i n s ((e + 1) + (digitRun (bs.drop (e + 1))).1.length) e) m
          (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) = .ok false := by
        rw [evalCond_dzero]
        exact congrArg Except.ok (decide_eq_false_iff_not.mpr hdval)
      have hsteps : Steps ⟨rfcEnvAt b o i n s d e, m, rfcFracBranch, .seq rfcB9 .stop⟩
          ⟨rfcEnvAt b o i n s ((e + 1) + (digitRun (bs.drop (e + 1))).1.length)
              ((e + 1) + (digitRun (bs.drop (e + 1))).1.length), m,
            rfcB9, .stop⟩ := by
        refine Steps.step (rfcStepIteT hcondT) ?_
        refine Steps.step Step.seq ?_
        refine Steps.step (rfcStepIteT hdigitcond) ?_
        refine Steps.step rfcStepSkip ?_
        refine Steps.step Step.seq ?_
        refine Steps.step (rfcScan_step (E := rfcEnvAt b o i n s d e) (m := m)
          (rest := .seq (.ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64))
              rfcRetZero .skip) (.assign (.local "e") (.var "d" .u64)))
          (k := .seq rfcB9 .stop) hargs hpre) ?_
        rw [hres, rfcEnvAt_update_d]
        refine Steps.step Step.seq ?_
        refine Steps.step (rfcStepIteF hdzero) ?_
        refine Steps.step rfcStepSkip ?_
        refine Steps.step (rfcStepAssign
          (E := rfcEnvAt b o i n s ((e + 1) + (digitRun (bs.drop (e + 1))).1.length) e)
          (m := m) (x := "e") (e := .var "d" .u64) (b := rfcB9) (k := .stop)
          (v := .int (((e + 1) + (digitRun (bs.drop (e + 1))).1.length : Nat) : Int))
          (rfc_eval_var (rfcEnvAt_d b o i n s
            ((e + 1) + (digitRun (bs.drop (e + 1))).1.length) e))) ?_
        rw [rfcEnvAt_update_e]
        exact Steps.refl _
      have hdropD : bs.drop ((e + 1) + (digitRun (bs.drop (e + 1))).1.length)
          = (bs.drop e).drop (cNumRunEnd (bs.drop e) 1) := by
        rw [hD, List.drop_drop]
      have hval : absOpt ((e + 1) + (digitRun (bs.drop (e + 1))).1.length)
          (cNumExp (bs.drop ((e + 1) + (digitRun (bs.drop (e + 1))).1.length)))
          = absOpt e (cNumTail (bs.drop e)) := by
        rw [hdropD, hD]
        exact absOpt_cNumTail_dot hdot_u hd (cNumRunEnd_ne_zero hd)
      have hexp := rfc_exp_halts (bs := bs) (b := b) (o := o) (i := i) (n := n)
        (s := s) (d := ((e + 1) + (digitRun (bs.drop (e + 1))).1.length))
        (e := (e + 1) + (digitRun (bs.drop (e + 1))).1.length) (m := m)
        hlen hn64 hn8 hbytes (by
          have h1 := digitRun_len_le (bs.drop (e + 1))
          rw [List.length_drop, hlen] at h1
          omega)
      have hsteps2 : Steps
          ⟨rfcEnvAt b o i n s ((e + 1) + (digitRun (bs.drop (e + 1))).1.length)
              ((e + 1) + (digitRun (bs.drop (e + 1))).1.length), m, rfcB9, .stop⟩
          ⟨rfcEnvAt b o i n s ((e + 1) + (digitRun (bs.drop (e + 1))).1.length)
              ((e + 1) + (digitRun (bs.drop (e + 1))).1.length), m,
            rfcExpBranch, .seq rfcB10 .stop⟩ := by
        exact Steps_one Step.seq
      have hhalts := Steps.sound hsteps (Steps.sound hsteps2 hexp)
      simpa [hval] using hhalts
    · have hdbs : cNumDigit bs (e + 1) = false := by
        rw [← cNumDigit_drop]
        exact Bool.eq_false_iff.mpr hd
      have hnot : ¬ ((e + 1) < n ∧ cNumDigit bs (e + 1) = true) := by
        rintro ⟨-, htrue⟩
        rw [hdbs] at htrue
        exact Bool.noConfusion htrue
      have hdigitcond : evalCond (rfcEnvAt b o i n s d e) m
          (rfcDigitAt rfcExpIncExpr) = .ok false := by
        rw [hdig]
        exact congrArg Except.ok (decide_eq_false_iff_not.mpr hnot)
      have hz : absOpt e (cNumTail (bs.drop e)) = 0 :=
        absOpt_cNumTail_nodigit hdot_u (Bool.eq_false_iff.mpr hd)
      have hsteps : Steps ⟨rfcEnvAt b o i n s d e, m, rfcFracBranch, .seq rfcB9 .stop⟩
          ⟨rfcEnvAt b o i n s d e, m, rfcRetZero,
            .seq (.seq (rfcScanAt rfcExpIncExpr)
              (.seq (.ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) rfcRetZero .skip)
                (.assign (.local "e") (.var "d" .u64)))) (.seq rfcB9 .stop)⟩ := by
        refine Steps.step (rfcStepIteT hcondT) ?_
        refine Steps.step Step.seq ?_
        exact Steps.step (rfcStepIteF hdigitcond) (Steps.refl _)
      have hk : ResumeRet (rfcEnvAt b o i n s d e) m
          (.seq rfcB9 .stop) (.int 0) (.ret (.int 0) m) :=
        ResumeRet.seq (b := rfcB9) (ResumeRet.stop _ _ _)
      have hhalt : HaltsTo ⟨rfcEnvAt b o i n s d e, m, rfcRetZero,
          .seq (.seq (rfcScanAt rfcExpIncExpr)
              (.seq (.ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) rfcRetZero .skip)
                (.assign (.local "e") (.var "d" .u64)))) (.seq rfcB9 .stop)⟩
          (.ret (.int 0) m) :=
        HaltsTo.ret (rfcStepRetZero
          (rest := .seq (rfcScanAt rfcExpIncExpr)
              (.seq (.ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) rfcRetZero .skip)
                (.assign (.local "e") (.var "d" .u64))))
          (k := .seq rfcB9 .stop) hk)
      simpa [hz] using Steps.sound hsteps hhalt
  · have hnodot : ¬ ((bs.drop e).get? 0 = some 0x2E) := by
      intro h
      have hbs : bs.get? e = some 0x2E := by
        rw [get?_eq_drop_zero]; exact h
      exact hdot ⟨by
        have := lt_of_get?_eq_some hbs
        rwa [hlen] at this, hbs⟩
    have hcondF : evalCond (rfcEnvAt b o i n s d e) m rfcFracCond = .ok false := by
      rw [hcond]
      exact congrArg Except.ok (decide_eq_false_iff_not.mpr hdot)
    have hsteps : Steps ⟨rfcEnvAt b o i n s d e, m, rfcFracBranch, .seq rfcB9 .stop⟩
        ⟨rfcEnvAt b o i n s d e, m, rfcExpBranch, .seq rfcB10 .stop⟩ := by
      refine Steps.step (rfcStepIteF hcondF) ?_
      refine Steps.step rfcStepSkip ?_
      exact Steps.step Step.seq (Steps.refl _)
    have hval : absOpt e (cNumTail (bs.drop e)) = absOpt e (cNumExp (bs.drop e)) :=
      absOpt_cNumTail_nodot hnodot
    simpa [hval] using Steps.sound hsteps
      (rfc_exp_halts (bs := bs) (b := b) (o := o) (i := i) (n := n)
        (s := s) (d := d) (e := e) (m := m) hlen hn64 hn8 hbytes he)

/-! ### The integer prefix and the whole tail -/

private theorem rfc_int_halts {bs : List UInt8} {b o i n : Nat} {m : Mem}
    (hlen : bs.length = n) (hi : i < n) (hn64 : n < 2 ^ 64) (hn8 : n ≤ 8)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hstart : bs.get? i = some 0x2D ∨ ∃ d : UInt8, bs.get? i = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57) :
    HaltsTo ⟨rfcEnvAt b o i n i 0 0, m, rfcB2, .stop⟩
      (.ret (.int (absOpt i (cNumEnd (bs.drop i)) : Int)) m) := by
  generalize hl : bs.drop i = l
  generalize hs0 : cNumS l = s0
  have hs0le : s0 ≤ 1 := by
    rw [← hs0]; unfold cNumS; split <;> omega
  have hcd : cNumDigit l s0 = cNumDigit bs (i + s0) := by
    rw [← hl]; exact cNumDigit_drop bs i s0
  have hminus : Steps ⟨rfcEnvAt b o i n i 0 0, m, rfcMinusIf, .seq rfcB3 .stop⟩
      ⟨rfcEnvAt b o i n (i + s0) 0 0, m, rfcB3, .stop⟩ := by
    have h0 := rfc_minus_steps (bs := bs) (b := b) (o := o) (i := i) (n := n) (m := m)
      hlen hi hn64 hbytes
    rw [hl, hs0] at h0
    exact h0
  have hstart' : Steps ⟨rfcEnvAt b o i n i 0 0, m, rfcB2, .stop⟩
      ⟨rfcEnvAt b o i n (i + s0) 0 0, m, rfcB3, .stop⟩ :=
    Steps.step Step.seq hminus
  have hdig := evalCond_digit_s (bs := bs) (b := b) (o := o) (i := i) (n := n)
    (s := i + s0) (d := 0) (e := 0) (m := m) hlen hn64 hbytes (by omega)
  by_cases hd : cNumDigit l s0 = true
  · have hdbs : cNumDigit bs (i + s0) = true := by rw [← hcd]; exact hd
    have hs0lt : s0 < l.length := by
      obtain ⟨c, hgc, _⟩ := (cNumDigit_eq_true_iff l s0).mp hd
      exact lt_of_get?_eq_some hgc
    have hklt : i + s0 < n := by
      rw [← hl, List.length_drop, hlen] at hs0lt
      omega
    have hcondT : evalCond (rfcEnvAt b o i n (i + s0) 0 0) m
        (rfcDigitAt (.var "s" .u64)) = .ok true := by
      rw [hdig]
      exact congrArg Except.ok (decide_eq_true_iff.mpr ⟨hklt, hdbs⟩)
    have hsteps1 : Steps ⟨rfcEnvAt b o i n (i + s0) 0 0, m, rfcB3, .stop⟩
        ⟨rfcEnvAt b o i n (i + s0) 0 0, m, rfcB4, .stop⟩ := by
      refine Steps.step Step.seq ?_
      refine Steps.step (rfcStepIteT hcondT) ?_
      refine Steps.step rfcStepSkip ?_
      exact Steps.refl _
    have hpre : numberPre [.ptr b o, .int (n : Int), .int ((i + s0) : Int)] m := by
      refine ⟨b, o, n, i + s0, rfl, hklt, hn64, ?_, ?_⟩
      · intro j hj
        exact ⟨(bs.get ⟨j, by omega⟩), hbytes j (by omega)⟩
      · have hcell := hbytes (i + s0) (by omega)
        have hbo : byteOf m b o (i + s0) = (bs.get ⟨i + s0, by omega⟩).toNat := by
          simp [byteOf, hcell]
        rw [hbo]
        obtain ⟨c, hgetk, hdig'⟩ := (cNumDigit_eq_true_iff bs (i + s0)).mp hdbs
        have hc : (bs.get ⟨i + s0, by omega⟩) = c :=
          (get?_eq_some_getElem (h := by omega)).mp hgetk
        rw [hc]
        exact (isDigitByte_true_iff c).mp hdig'
    have hargs : evalExprs (rfcEnvAt b o i n (i + s0) 0 0) m
        [.var "data" (.ptr .u8), .var "n" .u64, .var "s" .u64]
        = .ok [.ptr b o, .int (n : Int), .int ((i + s0) : Int)] :=
      rfc_scan_args (rfcEnvAt_data b o i n (i + s0) 0 0) (rfcEnvAt_n b o i n (i + s0) 0 0)
        (rfc_eval_var (rfcEnvAt_s b o i n (i + s0) 0 0))
    have hres : numberResult (byteOf m b o) n (i + s0)
        = (i + s0) + (digitRun (bs.drop (i + s0))).1.length :=
      numberResult_eq_runEnd hlen hn8 hbytes (by omega)
    have hleneq : (digitRun (bs.drop (i + s0))).1.length
        = (digitRun (l.drop s0)).1.length := by
      rw [← hl, List.drop_drop]
    have hdval : (i + s0) + (digitRun (bs.drop (i + s0))).1.length ≠ 0 := by
      intro hzz
      have he1pos : cNumRunEnd l s0 ≠ 0 := cNumRunEnd_ne_zero hd
      apply he1pos
      unfold cNumRunEnd
      rw [← hleneq]
      omega
    have hsteps2 : Steps ⟨rfcEnvAt b o i n (i + s0) 0 0, m, rfcB4, .stop⟩
        ⟨rfcEnvAt b o i n (i + s0) ((i + s0) + (digitRun (bs.drop (i + s0))).1.length) 0,
          m, rfcB5, .stop⟩ := by
      refine Steps.step Step.seq ?_
      refine Steps.step (rfcScan_step (E := rfcEnvAt b o i n (i + s0) 0 0) (m := m)
        (rest := rfcB5) (k := .stop) hargs hpre) ?_
      rw [hres, rfcEnvAt_update_d]
      exact Steps.refl _
    have hdzero : evalCond
        (rfcEnvAt b o i n (i + s0) ((i + s0) + (digitRun (bs.drop (i + s0))).1.length) 0) m
        (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) = .ok false := by
      rw [evalCond_dzero]
      exact congrArg Except.ok (decide_eq_false_iff_not.mpr hdval)
    have hd64 : (i + s0) + (digitRun (bs.drop (i + s0))).1.length < 2 ^ 64 := by
      have h1 := digitRun_len_le (bs.drop (i + s0))
      rw [List.length_drop, hlen] at h1
      omega
    have hlead := evalCond_lead (bs := bs) (b := b) (o := o) (i := i) (n := n)
      (s := i + s0) (d := (i + s0) + (digitRun (bs.drop (i + s0))).1.length) (e := 0)
      (m := m) hlen hn64 hd64 hbytes hklt
    have hgeteq : bs.get? (i + s0) = l.get? s0 := by
      rw [← hl, get?_drop]
    have hclean : (((i + s0) + 1 < (i + s0) + (digitRun (bs.drop (i + s0))).1.length)
        ↔ (s0 + 1 < cNumRunEnd l s0)) := by
      unfold cNumRunEnd
      rw [← hleneq]
      omega
    by_cases hleadc : l.get? s0 = some 0x30 ∧ s0 + 1 < cNumRunEnd l s0
    · have hP : bs.get? (i + s0) = some 0x30 ∧
          (i + s0) + 1 < (i + s0) + (digitRun (bs.drop (i + s0))).1.length := by
        constructor
        · rw [hgeteq]; exact hleadc.1
        · rw [hclean]; exact hleadc.2
      have hconde : evalCond
          (rfcEnvAt b o i n (i + s0) ((i + s0) + (digitRun (bs.drop (i + s0))).1.length) 0) m
          (.andThen (rfcByteIs (.var "s" .u64) 48)
            (.cmp .gt (.var "d" .u64)
              (.arith .add (.var "s" .u64) (.const (.int 1) .u64) .u64)))
          = .ok true := by
        rw [hlead]
        exact congrArg Except.ok (decide_eq_true_iff.mpr hP)
      have hsteps3 : Steps
          ⟨rfcEnvAt b o i n (i + s0) ((i + s0) + (digitRun (bs.drop (i + s0))).1.length) 0,
            m, rfcB5, .stop⟩
          ⟨rfcEnvAt b o i n (i + s0) ((i + s0) + (digitRun (bs.drop (i + s0))).1.length) 0,
            m, rfcRetZero, .seq rfcB7 .stop⟩ := by
        refine Steps.step Step.seq ?_
        refine Steps.step (rfcStepIteF hdzero) ?_
        refine Steps.step rfcStepSkip ?_
        refine Steps.step Step.seq ?_
        exact Steps.step (rfcStepIteT hconde) (Steps.refl _)
      have hhalt : HaltsTo
          ⟨rfcEnvAt b o i n (i + s0) ((i + s0) + (digitRun (bs.drop (i + s0))).1.length) 0,
            m, rfcRetZero, .seq rfcB7 .stop⟩ (.ret (.int 0) m) :=
        HaltsTo.ret (rfcStepRetZero (rest := rfcB7) (k := .stop)
          (ResumeRet.stop _ _ _))
      have hall := Steps.sound hstart' (Steps.sound hsteps1 (Steps.sound hsteps2
        (Steps.sound hsteps3 hhalt)))
      have hz : absOpt i (cNumEnd l) = 0 :=
        absOpt_cNumEnd_lead (by simpa only [← hs0] using hd)
          (by simpa only [← hs0] using hleadc)
      simpa [hz] using hall
    · have hconde : evalCond
          (rfcEnvAt b o i n (i + s0) ((i + s0) + (digitRun (bs.drop (i + s0))).1.length) 0) m
          (.andThen (rfcByteIs (.var "s" .u64) 48)
            (.cmp .gt (.var "d" .u64)
              (.arith .add (.var "s" .u64) (.const (.int 1) .u64) .u64)))
          = .ok false := by
        rw [hlead]
        exact congrArg Except.ok (decide_eq_false_iff_not.mpr (by
          intro hP
          exact hleadc ⟨(by rw [← hgeteq]; exact hP.1), hclean.mp hP.2⟩))
      have hD : (i + s0) + (digitRun (bs.drop (i + s0))).1.length
          = i + cNumRunEnd l s0 := by
        unfold cNumRunEnd
        rw [← hleneq]
        omega
      have hdropD : bs.drop ((i + s0) + (digitRun (bs.drop (i + s0))).1.length)
          = l.drop (cNumRunEnd l s0) := by
        rw [hD, ← hl, List.drop_drop]
      have hsteps3 : Steps
          ⟨rfcEnvAt b o i n (i + s0) ((i + s0) + (digitRun (bs.drop (i + s0))).1.length) 0,
            m, rfcB5, .stop⟩
          ⟨rfcEnvAt b o i n (i + s0) ((i + s0) + (digitRun (bs.drop (i + s0))).1.length)
              ((i + s0) + (digitRun (bs.drop (i + s0))).1.length), m,
            rfcFracBranch, .seq rfcB9 .stop⟩ := by
        refine Steps.step Step.seq ?_
        refine Steps.step (rfcStepIteF hdzero) ?_
        refine Steps.step rfcStepSkip ?_
        refine Steps.step Step.seq ?_
        refine Steps.step (rfcStepIteF hconde) ?_
        refine Steps.step rfcStepSkip ?_
        refine Steps.step Step.seq ?_
        refine Steps.step (rfcStepAssign
          (E := rfcEnvAt b o i n (i + s0)
            ((i + s0) + (digitRun (bs.drop (i + s0))).1.length) 0) (m := m)
          (x := "e") (e := .var "d" .u64) (b := rfcB8) (k := .stop)
          (v := .int (((i + s0) + (digitRun (bs.drop (i + s0))).1.length : Nat) : Int))
          (rfc_eval_var (rfcEnvAt_d b o i n (i + s0)
            ((i + s0) + (digitRun (bs.drop (i + s0))).1.length) 0))) ?_
        rw [rfcEnvAt_update_e]
        exact Steps.step Step.seq (Steps.refl _)
      have hval : absOpt ((i + s0) + (digitRun (bs.drop (i + s0))).1.length)
          (cNumTail (bs.drop ((i + s0) + (digitRun (bs.drop (i + s0))).1.length)))
          = absOpt i (cNumEnd l) := by
        rw [hdropD, hD]
        have hlem := absOpt_cNumEnd_digit (l := l) (e := i)
          (by simpa only [← hs0] using hd)
          (by simpa only [← hs0] using hleadc)
          (by simpa only [← hs0] using cNumRunEnd_ne_zero hd)
        simpa only [← hs0] using hlem
      have hfrac := rfc_frac_halts (bs := bs) (b := b) (o := o) (i := i) (n := n)
        (s := i + s0) (d := (i + s0) + (digitRun (bs.drop (i + s0))).1.length)
        (e := (i + s0) + (digitRun (bs.drop (i + s0))).1.length) (m := m)
        hlen hn64 hn8 hbytes (by
          have h1 := digitRun_len_le (bs.drop (i + s0))
          rw [List.length_drop, hlen] at h1
          omega)
      have hall := Steps.sound hstart' (Steps.sound hsteps1 (Steps.sound hsteps2
        (Steps.sound hsteps3 (by simpa [hval] using hfrac))))
      exact hall
  · have hdfalse : cNumDigit l s0 = false := Bool.eq_false_iff.mpr hd
    have hdbs : cNumDigit bs (i + s0) = false := by rw [← hcd]; exact hdfalse
    have hcondF : evalCond (rfcEnvAt b o i n (i + s0) 0 0) m
        (rfcDigitAt (.var "s" .u64)) = .ok false := by
      rw [hdig]
      exact congrArg Except.ok (decide_eq_false_iff_not.mpr (by simp [hdbs]))
    have hsteps1 : Steps ⟨rfcEnvAt b o i n (i + s0) 0 0, m, rfcB3, .stop⟩
        ⟨rfcEnvAt b o i n (i + s0) 0 0, m, rfcRetZero, .seq rfcB4 .stop⟩ := by
      refine Steps.step Step.seq ?_
      exact Steps.step (rfcStepIteF hcondF) (Steps.refl _)
    have hhalt : HaltsTo ⟨rfcEnvAt b o i n (i + s0) 0 0, m, rfcRetZero,
        .seq rfcB4 .stop⟩ (.ret (.int 0) m) :=
      HaltsTo.ret (rfcStepRetZero (rest := rfcB4) (k := .stop)
        (ResumeRet.stop _ _ _))
    have hall := Steps.sound hstart' (Steps.sound hsteps1 hhalt)
    have hz : absOpt i (cNumEnd l) = 0 :=
      absOpt_cNumEnd_nodigit (by simpa only [← hs0] using hdfalse)
    simpa [hz] using hall

/-! ### The whole call -/

private theorem rfc_number_trace {bs : List UInt8} {b o i n : Nat} {m : Mem}
    (hlen : bs.length = n) (hi : i < n) (hn64 : n < 2 ^ 64) (hn8 : n ≤ 8)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hstart : bs.get? i = some 0x2D ∨ ∃ d : UInt8, bs.get? i = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57) :
    HaltsTo (initState rfcNumberFunc [.ptr b o, .int (i : Int), .int (n : Int)] m)
      (.ret (.int ((rfcEnd bs i) : Int)) m) := by
  have hinit : initState rfcNumberFunc [.ptr b o, .int (i : Int), .int (n : Int)] m
      = ⟨rfcInitEnv b o i n, m, rfcBody, .stop⟩ := by
    simp [initState, rfcInitEnv, rfcBody_eq]
  have hsteps : Steps ⟨rfcInitEnv b o i n, m, rfcBody, .stop⟩
      ⟨rfcEnvAt b o i n i 0 0, m, rfcB2, .stop⟩ := by
    refine Steps.step Step.seq ?_
    refine Steps.step (rfcStepAssign (E := rfcInitEnv b o i n) (m := m)
      (x := "s") (e := .var "i" .u64) (b := rfcB0) (k := .stop)
      (v := .int (i : Int)) (rfc_eval_var (rfcInitEnv_i b o i n))) ?_
    refine Steps.step Step.seq ?_
    refine Steps.step (rfcStepAssign (E := (rfcInitEnv b o i n).update "s" (.int (i : Int)))
      (m := m) (x := "d") (e := .const (.int 0) .u64) (b := rfcB1) (k := .stop)
      (v := .int 0) (by simp [evalExpr])) ?_
    refine Steps.step Step.seq ?_
    refine Steps.step (rfcStepAssign
      (E := ((rfcInitEnv b o i n).update "s" (.int (i : Int))).update "d" (.int 0))
      (m := m) (x := "e") (e := .const (.int 0) .u64) (b := rfcB2) (k := .stop)
      (v := .int 0) (by simp [evalExpr])) ?_
    rw [rfcInitEnv_updates]
    exact Steps.refl _
  have hval : absOpt i (cNumEnd (bs.drop i)) = rfcEnd bs i := by
    simpa only [cNumVal, absOpt] using cNumVal_eq_rfcEnd (bs := bs) (i := i) hstart
  have hhalt : HaltsTo ⟨rfcEnvAt b o i n i 0 0, m, rfcB2, .stop⟩
      (.ret (.int ((rfcEnd bs i) : Int)) m) := by
    have h := rfc_int_halts (bs := bs) (b := b) (o := o) (i := i) (n := n)
      (m := m) hlen hi hn64 hn8 hbytes hstart
    rwa [hval] at h
  have hall := Steps.sound hsteps hhalt
  rw [hinit]
  exact hall

end

/-- The `rfc_number` transcription's total correctness against its contract. -/
theorem rfcNumber_totalCorrect (bs : Json.Bytes) :
    SatisfiesTotal rfcNumberFunc (rfcNumberContract bs) := by
  intro args m hpre
  obtain ⟨b, o, i, n, hargs, hlen, hi, hn64, hn8, hbytes, hstart⟩ := hpre
  refine ⟨.int ((rfcEnd bs i : Nat) : Int), m, ?_, ?_⟩
  · rw [hargs]
    exact rfc_number_trace hlen hi hn64 hn8 hbytes hstart
  · exact ⟨b, o, i, n, hargs, hlen, rfl, rfl⟩

def rfcNumberGenericPre (args : List Val) (m : Mem) : Prop :=
  ∃ bs : Json.Bytes, rfcNumberPre bs args m
def rfcNumberGenericPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (bs : Json.Bytes) (b : Block) (o i n : Nat),
    args = [.ptr b o, .int (i : Int), .int (n : Int)] ∧
      rfcNumberPost bs args m v m' ∧
        (Assertion.bytes b o bs).holds m
def rfcNumberGenericContract : Contract :=
  { pre := rfcNumberGenericPre, post := rfcNumberGenericPost }

private theorem rfcNumber_generic :
    SatisfiesTotal rfcNumberFunc rfcNumberGenericContract := by
  intro args m hpre
  obtain ⟨bs, b, o, i, n, hargs, hlen, hi, hn64, hn8, hbytes, hstart⟩ := hpre
  obtain ⟨v, m', hh, hpost⟩ :=
    rfcNumber_totalCorrect bs args m ⟨b, o, i, n, hargs, hlen, hi, hn64, hn8, hbytes, hstart⟩
  exact ⟨v, m', hh, bs, b, o, i, n, hargs, hpost, hbytes⟩

noncomputable def rfcNumberKernel : VerifiedKernel :=
  Kernel.ofContract rfcNumberFunc rfcNumberGenericContract rfcNumber_generic

/-! ## Entry vocabulary -/

abbrev jsonScalarsPre : List Val → Mem → Prop := jsonParsePre

def jsonScalarsEnv : Block → Block → Offset → Offset → Nat → Nat → Env := jsonEnv

def jsonScalarsLoopEnv : Block → Block → Offset → Offset → Nat → Nat → Nat → Env :=
  jsonLoopEnv

def scalarArmEnv (db tb : Block) (do' to' : Offset) (i j n cap : Nat) : Env :=
  (jsonLoopEnv db tb do' to' i n cap).update "j" (.int (j : Int))

def scalarInRange : Expr := .cmp .lt (.var "i" .u64) (.var "n" .u64)
def scalarByteIs (k m : Nat) : Expr := parserNullByte k m
def scalarStringCond : Expr := .andThen scalarInRange (scalarByteIs 0 34)
def scalarNumberCond : Expr :=
  .andThen scalarInRange (.orElse (scalarByteIs 0 45) (numberDigit (.var "i" .u64)))
def scalarLiteralCond : Expr :=
  .andThen scalarInRange (.orElse (scalarByteIs 0 116) (scalarByteIs 0 102))
def scalarZeroCond : Expr := .cmp .eq (.var "j" .u64) (.const (.int 0) .u64)

def scalarRecordThen (tag : Nat) (endVar : String) : Stmt :=
  .seq (.assign (parserTapeIdx 0) (.const (.int 0) .u64))
    (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
      (.seq (.assign (parserTapeIdx 2)
        (.arith .add
          (.arith .add (.const (.int tag) .u64)
            (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) .u64)
          (.arith .mul (.var endVar .u64) (.const (.int 17179869184) .u64) .u64) .u64))
        (.ret (some (.const (.int 0) .u64)))))

noncomputable def scalarStringThen : Stmt :=
  .seq (.extern stringKernel
      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "j"))
    (.ite scalarZeroCond parserInvalidThen
      (.ite parserCapCond parserCapThen (scalarRecordThen 10 "j")))

noncomputable def scalarNumberThen : Stmt :=
  .seq (.extern rfcNumberKernel
      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "j"))
    (.ite scalarZeroCond parserInvalidThen
      (.ite parserCapCond parserCapThen (scalarRecordThen 9 "j")))

noncomputable def scalarLiteralThen : Stmt :=
  .seq (.extern literalKernel
      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "j"))
    (.ite scalarZeroCond parserInvalidThen
      (.ite parserCapCond parserCapThen
        (.ite (scalarByteIs 0 116)
          (scalarRecordThen 7 "j")
          (scalarRecordThen 8 "j"))))

noncomputable def scalarTail : Stmt :=
  .seq (.ite parserNullCond parserNullThen .skip)
    (.seq (.ite scalarStringCond scalarStringThen .skip)
      (.seq (.ite scalarNumberCond scalarNumberThen .skip)
        (.seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen)))

noncomputable def jsonScalarsFunc : Func where
  name := "json_parse"
  params := jsonParseFunc.params
  ret := .u64
  body :=
    .seq (.assign (.local "i") (.const (.int 0) .u64))
      (.seq (.ite parserLimitCond parserLimitThen .skip)
        (.seq (.while parserWsCond parserWsBody) scalarTail))

example : jsonScalarsFunc.name = "json_parse" := rfl
example : jsonScalarsFunc.params.length = 4 := rfl

/-! ## Post vocabulary -/

def scalarAccept (m m' : Mem) (tb : Block) (to' : Offset)
    (kind : Json.Kind) (s e : Nat) : Prop :=
  twoWords m' tb to' okHeader ∧
    m'.load .u64 tb (to' + 16) = .ok (.int (encodeRecord kind s e : Int)) ∧
    decodeRecord (encodeRecord kind s e) = some ⟨kind, s, e⟩ ∧
    (Json.Abi.encodeTape okHeader [⟨kind, s, e⟩]).length = 24 ∧
    jsonFrame m m' tb to' 24

/-- The witness heap: block 1 holds `bytes`, block 2 is a 24-byte tape. -/
def scalarWitnessMem (bytes : Json.Bytes) : Mem where
  blocks := fun x =>
    if x = 1 then
      some { size := bytes.length,
             data := fun j => if h : j < bytes.length then .byte (bytes[j]'h) else .undef,
             writable := fun _ => true }
    else if x = 2 then
      some { size := 24, data := fun _ => .byte 0, writable := fun _ => true }
    else none
  next := 3

def scalarStartsAt (m : Mem) (db : Block) (do' : Offset) (n k : Nat) : Prop :=
  k < n ∧
    (m.load .u8 db (do' + k) = .ok (.int 34) ∨
     m.load .u8 db (do' + k) = .ok (.int 45) ∨
     (∃ d : Int, m.load .u8 db (do' + k) = .ok (.int d) ∧ 48 ≤ d ∧ d ≤ 57) ∨
     m.load .u8 db (do' + k) = .ok (.int 116) ∨
     m.load .u8 db (do' + k) = .ok (.int 102))

def scalarPending (m : Mem) (db : Block) (do' : Offset) (n : Nat) : Prop :=
  ∃ k, wsPrefix m db do' 0 k ∧ wsNonWs m db do' k ∧ scalarStartsAt m db do' n k

def jsonScalarsPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (db tb : Block) (do' to' : Offset) (n cap : Nat),
    args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
    ((8 < n ∧ v = .int 2 ∧ twoWords m' tb to' tooLongHeader ∧
        jsonFrame m m' tb to' 16) ∨
     (n ≤ 8 ∧
        ((∃ k, k + 4 ≤ n ∧ wsPrefix m db do' 0 k ∧ wsNonWs m db do' k ∧
            jsonNullAt m db do' k ∧ 3 ≤ cap ∧ v = .int 0 ∧
            scalarAccept m m' tb to' .null k (k + 4)) ∨
         (∃ k j bs, bs.length = n ∧ (Assertion.bytes db do' bs).holds m ∧
            wsPrefix m db do' 0 k ∧ wsNonWs m db do' k ∧
            bs.get? k = some 0x22 ∧ k < j ∧ j ≤ n ∧
            scanAhead (bs.drop (k + 1)) = some (j - k - 1) ∧
            3 ≤ cap ∧ v = .int 0 ∧ scalarAccept m m' tb to' .string k j) ∨
         (∃ k j bs, bs.length = n ∧ (Assertion.bytes db do' bs).holds m ∧
            wsPrefix m db do' 0 k ∧ wsNonWs m db do' k ∧
            j = rfcEnd bs k ∧ j ≠ 0 ∧ k < j ∧ j ≤ n ∧
            3 ≤ cap ∧ v = .int 0 ∧ scalarAccept m m' tb to' .number k j) ∨
         (∃ k j bs, bs.length = n ∧ (Assertion.bytes db do' bs).holds m ∧
            wsPrefix m db do' 0 k ∧ wsNonWs m db do' k ∧
            (bs.drop k).take 4 = [0x74, 0x72, 0x75, 0x65] ∧ j = k + 4 ∧ j ≤ n ∧
            3 ≤ cap ∧ v = .int 0 ∧ scalarAccept m m' tb to' .boolTrue k j) ∨
         (∃ k j bs, bs.length = n ∧ (Assertion.bytes db do' bs).holds m ∧
            wsPrefix m db do' 0 k ∧ wsNonWs m db do' k ∧
            (bs.drop k).take 5 = [0x66, 0x61, 0x6C, 0x73, 0x65] ∧ j = k + 5 ∧ j ≤ n ∧
            3 ≤ cap ∧ v = .int 0 ∧ scalarAccept m m' tb to' .boolFalse k j) ∨
         (cap < 3 ∧ jsonNullAccepted m db do' n ∧ v = .int 4 ∧
            twoWords m' tb to' capacityHeader ∧ jsonFrame m m' tb to' 16) ∨
         (cap < 3 ∧ scalarPending m db do' n ∧ v = .int 4 ∧
            twoWords m' tb to' capacityHeader ∧ jsonFrame m m' tb to' 16) ∨
         (v = .int 1 ∧ twoWords m' tb to' invalidHeader ∧
            jsonFrame m m' tb to' 16))))

def jsonScalarsContract : Contract where
  pre := jsonScalarsPre
  post := jsonScalarsPost

/-! ## Source binding -/

def scalarsSource : String := include_str "../../c/json_parser.c"
def scalarsHeader : String := include_str "../../c/json_parser.h"
def scalarsSourceLines : List String := scalarsSource.splitOn "\n"
def scalarsHeaderLines : List String := scalarsHeader.splitOn "\n"
def scalarsBodyLines : List String :=
  [ "#include \"json_parser.h\"",
    "uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {",
    "  uint64_t i = 0;",
    "  if (n > JSON_MAX_INPUT) { tape[0] = 2; tape[1] = 0; return 2; }",
    "  while (i < n && (data[i] == 32 || data[i] == 9 || data[i] == 10 || data[i] == 13)) { i = i + 1; }",
    "  if (i + 4 <= n && data[i] == 110 && data[i+1] == 117 && data[i+2] == 108 && data[i+3] == 108) {",
    "    if (cap < 3) { tape[0] = 4; tape[1] = 0; return 4; }",
    "    tape[0] = 0; tape[1] = 0; tape[2] = 6 + i * 16 + (i + 4) * 17179869184; return 0;",
    "  }",
    "  tape[0] = 1; tape[1] = 0; return 1;",
    "}",
    "static uint64_t scan_string(const uint8_t *p, uint64_t start, uint64_t n) {",
    "  uint64_t bad = 0;",
    "  while (i < n && bad == 0) {",
    "    if (p[i] == 34) { bad = 2; i = i + 1; }",
    "    else if (p[i] == 92) {",
    "        else if (p[i+1] == 117) {",
    "    else if (p[i] < 32) { bad = 1; i = 0; }",
    "    else if (p[i] < 128) { i = i + 1; }",
    "    else if (p[i] < 194) { bad = 1; i = 0; }",
    "    else if (p[i] < 224) {",
    "    else if (p[i] < 240) {",
    "    else if (p[i] < 245) {",
    "  if (bad == 2) { return i; }",
    "static uint64_t literal(const uint8_t *p, uint64_t i, uint64_t n) {",
    "  uint64_t r = 0;",
    "  else if (i < n && p[i] == 116 && i + 4 <= n && p[i+1] == 114 && p[i+2] == 117 && p[i+3] == 101) { r = i + 4; }",
    "  else if (i < n && p[i] == 102 && i + 5 <= n && p[i+1] == 97 && p[i+2] == 108 && p[i+3] == 115 && p[i+4] == 101) { r = i + 5; }",
    "static uint64_t scan_number(const uint8_t *data, uint64_t n, uint64_t i) {",
    "  uint64_t value = 0;",
    "  uint64_t over = 0;",
    "  while (i < n && 48 <= data[i] && data[i] <= 57) {",
    "    over = over || value > 1844674407370955161 || (value == 1844674407370955161 && ((uint64_t)data[i] - 48) > 5);",
    "    value = value * 10 + ((uint64_t)data[i] - 48);",
    "  return i * (1 - over);",
    "static uint64_t rfc_number(const uint8_t *data, uint64_t i, uint64_t n) {",
    "  uint64_t s = i;",
    "  if (s < n && data[s] == 45) { s = s + 1; }",
    "  if (!(s < n && 48 <= data[s] && data[s] <= 57)) { return 0; }",
    "  d = scan_number(data, n, s);",
    "  if (data[s] == 48 && d > s + 1) { return 0; }",
    "  if (e < n && data[e] == 46) {",
    "    if (!(e + 1 < n && 48 <= data[e+1] && data[e+1] <= 57)) { return 0; }",
    "    d = scan_number(data, n, e + 1);",
    "  if (e < n && (data[e] == 101 || data[e] == 69)) {",
    "    if (e < n && (data[e] == 43 || data[e] == 45)) { e = e + 1; }",
    "  if (e < n && data[e] != 34 && data[e] != 44 && data[e] != 58 && data[e] != 91 && data[e] != 93 &&",
    "  uint64_t j = 0;",
    "  uint64_t kind = 0;",
    "  if (i < n && data[i] == 34) {",
    "    j = scan_string(data, i, n);",
    "    if (j != 0) {",
    "      tape[0] = 0; tape[1] = 0; tape[2] = 10 + i * 16 + j * 17179869184; return 0;",
    "  if (i < n && (data[i] == 45 || (48 <= data[i] && data[i] <= 57))) {",
    "    j = rfc_number(data, i, n);",
    "      tape[0] = 0; tape[1] = 0; tape[2] = 9 + i * 16 + j * 17179869184; return 0;",
    "  if (i < n && (data[i] == 116 || data[i] == 102)) {",
    "    j = literal(data, i, n);",
    "      kind = 7;",
    "      if (data[i] == 102) { kind = 8; }",
    "      tape[0] = 0; tape[1] = 0; tape[2] = kind + i * 16 + j * 17179869184; return 0;" ]

def scalarsHeaderPins : List String := parserHeaderPins
def scalarsEntryDefinition : String := parserEntryDefinition
def scalarsEntryDeclaration : String := parserEntryDeclaration

example : scalarsBodyLines.length = 61 := rfl

#guard scalarsBodyLines.all scalarsSourceLines.contains
#guard scalarsHeaderPins.all scalarsHeaderLines.contains
#guard scalarsSourceLines.contains scalarsEntryDefinition
#guard scalarsHeaderLines.contains scalarsEntryDeclaration
#guard parserBodyLines.all scalarsSourceLines.contains

/-! ## S2f — Input bytes abstracted from readable cells -/

/-- A successful `u8` load exposes the stored byte cell and the integer it
denotes. -/
private theorem cell_of_load_u8 {m : Mem} {b : Block} {o : Offset} {x : Int}
    (h : m.load .u8 b o = .ok (.int x)) :
    ∃ c : UInt8, m.cell? b o = some (.byte c) ∧ (c.toNat : Int) = x := by
  cases hb : m.blocks b with
  | none => simp [Mem.load, hb] at h
  | some blk =>
      by_cases hsz : o + 1 > blk.size
      · simp [Mem.load, hb, hsz] at h
      · have hnot : ¬ blk.size < o + 1 := hsz
        have hlt : o < blk.size := by
          have hle : o + 1 ≤ blk.size := Nat.not_lt.mp hsz
          exact Nat.succ_le_iff.mp hle
        have hcell : m.cell? b o = some (blk.data o) := by
          simp [Mem.cell?, hb, hlt]
        have hload := h
        simp [Mem.load, hb, hsz, Nat.mod_one] at hload
        cases hd : blk.data o with
        | undef =>
            by_cases hc : (MemVal.undef == MemVal.undef) = true
            · simp [hd, hc] at hload
            · simp [hd, hc, Chunk.decode, Chunk.decodeBytes] at hload
        | frag v q j =>
            by_cases hc : (MemVal.frag v q j == MemVal.undef) = true
            · simp [hd, hc] at hload
            · simp [hd, hc, Chunk.decode, Chunk.decodeBytes] at hload
        | byte c =>
            refine ⟨c, by simp [hcell, hd], ?_⟩
            have h2 : Chunk.interpret .u8 (c.toNat : Int) = x := by
              have h3 := hload
              simp [hd, Chunk.decode, Chunk.decodeBytes] at h3
              exact h3
            have h3 : (c.toNat : Int) % (2 ^ 8 : Int) = x := by
              simpa [Chunk.interpret, Val.normalize] using h2
            have hpow : (2 : Int) ^ 8 = 256 := by decide
            have hem : (c.toNat : Int) % (2 ^ 8 : Int) = (c.toNat : Int) := by
              apply Int.emod_eq_of_lt
              · exact Int.natCast_nonneg _
              · have hpN : (2 : Nat) ^ 8 = 256 := by decide
                have hclt : c.toNat < 256 := by
                  have h := c.toNat_lt
                  rwa [hpN] at h
                rw [hpow]
                exact Int.ofNat_lt.mpr hclt
            exact hem.symm.trans h3

theorem input_bytes_of_readable {m : Mem} {b : Block} {o : Offset} {n : Nat}
    (hread : wsReadable m b o n) :
    ∃ bs : List UInt8, bs.length = n ∧ (Assertion.bytes b o bs).holds m := by
  have hcell : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c) := by
    intro k hk
    obtain ⟨x, hx⟩ := hread k hk
    obtain ⟨c, hc, -⟩ := cell_of_load_u8 hx
    exact ⟨c, hc⟩
  classical
  let cs : Nat → UInt8 :=
    fun k => if hk : k < n then Classical.choose (hcell k hk) else 0
  have hcs : ∀ k, k < n → m.cell? b (o + k) = some (.byte (cs k)) := by
    intro k hk
    have hspec := Classical.choose_spec (hcell k hk)
    simpa [cs, dif_pos hk] using hspec
  refine ⟨(List.range n).map cs, by simp, ?_⟩
  intro i hi
  have hi' : i < n := by simpa using hi
  simpa using hcs i hi'

/-! ## S2g — Byte-list uniqueness for a fixed heap -/

theorem bytes_unique {m : Mem} {b : Block} {o : Offset}
    {bs bs' : List UInt8} {n : Nat}
    (hlen : bs.length = n) (hlen' : bs'.length = n)
    (h : (Assertion.bytes b o bs).holds m)
    (h' : (Assertion.bytes b o bs').holds m) : bs = bs' := by
  apply List.ext_getElem
  · rw [hlen, hlen']
  · intro k hk hk'
    have e1 := h k hk
    have e2 := h' k hk'
    rw [e1] at e2
    simpa using e2

/-! ## S2b–S2d — Helper-kernel lifts -/

theorem stringKernel_pre {bs : List UInt8} {b o start n : Nat} {m : Mem}
    (hlen : bs.length = n) (hstart : start < n) (hn64 : n < 2 ^ 64)
    (hn66 : n + 6 < 2 ^ 64)
    (hblk : ∃ blk, m.blocks b = some blk ∧ o + n ≤ blk.size)
    (hbytes : (Assertion.bytes b o bs).holds m) (hq : bs[start]? = some 0x22) :
    stringKernel.kernel.pre [.ptr b o, .int (start : Int), .int (n : Int)] m = true := by
  classical
  have hpre : scanGenericPre [.ptr b o, .int (start : Int), .int (n : Int)] m :=
    ⟨bs, b, o, start, n, rfl, hlen, hstart, hn64, hn66, hblk, hbytes, hq⟩
  dsimp only [stringKernel, Kernel.ofContract]
  exact decide_eq_true hpre

theorem literalKernel_pre {b o i n : Nat} {m : Mem}
    (hi : i ≤ n) (hn64 : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hinb : m.inBounds b o n = true)
    (hcell : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c)) :
    literalKernel.kernel.pre [.ptr b o, .int (i : Int), .int (n : Int)] m = true := by
  classical
  have hpre : literalPre [.ptr b o, .int (i : Int), .int (n : Int)] m :=
    ⟨b, o, i, n, rfl, hi, hn64, hi5, hinb, hcell⟩
  dsimp only [literalKernel, Kernel.ofContract]
  exact decide_eq_true hpre

/-! ## S4 — The `rfc_number` helper's total correctness -/

theorem rfcNumber_accepts {bs : List UInt8} {b o i n : Nat} {m : Mem}
    (hlen : bs.length = n) (hi : i < n) (hn64 : n < 2 ^ 64) (hn8 : n ≤ 8)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hr : RfcNumber (runOf bs i) = true) :
    ∃ m', HaltsTo (initState rfcNumberFunc
        [.ptr b o, .int (i : Int), .int (n : Int)] m)
        (.ret (.int (scalarEnd bs i : Int)) m') ∧ m' = m := by
  have hstart := start_of_RfcNumber hr
  obtain ⟨v, m', hh, hpost⟩ :=
    rfcNumber_totalCorrect bs [.ptr b o, .int (i : Int), .int (n : Int)] m
      ⟨b, o, i, n, rfl, hlen, hi, hn64, hn8, hbytes, hstart⟩
  obtain ⟨b', o', i', n', hargs, hlen', hm', hv⟩ := hpost
  have hii : i' = i := by
    have h2 : Val.int ((i : Nat) : Int) = Val.int ((i' : Nat) : Int) := by
      have h := hargs
      simp only [List.cons.injEq, and_true] at h
      exact h.2.1
    have h3 : ((i : Nat) : Int) = ((i' : Nat) : Int) := by injection h2 with h3
    exact Int.ofNat.inj h3.symm
  rw [hii] at hv
  refine ⟨m', ?_, hm'⟩
  simpa [hv, rfcEnd_complete hr] using hh

theorem rfcNumber_refuses {bs : List UInt8} {b o i n : Nat} {m : Mem}
    (hlen : bs.length = n) (hi : i < n) (hn64 : n < 2 ^ 64) (hn8 : n ≤ 8)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hstart : bs.get? i = some 0x2D ∨
      ∃ d : UInt8, bs.get? i = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57)
    (hz : rfcEnd bs i = 0) :
    ∃ m', HaltsTo (initState rfcNumberFunc
        [.ptr b o, .int (i : Int), .int (n : Int)] m)
        (.ret (.int 0) m') ∧ m' = m := by
  obtain ⟨v, m', hh, hpost⟩ :=
    rfcNumber_totalCorrect bs [.ptr b o, .int (i : Int), .int (n : Int)] m
      ⟨b, o, i, n, rfl, hlen, hi, hn64, hn8, hbytes, hstart⟩
  obtain ⟨b', o', i', n', hargs, hlen', hm', hv⟩ := hpost
  have hii : i' = i := by
    have h2 : Val.int ((i : Nat) : Int) = Val.int ((i' : Nat) : Int) := by
      have h := hargs
      simp only [List.cons.injEq, and_true] at h
      exact h.2.1
    have h3 : ((i : Nat) : Int) = ((i' : Nat) : Int) := by injection h2 with h3
    exact Int.ofNat.inj h3.symm
  rw [hii] at hv
  refine ⟨m', ?_, hm'⟩
  simpa [hv, hz] using hh

/-! ## S2e — The number helper lift -/

theorem rfcNumberKernel_pre {bs : List UInt8} {b o i n : Nat} {m : Mem}
    (hlen : bs.length = n) (hi : i < n) (hn64 : n < 2 ^ 64) (hn8 : n ≤ 8)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hstart : bs.get? i = some 0x2D ∨
      ∃ d : UInt8, bs.get? i = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57) :
    rfcNumberKernel.kernel.pre [.ptr b o, .int (i : Int), .int (n : Int)] m = true := by
  classical
  have hpre : rfcNumberGenericPre [.ptr b o, .int (i : Int), .int (n : Int)] m :=
    ⟨bs, b, o, i, n, rfl, hlen, hi, hn64, hn8, hbytes, hstart⟩
  dsimp only [rfcNumberKernel, Kernel.ofContract]
  exact decide_eq_true hpre

/-! ## S1a — The entry prefix reaches the whitespace loop -/

theorem jsonScalars_entry_steps {db tb : Block} {do' to' : Offset}
    {n cap : Nat} {m : Mem} (hn : n ≤ 8) :
    Steps ⟨jsonScalarsEnv db tb do' to' n cap, m, jsonScalarsFunc.body, .stop⟩
      ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
        .seq (.while parserWsCond parserWsBody) scalarTail, .stop⟩ := by
  have hn64 : n < 2 ^ 64 := by omega
  have hstep1 : Step ⟨jsonScalarsEnv db tb do' to' n cap, m, jsonScalarsFunc.body, .stop⟩
      (.step ⟨jsonScalarsEnv db tb do' to' n cap, m,
        .assign (.local "i") (.const (.int 0) .u64),
        .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) scalarTail)) .stop⟩) := Step.seq
  have hstep2 : Step ⟨jsonScalarsEnv db tb do' to' n cap, m,
      .assign (.local "i") (.const (.int 0) .u64),
      .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
        (.seq (.while parserWsCond parserWsBody) scalarTail)) .stop⟩
      (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
        .seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) scalarTail), .stop⟩) := by
    have heval : stepFun ⟨jsonScalarsEnv db tb do' to' n cap, m,
        .assign (.local "i") (.const (.int 0) .u64),
        .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) scalarTail)) .stop⟩ =
        .step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
          .seq (.ite parserLimitCond parserLimitThen .skip)
            (.seq (.while parserWsCond parserWsBody) scalarTail), .stop⟩ := by
      simp [stepFun, finish, evalExpr, jsonScalarsEnv, jsonScalarsLoopEnv, jsonEnv, jsonParseFunc,
        bindArgs, jsonLoopEnv, Env.update]
    simpa [heval] using Step_stepFun ⟨jsonScalarsEnv db tb do' to' n cap, m,
      .assign (.local "i") (.const (.int 0) .u64),
      .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
        (.seq (.while parserWsCond parserWsBody) scalarTail)) .stop⟩
  have hstep2b : Step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
      .seq (.ite parserLimitCond parserLimitThen .skip)
        (.seq (.while parserWsCond parserWsBody) scalarTail), .stop⟩
      (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
        .ite parserLimitCond parserLimitThen .skip,
        .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩) := Step.seq
  have hcond : evalCond (jsonScalarsLoopEnv db tb do' to' 0 n cap) m parserLimitCond =
      .ok false :=
    json_limit_cond_le db tb do' to' 0 n cap m hn64 (by omega)
  have hstep3 : Step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
      .ite parserLimitCond parserLimitThen .skip,
      .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩
      (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m, .skip,
        .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩) :=
    Step.iteFalse hcond
  have hstep4 : Step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m, .skip,
      .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩
      (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
        .seq (.while parserWsCond parserWsBody) scalarTail, .stop⟩) :=
    Step.skip (Resume.seq _ _ _ _)
  exact Steps.step hstep1 (Steps.step hstep2 (Steps.step hstep2b (Steps.step hstep3
    (Steps.step hstep4 (Steps.refl _)))))

/-! ## S5 — Extended entry total correctness -/



private theorem scalar_val_u64_add_int {a b : Int} (ha0 : 0 ≤ a) (ha : a < 2 ^ 64)
    (hb0 : 0 ≤ b) (hb : b < 2 ^ 64) (hs : a + b < 2 ^ 64) :
    Val.arith .u64 .add (.int a) (.int b) = .ok (.int (a + b)) := by
  have hra : a % 18446744073709551616 = a := Int.emod_eq_of_lt ha0 ha
  have hrb : b % 18446744073709551616 = b := Int.emod_eq_of_lt hb0 hb
  simp [Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth, Ty.interpret, Val.normalize, hra, hrb]
  exact Int.emod_eq_of_lt (by omega) hs

private theorem scalar_val_u64_mul_int {a b : Int} (ha0 : 0 ≤ a) (ha : a < 2 ^ 64)
    (hb0 : 0 ≤ b) (hb : b < 2 ^ 64) (hs : a * b < 2 ^ 64) :
    Val.arith .u64 .mul (.int a) (.int b) = .ok (.int (a * b)) := by
  have hra : a % 18446744073709551616 = a := Int.emod_eq_of_lt ha0 ha
  have hrb : b % 18446744073709551616 = b := Int.emod_eq_of_lt hb0 hb
  simp [Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth, Ty.interpret, Val.normalize, hra, hrb]
  exact Int.emod_eq_of_lt (Int.mul_nonneg ha0 hb0) hs

private theorem scalar_eval_arith_add_ok {env : Env} {m : Mem} {a b : Expr} {wa wb : Int}
    (ha : evalExpr env m a = .ok (.int wa))
    (hb : evalExpr env m b = .ok (.int wb))
    (h : Val.arith .u64 .add (.int wa) (.int wb) = .ok (.int (wa + wb))) :
    evalExpr env m (.arith .add a b .u64) = .ok (.int (wa + wb)) := by
  rw [show evalExpr env m (.arith .add a b .u64) = (match evalExpr env m a with
      | .error f => .error f
      | .ok va => match evalExpr env m b with
        | .error f => .error f
        | .ok vb => Val.arith .u64 .add va vb) from rfl]
  rw [ha, hb]
  exact h

private theorem scalar_eval_arith_mul_ok {env : Env} {m : Mem} {a b : Expr} {wa wb : Int}
    (ha : evalExpr env m a = .ok (.int wa))
    (hb : evalExpr env m b = .ok (.int wb))
    (h : Val.arith .u64 .mul (.int wa) (.int wb) = .ok (.int (wa * wb))) :
    evalExpr env m (.arith .mul a b .u64) = .ok (.int (wa * wb)) := by
  rw [show evalExpr env m (.arith .mul a b .u64) = (match evalExpr env m a with
      | .error f => .error f
      | .ok va => match evalExpr env m b with
        | .error f => .error f
        | .ok vb => Val.arith .u64 .mul va vb) from rfl]
  rw [ha, hb]
  exact h

private theorem scalar_beq_memval_byte_false {a b : UInt8} (h : a ≠ b) :
    (MemVal.byte a == MemVal.byte b : Bool) = false := by
  have hb : (a == b) = false := Bool.eq_false_iff.mpr (fun hh => h (beq_iff_eq.mp hh))
  show (a == b) = false
  exact hb

private theorem scalar_beq_byte_false {a b : UInt8} (h : a ≠ b) :
    (some (MemVal.byte a) == some (MemVal.byte b) : Bool) = false :=
  scalar_beq_memval_byte_false h

private theorem scalar_some_byte_beq {x : Option MemVal} {c : UInt8}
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

private theorem scalar_cell_beq_true {x : Option MemVal} {c : UInt8}
    (h : x = some (.byte c)) : (x == some (.byte c)) = true := by
  rw [h]
  show (c == c) = true
  exact beq_iff_eq.mpr rfl

private theorem chunk_u64_size : Chunk.size .u64 = 8 := rfl

private theorem frame_lo (a k : Nat) : a ≤ a + k := Nat.le_add_right a k

private theorem frame_hi (a b c : Nat) (h : b ≤ c) : a + b ≤ a + c :=
  Nat.add_le_add_left h a

/-- A `u8` load of a buffer cell, as an `if` on the loaded value. -/
private theorem scalar_byte_eval (env : Env) (m : Mem) (blk : Alloc) (db : Block)
    (do' : Offset) (i j c : Nat) (x : Int)
    (h_blk : m.blocks db = some blk)
    (h_data : env "data" = some (.ptr db do'))
    (h_i : env "i" = some (.int (i : Int)))
    (hij : i + j < 2 ^ 64)
    (hin : do' + (i + j) + 1 ≤ blk.size)
    (h_load : m.load .u8 db (do' + (i + j)) = .ok (.int x)) :
    evalExpr env m (parserNullByte j c) =
      .ok (.int (if decide (x = (c : Int)) then 1 else 0)) := by
  have hidx : evalExpr env m (.arith .add (.var "i" .u64) (.const (.int (j : Int)) .u64) .u64)
      = .ok (.int ((i + j : Nat) : Int)) := by
    simp [evalExpr, h_i, Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth, Ty.interpret,
      Val.normalize]
    have hcast : ((i : Int) + (j : Int)) = ((i + j : Nat) : Int) := by omega
    rw [hcast]
    exact nat_mod_2_64 (i + j) hij
  have hint : Ty.interpret .u64 ((i + j : Nat) : Int) = ((i + j : Nat) : Int) := by
    simp [Ty.interpret, Ty.isSigned, Val.normalize]
    exact nat_mod_2_64 (i + j) hij
  have harr : evalExpr env m (.var "data" (.ptr .u8)) = .ok (.ptr db do') := by
    simp [evalExpr, h_data]
  have hin' : do' + (i + j) * Ty.sizeOf .u8 ≤ blk.size := by
    have h1 : do' + (i + j) ≤ blk.size := Nat.le_of_succ_le hin
    simpa [Ty.sizeOf, Nat.mul_one] using h1
  have haddr := evalAddr_index_scale env m (.var "data" (.ptr .u8))
    (.arith .add (.var "i" .u64) (.const (.int (j : Int)) .u64) .u64) .u8 db do' (i + j) blk
    harr hidx hint h_blk hin'
  simp [parserNullByte, evalExpr, haddr, Chunk.ofTy?, h_load, Val.compare]

/-- `scanAhead` never consumes more bytes than its list holds. -/
private theorem scalar_scanAhead_le_length : (l : List UInt8) → (k : Nat) →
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
              have ih := scalar_scanAhead_le_length rest' k' hk'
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
                          have ih := scalar_scanAhead_le_length rest'' k' hk'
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
              have ih := scalar_scanAhead_le_length rest k' hk'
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
                      have ih := scalar_scanAhead_le_length rest' k' hk'
                      simp only [List.length_cons] at ih ⊢; omega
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
                          have ih := scalar_scanAhead_le_length rest' k' hk'
                          simp only [List.length_cons] at ih ⊢; omega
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
                              have ih := scalar_scanAhead_le_length rest' k' hk'
                              simp only [List.length_cons] at ih ⊢; omega
                            · rw [if_neg hcont] at h; simp at h
                    · rw [if_neg hf5] at h; simp at h

private theorem scalar_i_lt_true (env : Env) (m : Mem) (i n : Nat)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : i < n) :
    evalExpr env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (.int 1) := by
  simp [evalExpr, h_i, h_n, Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, Expr.ty]
  change (i : Int) % (2 ^ 64 : Int) < (n : Int) % (2 ^ 64 : Int)
  rw [nat_mod_2_64 i hi, nat_mod_2_64 n hn]
  exact_mod_cast hin

private theorem scalar_i_lt_false (env : Env) (m : Mem) (i n : Nat)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : ¬ i < n) :
    evalExpr env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (.int 0) := by
  simp [evalExpr, h_i, h_n, Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, Expr.ty]
  change (n : Int) % (2 ^ 64 : Int) ≤ (i : Int) % (2 ^ 64 : Int)
  rw [nat_mod_2_64 i hi, nat_mod_2_64 n hn]
  exact_mod_cast Nat.le_of_not_lt hin

/-- A byte-comparison expression as an `if` on the loaded value. -/
private theorem scalar_byte_expr_eq (env : Env) (m : Mem) (blk : Alloc) (db : Block)
    (do' : Offset) (i c : Nat) (x : Int)
    (h_blk : m.blocks db = some blk)
    (h_data : env "data" = some (.ptr db do'))
    (h_i : env "i" = some (.int (i : Int)))
    (hi : i < 2 ^ 64) (hin : do' + i + 1 ≤ blk.size)
    (h_load : m.load .u8 db (do' + i) = .ok (.int x)) :
    evalExpr env m (scalarByteIs 0 c) =
      .ok (.int (if decide (x = (c : Int)) then 1 else 0)) := by
  have h := scalar_byte_eval env m blk db do' i 0 c x h_blk h_data h_i
    (by simpa using hi) (by simpa using hin) h_load
  simpa [scalarByteIs] using h

private theorem scalar_string_cond_true (env : Env) (m : Mem) (blk : Alloc) (db : Block)
    (do' : Offset) (i n : Nat)
    (h_blk : m.blocks db = some blk)
    (h_data : env "data" = some (.ptr db do'))
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : i < n)
    (hbnd : do' + i + 1 ≤ blk.size)
    (h_load : m.load .u8 db (do' + i) = .ok (.int 34)) :
    evalCond env m scalarStringCond = .ok true := by
  have hlt := scalar_i_lt_true env m i n h_i h_n hi hn hin
  have hb : evalExpr env m (scalarByteIs 0 34) = .ok (.int 1) := by
    rw [scalar_byte_expr_eq env m blk db do' i 34 34 h_blk h_data h_i hi hbnd h_load]
    simp
  have hcond : evalExpr env m scalarStringCond = .ok (.int 1) := by
    have h := eval_andThen_one env m scalarInRange (scalarByteIs 0 34) hlt hb
    simpa [scalarStringCond] using h
  simp [evalCond, hcond, Val.truthy]

private theorem scalar_string_cond_false (env : Env) (m : Mem) (blk : Alloc) (db : Block)
    (do' : Offset) (i n : Nat) (x : Int)
    (h_blk : m.blocks db = some blk)
    (h_data : env "data" = some (.ptr db do'))
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : i < n)
    (hbnd : do' + i + 1 ≤ blk.size)
    (h_load : m.load .u8 db (do' + i) = .ok (.int x)) (hx : x ≠ 34) :
    evalCond env m scalarStringCond = .ok false := by
  have hlt := scalar_i_lt_true env m i n h_i h_n hi hn hin
  have hb : evalExpr env m (scalarByteIs 0 34) = .ok (.int 0) := by
    rw [scalar_byte_expr_eq env m blk db do' i 34 x h_blk h_data h_i hi hbnd h_load]
    simp [hx]
  have hcond : evalExpr env m scalarStringCond = .ok (.int 0) := by
    have h := eval_andThen_zero_right env m scalarInRange (scalarByteIs 0 34) hlt hb
    simpa [scalarStringCond] using h
  simp [evalCond, hcond, Val.truthy]

private theorem scalar_string_cond_false_range (env : Env) (m : Mem) (i n : Nat)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : ¬ i < n) :
    evalCond env m scalarStringCond = .ok false := by
  have hlt := scalar_i_lt_false env m i n h_i h_n hi hn hin
  have hcond : evalExpr env m scalarStringCond = .ok (.int 0) := by
    have h := eval_andThen_zero_left env m scalarInRange (scalarByteIs 0 34) hlt
    simpa [scalarStringCond] using h
  simp [evalCond, hcond, Val.truthy]

private theorem scalar_number_cond_true_minus (env : Env) (m : Mem) (blk : Alloc)
    (db : Block) (do' : Offset) (i n : Nat) (c : UInt8)
    (h_blk : m.blocks db = some blk)
    (h_data : env "data" = some (.ptr db do'))
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : i < n)
    (hbnd : do' + i + 1 ≤ blk.size)
    (hcell : m.cell? db (do' + i) = some (.byte c))
    (h_load : m.load .u8 db (do' + i) = .ok (.int (c.toNat : Int)))
    (hc : c.toNat = 45) :
    evalCond env m scalarNumberCond = .ok true := by
  have hlt := scalar_i_lt_true env m i n h_i h_n hi hn hin
  have h45 : (c.toNat : Int) = (45 : Int) := by exact_mod_cast hc
  have hminus : evalExpr env m (scalarByteIs 0 45) = .ok (.int 1) := by
    rw [scalar_byte_expr_eq env m blk db do' i 45 (c.toNat : Int) h_blk h_data h_i hi hbnd
      h_load]
    simp [h45]
  have hdigit : evalExpr env m (numberDigit (.var "i" .u64)) = .ok (.int 0) := by
    refine eval_numberDigit_zero_left env m db do' i c h_data h_i hi hcell ?_
    omega
  have hor := eval_orElse_of env m (scalarByteIs 0 45) (numberDigit (.var "i" .u64)) 1 0
    (Or.inr rfl) (Or.inl rfl) hminus hdigit
  have hor1 : evalExpr env m
      (.orElse (scalarByteIs 0 45) (numberDigit (.var "i" .u64))) = .ok (.int 1) := by
    simpa using hor
  have hcond : evalExpr env m scalarNumberCond = .ok (.int 1) := by
    have h := eval_andThen_one env m scalarInRange
      (.orElse (scalarByteIs 0 45) (numberDigit (.var "i" .u64))) hlt hor1
    simpa [scalarNumberCond] using h
  simp [evalCond, hcond, Val.truthy]

private theorem scalar_number_cond_true_digit (env : Env) (m : Mem) (blk : Alloc)
    (db : Block) (do' : Offset) (i n : Nat) (c : UInt8)
    (h_blk : m.blocks db = some blk)
    (h_data : env "data" = some (.ptr db do'))
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : i < n)
    (hbnd : do' + i + 1 ≤ blk.size)
    (hcell : m.cell? db (do' + i) = some (.byte c))
    (h_load : m.load .u8 db (do' + i) = .ok (.int (c.toNat : Int)))
    (hminus : c.toNat ≠ 45) (h48 : 48 ≤ c.toNat) (h57 : c.toNat ≤ 57) :
    evalCond env m scalarNumberCond = .ok true := by
  have hlt := scalar_i_lt_true env m i n h_i h_n hi hn hin
  have hminus0 : evalExpr env m (scalarByteIs 0 45) = .ok (.int 0) := by
    rw [scalar_byte_expr_eq env m blk db do' i 45 (c.toNat : Int) h_blk h_data h_i hi hbnd
      h_load]
    have hne : (c.toNat : Int) ≠ (45 : Int) := by
      intro h
      exact hminus (by exact_mod_cast h)
    simp [hne]
  have hdigit : evalExpr env m (numberDigit (.var "i" .u64)) = .ok (.int 1) :=
    eval_numberDigit_one env m db do' i c h_data h_i hi hcell h48 h57
  have hor := eval_orElse_of env m (scalarByteIs 0 45) (numberDigit (.var "i" .u64)) 0 1
    (Or.inl rfl) (Or.inr rfl) hminus0 hdigit
  have hor1 : evalExpr env m
      (.orElse (scalarByteIs 0 45) (numberDigit (.var "i" .u64))) = .ok (.int 1) := by
    simpa using hor
  have hcond : evalExpr env m scalarNumberCond = .ok (.int 1) := by
    have h := eval_andThen_one env m scalarInRange
      (.orElse (scalarByteIs 0 45) (numberDigit (.var "i" .u64))) hlt hor1
    simpa [scalarNumberCond] using h
  simp [evalCond, hcond, Val.truthy]

private theorem scalar_number_cond_false_range (env : Env) (m : Mem) (i n : Nat)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : ¬ i < n) :
    evalCond env m scalarNumberCond = .ok false := by
  have hlt := scalar_i_lt_false env m i n h_i h_n hi hn hin
  have hcond : evalExpr env m scalarNumberCond = .ok (.int 0) := by
    have h := eval_andThen_zero_left env m scalarInRange
      (.orElse (scalarByteIs 0 45) (numberDigit (.var "i" .u64))) hlt
    simpa [scalarNumberCond] using h
  simp [evalCond, hcond, Val.truthy]

private theorem scalar_number_cond_false (env : Env) (m : Mem) (blk : Alloc) (db : Block)
    (do' : Offset) (i n : Nat) (c : UInt8)
    (h_blk : m.blocks db = some blk)
    (h_data : env "data" = some (.ptr db do'))
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : i < n)
    (hbnd : do' + i + 1 ≤ blk.size)
    (hcell : m.cell? db (do' + i) = some (.byte c))
    (h_load : m.load .u8 db (do' + i) = .ok (.int (c.toNat : Int)))
    (hminus : c.toNat ≠ 45) (hnotdig : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) :
    evalCond env m scalarNumberCond = .ok false := by
  have hlt := scalar_i_lt_true env m i n h_i h_n hi hn hin
  have hminus0 : evalExpr env m (scalarByteIs 0 45) = .ok (.int 0) := by
    rw [scalar_byte_expr_eq env m blk db do' i 45 (c.toNat : Int) h_blk h_data h_i hi hbnd
      h_load]
    have hne : (c.toNat : Int) ≠ (45 : Int) := by
      intro h
      exact hminus (by exact_mod_cast h)
    simp [hne]
  have hdigit0 : evalExpr env m (numberDigit (.var "i" .u64)) = .ok (.int 0) := by
    by_cases h48 : 48 ≤ c.toNat
    · have h57 : ¬ c.toNat ≤ 57 := by
        intro h57
        exact hnotdig ⟨h48, h57⟩
      exact eval_numberDigit_zero_right env m db do' i c h_data h_i hi hcell h48 h57
    · exact eval_numberDigit_zero_left env m db do' i c h_data h_i hi hcell h48
  have hor := eval_orElse_of env m (scalarByteIs 0 45) (numberDigit (.var "i" .u64)) 0 0
    (Or.inl rfl) (Or.inl rfl) hminus0 hdigit0
  have hor0 : evalExpr env m
      (.orElse (scalarByteIs 0 45) (numberDigit (.var "i" .u64))) = .ok (.int 0) := by
    simpa using hor
  have hcond : evalExpr env m scalarNumberCond = .ok (.int 0) := by
    have h := eval_andThen_zero_right env m scalarInRange
      (.orElse (scalarByteIs 0 45) (numberDigit (.var "i" .u64))) hlt hor0
    simpa [scalarNumberCond] using h
  simp [evalCond, hcond, Val.truthy]

private theorem scalar_literal_cond_true (env : Env) (m : Mem) (blk : Alloc) (db : Block)
    (do' : Offset) (i n : Nat) (c : UInt8)
    (h_blk : m.blocks db = some blk)
    (h_data : env "data" = some (.ptr db do'))
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : i < n)
    (hbnd : do' + i + 1 ≤ blk.size)
    (h_load : m.load .u8 db (do' + i) = .ok (.int (c.toNat : Int)))
    (hc : c.toNat = 116 ∨ c.toNat = 102) :
    evalCond env m scalarLiteralCond = .ok true := by
  have hlt := scalar_i_lt_true env m i n h_i h_n hi hn hin
  rcases hc with hc | hc
  · have h116 : (c.toNat : Int) = (116 : Int) := by exact_mod_cast hc
    have hne : (c.toNat : Int) ≠ (102 : Int) := by
      intro h
      have : c.toNat = 102 := by exact_mod_cast h
      omega
    have ha : evalExpr env m (scalarByteIs 0 116) = .ok (.int 1) := by
      rw [scalar_byte_expr_eq env m blk db do' i 116 (c.toNat : Int) h_blk h_data h_i hi
        hbnd h_load]
      simp [h116]
    have hb : evalExpr env m (scalarByteIs 0 102) = .ok (.int 0) := by
      rw [scalar_byte_expr_eq env m blk db do' i 102 (c.toNat : Int) h_blk h_data h_i hi
        hbnd h_load]
      simp [hne]
    have hor := eval_orElse_of env m (scalarByteIs 0 116) (scalarByteIs 0 102) 1 0
      (Or.inr rfl) (Or.inl rfl) ha hb
    have hor1 : evalExpr env m (.orElse (scalarByteIs 0 116) (scalarByteIs 0 102)) =
        .ok (.int 1) := by simpa using hor
    have hcond : evalExpr env m scalarLiteralCond = .ok (.int 1) := by
      have h := eval_andThen_one env m scalarInRange
        (.orElse (scalarByteIs 0 116) (scalarByteIs 0 102)) hlt hor1
      simpa [scalarLiteralCond] using h
    simp [evalCond, hcond, Val.truthy]
  · have h102 : (c.toNat : Int) = (102 : Int) := by exact_mod_cast hc
    have hne : (c.toNat : Int) ≠ (116 : Int) := by
      intro h
      have : c.toNat = 116 := by exact_mod_cast h
      omega
    have ha : evalExpr env m (scalarByteIs 0 116) = .ok (.int 0) := by
      rw [scalar_byte_expr_eq env m blk db do' i 116 (c.toNat : Int) h_blk h_data h_i hi
        hbnd h_load]
      simp [hne]
    have hb : evalExpr env m (scalarByteIs 0 102) = .ok (.int 1) := by
      rw [scalar_byte_expr_eq env m blk db do' i 102 (c.toNat : Int) h_blk h_data h_i hi
        hbnd h_load]
      simp [h102]
    have hor := eval_orElse_of env m (scalarByteIs 0 116) (scalarByteIs 0 102) 0 1
      (Or.inl rfl) (Or.inr rfl) ha hb
    have hor1 : evalExpr env m (.orElse (scalarByteIs 0 116) (scalarByteIs 0 102)) =
        .ok (.int 1) := by simpa using hor
    have hcond : evalExpr env m scalarLiteralCond = .ok (.int 1) := by
      have h := eval_andThen_one env m scalarInRange
        (.orElse (scalarByteIs 0 116) (scalarByteIs 0 102)) hlt hor1
      simpa [scalarLiteralCond] using h
    simp [evalCond, hcond, Val.truthy]

private theorem scalar_literal_cond_false_range (env : Env) (m : Mem) (i n : Nat)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : ¬ i < n) :
    evalCond env m scalarLiteralCond = .ok false := by
  have hlt := scalar_i_lt_false env m i n h_i h_n hi hn hin
  have hcond : evalExpr env m scalarLiteralCond = .ok (.int 0) := by
    have h := eval_andThen_zero_left env m scalarInRange
      (.orElse (scalarByteIs 0 116) (scalarByteIs 0 102)) hlt
    simpa [scalarLiteralCond] using h
  simp [evalCond, hcond, Val.truthy]

private theorem scalar_literal_cond_false (env : Env) (m : Mem) (blk : Alloc) (db : Block)
    (do' : Offset) (i n : Nat) (c : UInt8)
    (h_blk : m.blocks db = some blk)
    (h_data : env "data" = some (.ptr db do'))
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : i < n)
    (hbnd : do' + i + 1 ≤ blk.size)
    (h_load : m.load .u8 db (do' + i) = .ok (.int (c.toNat : Int)))
    (h116 : c.toNat ≠ 116) (h102 : c.toNat ≠ 102) :
    evalCond env m scalarLiteralCond = .ok false := by
  have hlt := scalar_i_lt_true env m i n h_i h_n hi hn hin
  have ha : evalExpr env m (scalarByteIs 0 116) = .ok (.int 0) := by
    rw [scalar_byte_expr_eq env m blk db do' i 116 (c.toNat : Int) h_blk h_data h_i hi
      hbnd h_load]
    have hne : (c.toNat : Int) ≠ (116 : Int) := by
      intro h
      exact h116 (by exact_mod_cast h)
    simp [hne]
  have hb : evalExpr env m (scalarByteIs 0 102) = .ok (.int 0) := by
    rw [scalar_byte_expr_eq env m blk db do' i 102 (c.toNat : Int) h_blk h_data h_i hi
      hbnd h_load]
    have hne : (c.toNat : Int) ≠ (102 : Int) := by
      intro h
      exact h102 (by exact_mod_cast h)
    simp [hne]
  have hor := eval_orElse_of env m (scalarByteIs 0 116) (scalarByteIs 0 102) 0 0
    (Or.inl rfl) (Or.inl rfl) ha hb
  have hor0 : evalExpr env m (.orElse (scalarByteIs 0 116) (scalarByteIs 0 102)) =
      .ok (.int 0) := by simpa using hor
  have hcond : evalExpr env m scalarLiteralCond = .ok (.int 0) := by
    have h := eval_andThen_zero_right env m scalarInRange
      (.orElse (scalarByteIs 0 116) (scalarByteIs 0 102)) hlt hor0
    simpa [scalarLiteralCond] using h
  simp [evalCond, hcond, Val.truthy]

/-- A literal slice: consecutive cells spell `v`. -/
private theorem scalar_take_drop_eq {bs : List UInt8} {i : Nat} (v : List UInt8)
    (hlen : i + v.length ≤ bs.length)
    (hcells : ∀ k, k < v.length → bs.get? (i + k) = v.get? k) :
    (bs.drop i).take v.length = v := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop]
    omega
  · intro m hm1 hm2
    have hk : m < v.length := hm2
    have hget : bs.get? (i + m) = v.get? m := hcells m hk
    have hbl : i + m < bs.length := by
      have := Nat.add_lt_add_left hk i
      omega
    simp only [List.get?] at hget
    rw [List.getElem?_eq_getElem hbl, List.getElem?_eq_getElem hk] at hget
    rw [List.getElem_take, List.getElem_drop]
    exact Option.some.inj hget

/-- With a leading `t` cell, a `literalResult` of `i+4` is the `true` arm. -/
private theorem scalar_literal_true_reads (m : Mem) (db : Block) (do' : Offset)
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
      scalar_beq_byte_false (by decide)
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

/-- With a leading `f` cell, a `literalResult` of `i+5` is the `false` arm. -/
private theorem scalar_literal_false_reads (m : Mem) (db : Block) (do' : Offset)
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


private theorem scalar_load_byte {m : Mem} {b : Block} {o : Offset} {c : UInt8} {x : Int}
    (hload : m.load .u8 b o = .ok (.int x))
    (hcell : m.cell? b o = some (.byte c)) :
    (c.toNat : Int) = x := by
  obtain ⟨c', hc', hcx⟩ := cell_of_load_u8 hload
  rw [hcell] at hc'
  injection hc' with hcc
  injection hcc with hcc2
  rw [← hcx, hcc2]

/-- The caller's bytes at a slice's indices. -/
private theorem scalar_slice_getElem {bs : List UInt8} {i : Nat} {v : List UInt8}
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

/-- Consecutive cells of a slice. -/
private theorem scalar_slice_cells {m : Mem} {db : Block} {do' : Offset} {bs : List UInt8}
    {i : Nat} {v : List UInt8}
    (hbs : (Assertion.bytes db do' bs).holds m)
    (hslice : (bs.drop i).take v.length = v)
    (hspan : i + v.length ≤ bs.length) :
    ∀ k (hk : k < v.length), m.cell? db (do' + (i + k)) = some (.byte (v.get ⟨k, hk⟩)) := by
  intro k hk
  have hbl : i + k < bs.length := by omega
  have hb := hbs (i + k) hbl
  have hg := scalar_slice_getElem hslice hspan k hk hbl
  rw [hg] at hb
  simpa [Nat.add_assoc] using hb

/-- A list of cells satisfies `literalReads`. -/
private theorem scalar_literalReads_of_cells {m : Mem} {b : Block} {o : Offset} :
    ∀ (v : List UInt8),
      (∀ k (hk : k < v.length), m.cell? b (o + k) = some (.byte (v.get ⟨k, hk⟩))) →
      literalReads m b o v = true
  | [], _ => rfl
  | c :: cs, h => by
      simp only [literalReads, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · exact scalar_cell_beq_true (by simpa using h 0 (by simp))
      · refine scalar_literalReads_of_cells cs ?_
        intro k hk
        have hk1 := h (k + 1) (by simp; exact hk)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk1

/-- A slice of the caller's bytes satisfies `literalReads`. -/
theorem scalar_slice_true_reads {m : Mem} {db : Block} {do' : Offset} {bs : List UInt8}
    {i : Nat}
    (hbs : (Assertion.bytes db do' bs).holds m)
    (htrue : (bs.drop i).take 4 = [0x74, 0x72, 0x75, 0x65])
    (hspan : i + 4 ≤ bs.length) :
    literalReads m db (do' + i) literalBytesTrue = true := by
  have hslice : (bs.drop i).take literalBytesTrue.length = literalBytesTrue := by
    rw [show literalBytesTrue.length = 4 from rfl]
    exact htrue
  have hspan' : i + literalBytesTrue.length ≤ bs.length := by
    rw [show literalBytesTrue.length = 4 from rfl]
    exact hspan
  have hcells := scalar_slice_cells (v := literalBytesTrue) hbs hslice hspan'
  exact scalar_literalReads_of_cells literalBytesTrue (fun k hk => by
    simpa [Nat.add_assoc] using hcells k hk)

theorem scalar_slice_false_reads {m : Mem} {db : Block} {do' : Offset} {bs : List UInt8}
    {i : Nat}
    (hbs : (Assertion.bytes db do' bs).holds m)
    (hfalse : (bs.drop i).take 5 = [0x66, 0x61, 0x6C, 0x73, 0x65])
    (hspan : i + 5 ≤ bs.length) :
    literalReads m db (do' + i) literalBytesFalse = true := by
  have hslice : (bs.drop i).take literalBytesFalse.length = literalBytesFalse := by
    rw [show literalBytesFalse.length = 5 from rfl]
    exact hfalse
  have hspan' : i + literalBytesFalse.length ≤ bs.length := by
    rw [show literalBytesFalse.length = 5 from rfl]
    exact hspan
  have hcells := scalar_slice_cells (v := literalBytesFalse) hbs hslice hspan'
  exact scalar_literalReads_of_cells literalBytesFalse (fun k hk => by
    simpa [Nat.add_assoc] using hcells k hk)

/-- The `true` literal's end index from the `true` reads. -/
private theorem scalar_literalResult_true (m : Mem) (db : Block) (do' : Offset)
    (i n : Nat)
    (hcell : m.cell? db (do' + i) = some (.byte 0x74))
    (hreads : literalReads m db (do' + i) literalBytesTrue = true)
    (hspan : i + 4 ≤ n) :
    literalResult m db do' i n = i + 4 := by
  unfold literalResult
  have h1 : ¬ (i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesNull = true) := by
    intro h
    have hnull := h.2
    have hbeq : (some (MemVal.byte 0x74) == some (MemVal.byte 0x6E) : Bool) = false :=
      scalar_beq_byte_false (by decide)
    simp [literalBytesNull, literalReads, hcell, hbeq] at hnull
  rw [if_neg h1, if_pos ⟨hspan, hreads⟩]

/-- The `false` literal's end index from the `false` reads. -/
private theorem scalar_literalResult_false (m : Mem) (db : Block) (do' : Offset)
    (i n : Nat)
    (hcell : m.cell? db (do' + i) = some (.byte 0x66))
    (hreads : literalReads m db (do' + i) literalBytesFalse = true)
    (hspan : i + 5 ≤ n) :
    literalResult m db do' i n = i + 5 := by
  unfold literalResult
  have h1 : ¬ (i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesNull = true) := by
    intro h
    have hnull := h.2
    have hbeq : (some (MemVal.byte 0x66) == some (MemVal.byte 0x6E) : Bool) = false :=
      scalar_beq_byte_false (by decide)
    simp [literalBytesNull, literalReads, hcell, hbeq] at hnull
  have h2 : ¬ (i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesTrue = true) := by
    intro h
    have htr := h.2
    have hbeq : (some (MemVal.byte 0x66) == some (MemVal.byte 0x74) : Bool) = false :=
      scalar_beq_byte_false (by decide)
    simp [literalBytesTrue, literalReads, hcell, hbeq] at htr
  rw [if_neg h1, if_neg h2, if_pos ⟨hspan, hreads⟩]

/-- A nonzero `literalResult` with a leading `t` is the `true` end. -/
private theorem scalar_literalResult_true_val (m : Mem) (db : Block) (do' : Offset)
    (i n : Nat)
    (hcell : m.cell? db (do' + i) = some (.byte 0x74))
    (hne : literalResult m db do' i n ≠ 0) :
    literalResult m db do' i n = i + 4 := by
  unfold literalResult at hne ⊢
  by_cases h1 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesNull = true
  · exfalso
    have hnull := h1.2
    have hbeq : (some (MemVal.byte 0x74) == some (MemVal.byte 0x6E) : Bool) = false :=
      scalar_beq_byte_false (by decide)
    simp [literalBytesNull, literalReads, hcell, hbeq] at hnull
  · by_cases h2 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesTrue = true
    · rw [if_neg h1, if_pos h2]
    · by_cases h3 : i + 5 ≤ n ∧ literalReads m db (do' + i) literalBytesFalse = true
      · exfalso
        have hf := h3.2
        have hbeq : (some (MemVal.byte 0x74) == some (MemVal.byte 0x66) : Bool) = false :=
          scalar_beq_byte_false (by decide)
        simp [literalBytesFalse, literalReads, hcell, hbeq] at hf
      · exfalso
        exact hne (by rw [if_neg h1, if_neg h2, if_neg h3])

/-- A nonzero `literalResult` with a leading `f` is the `false` end. -/
private theorem scalar_literalResult_false_val (m : Mem) (db : Block) (do' : Offset)
    (i n : Nat)
    (hcell : m.cell? db (do' + i) = some (.byte 0x66))
    (hne : literalResult m db do' i n ≠ 0) :
    literalResult m db do' i n = i + 5 := by
  unfold literalResult at hne ⊢
  by_cases h1 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesNull = true
  · exfalso
    have hnull := h1.2
    have hbeq : (some (MemVal.byte 0x66) == some (MemVal.byte 0x6E) : Bool) = false :=
      scalar_beq_byte_false (by decide)
    simp [literalBytesNull, literalReads, hcell, hbeq] at hnull
  · by_cases h2 : i + 4 ≤ n ∧ literalReads m db (do' + i) literalBytesTrue = true
    · exfalso
      have htr := h2.2
      have hbeq : (some (MemVal.byte 0x66) == some (MemVal.byte 0x74) : Bool) = false :=
        scalar_beq_byte_false (by decide)
      simp [literalBytesTrue, literalReads, hcell, hbeq] at htr
    · by_cases h3 : i + 5 ≤ n ∧ literalReads m db (do' + i) literalBytesFalse = true
      · rw [if_neg h1, if_neg h2, if_pos h3]
      · exfalso
        exact hne (by rw [if_neg h1, if_neg h2, if_neg h3])

/-- Cells determined by successful `literalReads`. -/
private theorem scalar_literalReads_cells {m : Mem} {b : Block} {o : Offset} :
    ∀ (v : List UInt8), literalReads m b o v = true →
      ∀ k (hk : k < v.length), m.cell? b (o + k) = some (.byte (v.get ⟨k, hk⟩))
  | [], _, k, hk => by simp at hk
  | c :: cs, h, k, hk => by
      simp only [literalReads, Bool.and_eq_true] at h
      obtain ⟨h0, hrest⟩ := h
      have h0' : m.cell? b o = some (.byte c) := scalar_some_byte_beq h0
      cases k with
      | zero => simpa using h0'
      | succ k =>
          have hk' : k < cs.length := by simpa using hk
          have hrec := scalar_literalReads_cells cs hrest k hk'
          have ho : o + Nat.succ k = (o + 1) + k := by ac_rfl
          rw [ho, hrec]
          rfl

/-! ## S2h — Scalar-tail proof apparatus -/

theorem scalarArmEnv_data (db tb : Block) (do' to' : Offset) (i j n cap : Nat) :
    scalarArmEnv db tb do' to' i j n cap "data" = some (.ptr db do') := by
  simp [scalarArmEnv, Env.update, jsonLoopEnv, jsonEnv, jsonParseFunc, bindArgs]

theorem scalarArmEnv_tape (db tb : Block) (do' to' : Offset) (i j n cap : Nat) :
    scalarArmEnv db tb do' to' i j n cap "tape" = some (.ptr tb to') := by
  simp [scalarArmEnv, Env.update, jsonLoopEnv_tape]

theorem scalarArmEnv_i (db tb : Block) (do' to' : Offset) (i j n cap : Nat) :
    scalarArmEnv db tb do' to' i j n cap "i" = some (.int (i : Int)) := by
  simp [scalarArmEnv, Env.update, jsonLoopEnv_i]

theorem scalarArmEnv_j (db tb : Block) (do' to' : Offset) (i j n cap : Nat) :
    scalarArmEnv db tb do' to' i j n cap "j" = some (.int (j : Int)) := by
  simp [scalarArmEnv, Env.update]

theorem scalarArmEnv_cap (db tb : Block) (do' to' : Offset) (i j n cap : Nat) :
    scalarArmEnv db tb do' to' i j n cap "cap" = some (.int (cap : Int)) := by
  simp [scalarArmEnv, Env.update, jsonLoopEnv_cap]

/-- A local tape store, phrased over an arbitrary environment that names the
tape. -/
private theorem scalar_store_word (env : Env) (tb : Block) (to' : Offset)
    (q w : Nat) (m : Mem) (blk : Alloc)
    (h_tape : env "tape" = some (.ptr tb to'))
    (hblk : m.blocks tb = some blk)
    (hin : to' + 8 * q + 8 ≤ blk.size) (hq : q < 2 ^ 64) (hal : to' % 8 = 0)
    (hw : blk.canWrite (to' + 8 * q) 8 = true) (h1 : (w : Int) < 2 ^ 64) :
    storeLValue env m (parserTapeIdx q) (.int (w : Int)) =
      .ok (storedU64 m blk tb (to' + 8 * q) w) := by
  have htape : evalExpr env m (.var "tape" (.ptr .u64)) = .ok (.ptr tb to') := by
    simp [evalExpr, h_tape]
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
      htape hidx hint hblk hin'
    have hq8 : to' + q * Ty.sizeOf .u64 = to' + 8 * q := by
      rw [show Ty.sizeOf .u64 = 8 from rfl, Nat.mul_comm q 8]
    rw [hq8] at h
    exact h
  have hal' : (to' + 8 * q) % 8 = 0 := by
    have h8 : (8 * q) % 8 = 0 := by omega
    rw [Nat.add_mod, hal, h8]
  simp [storeLValue, parserTapeIdx, haddr, LValue.ty, Chunk.ofTy?,
    storeU64_eq_stored hblk hin hal' hw]

/-- One step of a tape store from an arbitrary environment, into a named
statement and continuation. -/
private theorem scalar_store_expr_step (env : Env) (tb : Block) (to' : Offset)
    (q w : Nat) (m : Mem) (blk : Alloc) (e : Expr) (s : Stmt) (k : Cont)
    (he : evalExpr env m e = .ok (.int (w : Int)))
    (h_tape : env "tape" = some (.ptr tb to'))
    (hblk : m.blocks tb = some blk)
    (hin : to' + 8 * q + 8 ≤ blk.size) (hq : q < 2 ^ 64) (hal : to' % 8 = 0)
    (hw : blk.canWrite (to' + 8 * q) 8 = true) (h1 : (w : Int) < 2 ^ 64) :
    Step ⟨env, m, .assign (parserTapeIdx q) e, .seq s k⟩
      (.step ⟨env, storedU64 m blk tb (to' + 8 * q) (w : Int), s, k⟩) := by
  have hstore : storeLValue env m
      (LValue.index (.var "tape" (.ptr .u64)) (.const (.int (q : Int)) .u64) .u64)
      (.int (w : Int)) =
      .ok (storedU64 m blk tb (to' + 8 * q) (w : Int)) :=
    scalar_store_word env tb to' q w m blk h_tape hblk hin hq hal hw h1
  have hstep : stepFun ⟨env, m, .assign (parserTapeIdx q) e, .seq s k⟩ =
      .step ⟨env, storedU64 m blk tb (to' + 8 * q) (w : Int), s, k⟩ := by
    unfold stepFun
    simp only [parserTapeIdx]
    rw [he]
    dsimp only
    rw [hstore]
    simp [finish]
  simpa [hstep] using Step_stepFun ⟨env, m, .assign (parserTapeIdx q) e, .seq s k⟩

/-- The packed record word `tag + i*16 + endVar*2^34`, evaluated at an
environment that names `i` and the end variable. -/
private theorem scalar_record_word_eval (env : Env) (m : Mem) (tag i j : Nat)
    (endVar : String)
    (hi : env "i" = some (.int (i : Int)))
    (hj : env endVar = some (.int (j : Int)))
    (hi8 : i ≤ 8) (hj8 : j ≤ 8) (htag : tag ≤ 10) :
    evalExpr env m
      (.arith .add
        (.arith .add (.const (.int tag) .u64)
          (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) .u64)
        (.arith .mul (.var endVar .u64) (.const (.int 17179869184) .u64) .u64) .u64) =
      .ok (.int ((tag + i * 16 + j * 2 ^ 34 : Nat) : Int)) := by
  have hi0 : (0 : Int) ≤ (i : Int) := Int.natCast_nonneg i
  have hi64 : (i : Int) < 2 ^ 64 := by exact_mod_cast (show i < 2 ^ 64 by omega)
  have hj0 : (0 : Int) ≤ (j : Int) := Int.natCast_nonneg j
  have hj64 : (j : Int) < 2 ^ 64 := by exact_mod_cast (show j < 2 ^ 64 by omega)
  have htag0 : (0 : Int) ≤ (tag : Int) := Int.natCast_nonneg tag
  have htag64 : (tag : Int) < 2 ^ 64 := by exact_mod_cast (show tag < 2 ^ 64 by omega)
  have hvar : evalExpr env m (.var "i" .u64) = .ok (.int (i : Int)) := by
    simp [evalExpr, hi]
  have hvarj : evalExpr env m (.var endVar .u64) = .ok (.int (j : Int)) := by
    simp [evalExpr, hj]
  have hcT : evalExpr env m (.const (.int tag) .u64) = .ok (.int (tag : Int)) := by
    simp [evalExpr, Ty.interpret, Ty.isSigned, Val.normalize,
      Int.emod_eq_of_lt htag0 htag64]
  have hc16 : evalExpr env m (.const (.int 16) .u64) = .ok (.int 16) := by
    simp [evalExpr]
  have hcB : evalExpr env m (.const (.int 17179869184) .u64) =
      .ok (.int 17179869184) := by
    simp [evalExpr]
  have hmulb : (i : Int) * 16 < 2 ^ 64 := by
    have h : ((i * 16 : Nat) : Int) < 2 ^ 64 := by
      exact_mod_cast (show i * 16 < 2 ^ 64 by omega)
    simpa using h
  have hmul : evalExpr env m
      (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) = .ok (.int ((i : Int) * 16)) :=
    scalar_eval_arith_mul_ok hvar hc16
      (scalar_val_u64_mul_int (a := (i : Int)) (b := 16) hi0 hi64 (by decide) (by decide) hmulb)
  have hmul0 : (0 : Int) ≤ (i : Int) * 16 := Int.mul_nonneg hi0 (by decide)
  have hadd1 : evalExpr env m
      (.arith .add (.const (.int tag) .u64)
        (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) .u64) =
      .ok (.int ((tag : Int) + (i : Int) * 16)) := by
    have hs : (tag : Int) + (i : Int) * 16 < 2 ^ 64 := by
      have h : ((tag + i * 16 : Nat) : Int) < 2 ^ 64 := by
        exact_mod_cast (show tag + i * 16 < 2 ^ 64 by omega)
      simpa using h
    exact scalar_eval_arith_add_ok hcT hmul
      (scalar_val_u64_add_int (a := (tag : Int)) (b := (i : Int) * 16) htag0 htag64
        hmul0 hmulb hs)
  have hmul2 : evalExpr env m
      (.arith .mul (.var endVar .u64) (.const (.int 17179869184) .u64) .u64) =
      .ok (.int ((j : Int) * 17179869184)) := by
    have hs : (j : Int) * 17179869184 < 2 ^ 64 := by
      have h : ((j * 17179869184 : Nat) : Int) < 2 ^ 64 := by
        exact_mod_cast (show j * 17179869184 < 2 ^ 64 by omega)
      simpa using h
    exact scalar_eval_arith_mul_ok hvarj hcB
      (scalar_val_u64_mul_int (a := (j : Int)) (b := 17179869184) hj0 hj64 (by decide) (by decide) hs)
  have h1b : (0 : Int) ≤ (tag : Int) + (i : Int) * 16 := by omega
  have h1c : (tag : Int) + (i : Int) * 16 < 2 ^ 64 := by
    have h : ((tag + i * 16 : Nat) : Int) < 2 ^ 64 := by
      exact_mod_cast (show tag + i * 16 < 2 ^ 64 by omega)
    simpa using h
  have h2b : (0 : Int) ≤ (j : Int) * 17179869184 :=
    Int.mul_nonneg hj0 (by decide)
  have h2c : (j : Int) * 17179869184 < 2 ^ 64 := by
    have h : ((j * 17179869184 : Nat) : Int) < 2 ^ 64 := by
      exact_mod_cast (show j * 17179869184 < 2 ^ 64 by omega)
    simpa using h
  have hs3 : ((tag : Int) + (i : Int) * 16) + (j : Int) * 17179869184 < 2 ^ 64 := by
    have h : ((tag + i * 16 + j * 17179869184 : Nat) : Int) < 2 ^ 64 := by
      exact_mod_cast (show tag + i * 16 + j * 17179869184 < 2 ^ 64 by omega)
    simpa using h
  have hsum : evalExpr env m
      (.arith .add
        (.arith .add (.const (.int tag) .u64)
          (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) .u64)
        (.arith .mul (.var endVar .u64) (.const (.int 17179869184) .u64) .u64) .u64) =
      .ok (.int ((tag : Int) + (i : Int) * 16 + (j : Int) * 17179869184)) :=
    scalar_eval_arith_add_ok hadd1 hmul2
      (scalar_val_u64_add_int (a := (tag : Int) + (i : Int) * 16) (b := (j : Int) * 17179869184)
        h1b h1c h2b h2c hs3)
  rw [hsum]
  apply congrArg (fun v : Val => (Except.ok v : Except Fault Val))
  apply congrArg (fun z : Int => (Val.int z : Val))
  omega

private theorem scalar_assign_i_step (db tb : Block) (do' to' : Offset) (n cap : Nat)
    (m : Mem) :
    stepFun ⟨jsonScalarsEnv db tb do' to' n cap, m,
        .assign (.local "i") (.const (.int 0) .u64),
        .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) scalarTail)) .stop⟩ =
      .step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
        .seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) scalarTail), .stop⟩ := by
  simp [stepFun, finish, evalExpr, jsonScalarsEnv, jsonScalarsLoopEnv, jsonEnv, jsonParseFunc,
    bindArgs, jsonLoopEnv, Env.update]


private theorem scalar_parser_record_word_eval (env : Env) (m : Mem) (i : Nat)
    (h_i : env "i" = some (.int (i : Int))) (hi : i ≤ 8) :
    evalExpr env m parserRecordWord =
      .ok (.int ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int)) := by
  have hi0 : (0 : Int) ≤ (i : Int) := Int.natCast_nonneg i
  have hi64 : (i : Int) < 2 ^ 64 := by exact_mod_cast (show i < 2 ^ 64 by omega)
  have hvar : evalExpr env m (.var "i" .u64) = .ok (.int (i : Int)) := by
    simp [evalExpr, h_i]
  have hc6 : evalExpr env m (.const (.int 6) .u64) = .ok (.int 6) := by
    simp [evalExpr]
  have hc4 : evalExpr env m (.const (.int 4) .u64) = .ok (.int 4) := by
    simp [evalExpr]
  have hc16 : evalExpr env m (.const (.int 16) .u64) = .ok (.int 16) := by
    simp [evalExpr]
  have hcB : evalExpr env m (.const (.int 17179869184) .u64) =
      .ok (.int 17179869184) := by
    simp [evalExpr]
  have hmulb : (i : Int) * 16 < 2 ^ 64 := by
    have h : ((i * 16 : Nat) : Int) < 2 ^ 64 := by
      exact_mod_cast (show i * 16 < 2 ^ 64 by omega)
    simpa using h
  have hmul : evalExpr env m
      (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) = .ok (.int ((i : Int) * 16)) := by
    exact scalar_eval_arith_mul_ok hvar hc16
      (scalar_val_u64_mul_int (a := (i : Int)) (b := 16) hi0 hi64 (by decide) (by decide) hmulb)
  have hmul0 : (0 : Int) ≤ (i : Int) * 16 := Int.mul_nonneg hi0 (by decide)
  have hadd1 : evalExpr env m
      (.arith .add (.const (.int 6) .u64)
        (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) .u64) =
      .ok (.int (6 + (i : Int) * 16)) := by
    have hs : (6 : Int) + (i : Int) * 16 < 2 ^ 64 := by
      have h : ((6 + i * 16 : Nat) : Int) < 2 ^ 64 := by
        exact_mod_cast (show 6 + i * 16 < 2 ^ 64 by omega)
      simpa using h
    exact scalar_eval_arith_add_ok hc6 hmul
      (scalar_val_u64_add_int (a := (6 : Int)) (b := (i : Int) * 16) (by decide) (by decide)
        hmul0 hmulb hs)
  have hadd2 : evalExpr env m
      (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64) =
      .ok (.int ((i : Int) + 4)) := by
    have hs : (i : Int) + 4 < 2 ^ 64 := by
      have h : ((i + 4 : Nat) : Int) < 2 ^ 64 := by
        exact_mod_cast (show i + 4 < 2 ^ 64 by omega)
      simpa using h
    exact scalar_eval_arith_add_ok hvar hc4
      (scalar_val_u64_add_int (a := (i : Int)) (b := 4) hi0 hi64 (by decide) (by decide) hs)
  have hmul2 : evalExpr env m
      (.arith .mul (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64)
        (.const (.int 17179869184) .u64) .u64) =
      .ok (.int (((i : Int) + 4) * 17179869184)) := by
    have hs : ((i : Int) + 4) * 17179869184 < 2 ^ 64 := by
      have h : (((i + 4) * 17179869184 : Nat) : Int) < 2 ^ 64 := by
        exact_mod_cast (show (i + 4) * 17179869184 < 2 ^ 64 by omega)
      simpa using h
    have hb0 : (0 : Int) ≤ (i : Int) + 4 := by omega
    have hb64 : (i : Int) + 4 < 2 ^ 64 := by
      have h : ((i + 4 : Nat) : Int) < 2 ^ 64 := by
        exact_mod_cast (show i + 4 < 2 ^ 64 by omega)
      simpa using h
    exact scalar_eval_arith_mul_ok hadd2 hcB
      (scalar_val_u64_mul_int (a := (i : Int) + 4) (b := 17179869184) hb0 hb64 (by decide) (by decide) hs)
  have hmul20 : (0 : Int) ≤ (6 + (i : Int) * 16) := by omega
  have hmul2b : (6 : Int) + (i : Int) * 16 < 2 ^ 64 := by
    have h : ((6 + i * 16 : Nat) : Int) < 2 ^ 64 := by
      exact_mod_cast (show 6 + i * 16 < 2 ^ 64 by omega)
    simpa using h
  have hmul2c : (0 : Int) ≤ ((i : Int) + 4) * 17179869184 := by
    have h : (0 : Int) ≤ (i : Int) + 4 := by omega
    exact Int.mul_nonneg h (by decide)
  have hmul2d : ((i : Int) + 4) * 17179869184 < 2 ^ 64 := by
    have h : (((i + 4) * 17179869184 : Nat) : Int) < 2 ^ 64 := by
      exact_mod_cast (show (i + 4) * 17179869184 < 2 ^ 64 by omega)
    simpa using h
  have hs3 : (6 + (i : Int) * 16) + ((i : Int) + 4) * 17179869184 < 2 ^ 64 := by
    have h : ((6 + i * 16 + (i + 4) * 17179869184 : Nat) : Int) < 2 ^ 64 := by
      exact_mod_cast (show 6 + i * 16 + (i + 4) * 17179869184 < 2 ^ 64 by omega)
    simpa using h
  have hsum : evalExpr env m parserRecordWord =
      .ok (.int (6 + (i : Int) * 16 + ((i : Int) + 4) * 17179869184)) :=
    scalar_eval_arith_add_ok hadd1 hmul2
      (scalar_val_u64_add_int (a := (6 + (i : Int) * 16)) (b := ((i : Int) + 4) * 17179869184)
        hmul20 hmul2b hmul2c hmul2d hs3)
  rw [hsum]
  apply congrArg (fun v : Val => (Except.ok v : Except Fault Val))
  apply congrArg (fun z : Int => (Val.int z : Val))
  omega


private theorem scalar_jsonFrame_refl (m : Mem) (tb : Block) (to' : Offset) (len : Nat) :
    jsonFrame m m tb to' len :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Every `Json.Kind` tag is at most `10`. -/
theorem kindTag_le_ten (kind : Json.Kind) : kindTag kind ≤ 10 := by
  cases kind <;> decide

/-- Three tape stores (`0`, `0`, `w`) and a zero return, over the packed record
shape shared by the null arm and the scalar arms. -/
private theorem scalar_ok_stores
    (env : Env) (tb : Block) (to' : Offset) (cap : Nat) (m : Mem) (e : Expr) (w : Nat)
    (rest : Stmt)
    (h_tape : env "tape" = some (.ptr tb to'))
    (htape : jsonTapePre m tb to' cap) (hcap3 : 3 ≤ cap)
    (he : ∀ (mm : Mem), evalExpr env mm e = .ok (.int (w : Int)))
    (hw64 : (w : Int) < 2 ^ 64) :
    ∃ m', HaltsTo ⟨env, m,
        .seq (.assign (parserTapeIdx 0) (.const (.int 0) .u64))
          (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.seq (.assign (parserTapeIdx 2) e)
              (.ret (some (.const (.int 0) .u64))))), .seq rest .stop⟩
        (.ret (.int 0) m') ∧
      twoWords m' tb to' okHeader ∧
      m'.load .u64 tb (to' + 16) = .ok (.int (w : Int)) ∧
      jsonFrame m m' tb to' 24 := by
  cases htb : m.blocks tb with
  | none => simp [jsonTapePre, Mem.inBounds, htb] at htape
  | some tblk =>
    obtain ⟨hal, hin0, hw0, hin1, hw1, hrest⟩ := htape
    have hb0 : to' + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin0
    have hc0 : tblk.canWrite to' 8 = true := by simpa [Mem.writable, htb] using hw0
    have hb1 : (to' + 8) + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin1
    have hc1 : tblk.canWrite (to' + 8) 8 = true := by simpa [Mem.writable, htb] using hw1
    have hb2 : (to' + 16) + 8 ≤ tblk.size := by
      simpa [Mem.inBounds, htb] using (hrest hcap3).1
    have hc2 : tblk.canWrite (to' + 16) 8 = true := by
      simpa [Mem.writable, htb] using (hrest hcap3).2
    let blk1 : Alloc := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))
    let m1 : Mem := storedU64 m tblk tb (to' + 8 * 0) 0
    let blk2 : Alloc := blk1.writeRange (to' + 8 * 1) (Chunk.encode .u64 (.int 0))
    let m2 : Mem := storedU64 m1 blk1 tb (to' + 8 * 1) 0
    let blk3 : Alloc := blk2.writeRange (to' + 8 * 2) (Chunk.encode .u64 (.int (w : Int)))
    let m3 : Mem := storedU64 m2 blk2 tb (to' + 8 * 2) (w : Int)
    have hb0q : to' + 8 * 0 + 8 ≤ tblk.size := by simpa using hb0
    have hstep1 : Step ⟨env, m,
        .seq (.assign (parserTapeIdx 0) (.const (.int 0) .u64))
          (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.seq (.assign (parserTapeIdx 2) e)
              (.ret (some (.const (.int 0) .u64))))), .seq rest .stop⟩
        (.step ⟨env, m, .assign (parserTapeIdx 0) (.const (.int 0) .u64),
          .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.seq (.assign (parserTapeIdx 2) e)
              (.ret (some (.const (.int 0) .u64))))) (.seq rest .stop)⟩) := Step.seq
    have hstep2 : Step ⟨env, m, .assign (parserTapeIdx 0) (.const (.int 0) .u64),
        .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.seq (.assign (parserTapeIdx 2) e)
            (.ret (some (.const (.int 0) .u64))))) (.seq rest .stop)⟩
        (.step ⟨env, m1,
          .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.seq (.assign (parserTapeIdx 2) e)
              (.ret (some (.const (.int 0) .u64)))),
          .seq rest .stop⟩) :=
      scalar_store_expr_step env tb to' 0 0 m tblk (.const (.int 0) .u64)
        (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.seq (.assign (parserTapeIdx 2) e)
            (.ret (some (.const (.int 0) .u64)))))
        (.seq rest .stop) (by simp [evalExpr]) h_tape htb hb0q (by decide) hal hc0 (by decide)
    have hm1blk : m1.blocks tb = some blk1 := storedU64_blocks_same
    have hb1q : to' + 8 * 1 + 8 ≤ blk1.size := by
      simpa [blk1, Alloc.writeRange_size] using hb1
    have hc1q : blk1.canWrite (to' + 8 * 1) 8 = true := by
      simpa [blk1, Alloc.canWrite, Alloc.writeRange] using hc1
    have hstep3 : Step ⟨env, m1,
        .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.seq (.assign (parserTapeIdx 2) e)
            (.ret (some (.const (.int 0) .u64)))), .seq rest .stop⟩
        (.step ⟨env, m1, .assign (parserTapeIdx 1) (.const (.int 0) .u64),
          .seq (.seq (.assign (parserTapeIdx 2) e)
            (.ret (some (.const (.int 0) .u64)))) (.seq rest .stop)⟩) := Step.seq
    have hstep4 : Step ⟨env, m1, .assign (parserTapeIdx 1) (.const (.int 0) .u64),
        .seq (.seq (.assign (parserTapeIdx 2) e)
          (.ret (some (.const (.int 0) .u64)))) (.seq rest .stop)⟩
        (.step ⟨env, m2, .seq (.assign (parserTapeIdx 2) e)
            (.ret (some (.const (.int 0) .u64))), .seq rest .stop⟩) :=
      scalar_store_expr_step env tb to' 1 0 m1 blk1 (.const (.int 0) .u64)
        (.seq (.assign (parserTapeIdx 2) e)
          (.ret (some (.const (.int 0) .u64))))
        (.seq rest .stop) (by simp [evalExpr]) h_tape hm1blk hb1q (by decide) hal hc1q (by decide)
    have hm2blk : m2.blocks tb = some blk2 := storedU64_blocks_same
    have hal1 : (to' + 8 * 1) % 8 = 0 := by rw [Nat.add_mod, hal]
    have hal2 : (to' + 8 * 2) % 8 = 0 := by rw [Nat.add_mod, hal]
    have hb2q : to' + 8 * 2 + 8 ≤ blk2.size := by
      simpa [blk2, blk1, Alloc.writeRange_size] using hb2
    have hc2q : blk2.canWrite (to' + 8 * 2) 8 = true := by
      simpa [blk2, blk1, Alloc.canWrite, Alloc.writeRange] using hc2
    have hstep5 : Step ⟨env, m2, .seq (.assign (parserTapeIdx 2) e)
          (.ret (some (.const (.int 0) .u64))), .seq rest .stop⟩
        (.step ⟨env, m2, .assign (parserTapeIdx 2) e,
          .seq (.ret (some (.const (.int 0) .u64))) (.seq rest .stop)⟩) := Step.seq
    have hstep6 : Step ⟨env, m2, .assign (parserTapeIdx 2) e,
        .seq (.ret (some (.const (.int 0) .u64))) (.seq rest .stop)⟩
        (.step ⟨env, m3, .ret (some (.const (.int 0) .u64)), .seq rest .stop⟩) :=
      scalar_store_expr_step env tb to' 2 w m2 blk2 e
        (.ret (some (.const (.int 0) .u64))) (.seq rest .stop) (he _) h_tape hm2blk hb2q
        (by decide) hal hc2q hw64
    have hstep7 : Step ⟨env, m3, .ret (some (.const (.int 0) .u64)), .seq rest .stop⟩
        (.ret (.int 0) m3) :=
      Step.retSomeResume (by simp [evalExpr]) (ResumeRet.seq (ResumeRet.stop env m3 (.int 0)))
    refine ⟨m3, ?_, ?_, ?_, ?_⟩
    · exact HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
        (HaltsTo.step hstep4 (HaltsTo.step hstep5 (HaltsTo.step hstep6
        (HaltsTo.ret hstep7))))))
    · have hload0 : m3.load .u64 tb to' = .ok (.int 0) := by
        have hd := storedU64_load_disjoint (m := m2) (blk := blk2) (b := tb)
          (o := to' + 8 * 2) (w := (w : Int)) (c := .u64) (o' := to')
          hm2blk (Or.inl (by rw [chunk_u64_size]; exact Nat.add_le_add_left (by decide : 8 ≤ 16) _))
        rw [hd]
        have hd2 := storedU64_load_disjoint (m := m1) (blk := blk1) (b := tb)
          (o := to' + 8 * 1) (w := (0 : Int)) (c := .u64) (o' := to')
          hm1blk (Or.inl (by rw [chunk_u64_size]; exact Nat.add_le_add_left (by decide : 8 ≤ 8) _))
        rw [hd2]
        exact storedU64_load (m := m) (blk := tblk) (b := tb) (o := to') (w := 0)
          htb hb0 hal (by decide) (by decide)
      have hload1 : m3.load .u64 tb (to' + 8) = .ok (.int 0) := by
        have hd := storedU64_load_disjoint (m := m2) (blk := blk2) (b := tb)
          (o := to' + 8 * 2) (w := (w : Int)) (c := .u64) (o' := to' + 8)
          hm2blk (Or.inl (by rw [chunk_u64_size]; exact Nat.add_le_add_left (by decide : 16 ≤ 16) _))
        rw [hd]
        exact storedU64_load (m := m1) (blk := blk1) (b := tb) (o := to' + 8 * 1) (w := 0)
          hm1blk hb1q hal1 (by decide) (by decide)
      refine ⟨?_, ?_⟩
      · simpa [twoWords, okHeader, Json.Abi.statusWord, Json.Abi.statusCode] using hload0
      · simpa [twoWords, okHeader, Json.Abi.offsetWord] using hload1
    · exact storedU64_load (m := m2) (blk := blk2) (b := tb) (o := to' + 8 * 2)
        (w := (w : Int)) hm2blk hb2q hal2 (Int.natCast_nonneg w) hw64
    · have hf0 : jsonFrame m m tb to' 24 := scalar_jsonFrame_refl m tb to' 24
      have hf1 : jsonFrame m m1 tb to' 24 :=
        jsonFrame_store (o := to' + 8 * 0) (len := 24) (w := (0 : Int)) hf0 htb
          ⟨frame_lo to' (8 * 0), by show to' + 8 ≤ to' + 24; exact frame_hi to' 8 24 (by decide)⟩
      have hf2 : jsonFrame m m2 tb to' 24 :=
        jsonFrame_store (o := to' + 8 * 1) (len := 24) (w := (0 : Int)) hf1 hm1blk
          ⟨frame_lo to' (8 * 1), by show to' + 16 ≤ to' + 24; exact frame_hi to' 16 24 (by decide)⟩
      exact jsonFrame_store (o := to' + 8 * 2) (len := 24) (w := (w : Int)) hf2 hm2blk
        ⟨frame_lo to' (8 * 2), by show to' + 24 ≤ to' + 24; exact frame_hi to' 24 24 (by decide)⟩

/-- The capacity short-circuit: `cap < 3` writes the `outOfCapacity` header and
returns `4`. -/
private theorem scalar_cap_then_halts
    (env : Env) (tb : Block) (to' : Offset) (cap : Nat) (m : Mem) (rest : Stmt)
    (h_tape : env "tape" = some (.ptr tb to'))
    (htape : jsonTapePre m tb to' cap) (hcap3 : cap < 3) :
    ∃ m', HaltsTo ⟨env, m, parserCapThen, .seq rest .stop⟩ (.ret (.int 4) m') ∧
      twoWords m' tb to' capacityHeader ∧ jsonFrame m m' tb to' 16 := by
  cases htb : m.blocks tb with
  | none => simp [jsonTapePre, Mem.inBounds, htb] at htape
  | some tblk =>
    obtain ⟨hal, hin0, hw0, hin1, hw1, -⟩ := htape
    have hb0 : to' + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin0
    have hc0 : tblk.canWrite to' 8 = true := by simpa [Mem.writable, htb] using hw0
    have hb1 : (to' + 8) + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin1
    have hc1 : tblk.canWrite (to' + 8) 8 = true := by simpa [Mem.writable, htb] using hw1
    let blk1 : Alloc := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4))
    let m1 : Mem := storedU64 m tblk tb (to' + 8 * 0) 4
    let m2 : Mem := storedU64 m1 blk1 tb (to' + 8 * 1) 0
    have hb0q : to' + 8 * 0 + 8 ≤ tblk.size := by simpa using hb0
    have hstep1 : Step ⟨env, m, parserCapThen, .seq rest .stop⟩
        (.step ⟨env, m, .assign (parserTapeIdx 0) (.const (.int 4) .u64),
          .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.ret (some (.const (.int 4) .u64)))) (.seq rest .stop)⟩) := Step.seq
    have hstep2 : Step ⟨env, m, .assign (parserTapeIdx 0) (.const (.int 4) .u64),
        .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 4) .u64)))) (.seq rest .stop)⟩
        (.step ⟨env, m1,
          .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.ret (some (.const (.int 4) .u64))), .seq rest .stop⟩) :=
      scalar_store_expr_step env tb to' 0 4 m tblk (.const (.int 4) .u64)
        (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 4) .u64))))
        (.seq rest .stop) (by simp [evalExpr]) h_tape htb hb0q (by decide) hal hc0 (by decide)
    have hm1blk : m1.blocks tb = some blk1 := storedU64_blocks_same
    have hb1q : to' + 8 * 1 + 8 ≤ blk1.size := by
      simpa [blk1, Alloc.writeRange_size] using hb1
    have hc1q : blk1.canWrite (to' + 8 * 1) 8 = true := by
      simpa [blk1, Alloc.canWrite, Alloc.writeRange] using hc1
    have hstep3 : Step ⟨env, m1,
        .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 4) .u64))), .seq rest .stop⟩
        (.step ⟨env, m1, .assign (parserTapeIdx 1) (.const (.int 0) .u64),
          .seq (.ret (some (.const (.int 4) .u64))) (.seq rest .stop)⟩) := Step.seq
    have hstep4 : Step ⟨env, m1, .assign (parserTapeIdx 1) (.const (.int 0) .u64),
        .seq (.ret (some (.const (.int 4) .u64))) (.seq rest .stop)⟩
        (.step ⟨env, m2, .ret (some (.const (.int 4) .u64)), .seq rest .stop⟩) :=
      scalar_store_expr_step env tb to' 1 0 m1 blk1 (.const (.int 0) .u64)
        (.ret (some (.const (.int 4) .u64))) (.seq rest .stop)
        (by simp [evalExpr]) h_tape hm1blk hb1q (by decide) hal hc1q (by decide)
    have hstep5 : Step ⟨env, m2, .ret (some (.const (.int 4) .u64)), .seq rest .stop⟩
        (.ret (.int 4) m2) :=
      Step.retSomeResume (by simp [evalExpr]) (ResumeRet.seq (ResumeRet.stop env m2 (.int 4)))
    have hm1load : m1.load .u64 tb to' = .ok (.int 4) :=
      storedU64_load (m := m) (blk := tblk) (b := tb) (o := to') (w := 4)
        htb hb0 hal (by decide) (by decide)
    have hm2load : m2.load .u64 tb to' = .ok (.int 4) := by
      have hd := storedU64_load_disjoint (m := m1) (blk := blk1) (b := tb)
        (o := to' + 8 * 1) (w := (0 : Int)) (c := .u64) (o' := to')
        hm1blk (Or.inl (by rw [chunk_u64_size]; exact Nat.add_le_add_left (by decide : 8 ≤ 8) _))
      rw [hd]
      exact hm1load
    have hm2load1 : m2.load .u64 tb (to' + 8) = .ok (.int 0) :=
      storedU64_load (m := m1) (blk := blk1) (b := tb) (o := to' + 8 * 1) (w := 0)
        hm1blk hb1q (by rw [Nat.add_mod, hal]) (by decide) (by decide)
    refine ⟨m2, ?_, ?_, ?_⟩
    · exact HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
        (HaltsTo.step hstep4 (HaltsTo.ret hstep5))))
    · refine ⟨?_, ?_⟩
      · simpa [twoWords, capacityHeader, Json.Abi.statusWord, Json.Abi.statusCode] using hm2load
      · simpa [twoWords, capacityHeader, Json.Abi.offsetWord] using hm2load1
    · have hf0 : jsonFrame m m tb to' 16 := scalar_jsonFrame_refl m tb to' 16
      have hf1 : jsonFrame m m1 tb to' 16 :=
        jsonFrame_store (o := to' + 8 * 0) (len := 16) (w := (4 : Int)) hf0 htb
          ⟨frame_lo to' (8 * 0), by show to' + 8 ≤ to' + 16; exact frame_hi to' 8 16 (by decide)⟩
      exact jsonFrame_store (o := to' + 8 * 1) (len := 16) (w := (0 : Int)) hf1 hm1blk
        ⟨frame_lo to' (8 * 1), by show to' + 16 ≤ to' + 16; exact frame_hi to' 16 16 (by decide)⟩

/-- The invalid short-circuit: writes the `invalid` header and returns `1`. -/
private theorem scalar_invalid_halts_rest
    (env : Env) (tb : Block) (to' : Offset) (cap : Nat) (m : Mem) (rest : Stmt)
    (h_tape : env "tape" = some (.ptr tb to'))
    (htape : jsonTapePre m tb to' cap) :
    ∃ m', HaltsTo ⟨env, m, parserInvalidThen, .seq rest .stop⟩ (.ret (.int 1) m') ∧
      twoWords m' tb to' invalidHeader ∧ jsonFrame m m' tb to' 16 := by
  cases htb : m.blocks tb with
  | none => simp [jsonTapePre, Mem.inBounds, htb] at htape
  | some tblk =>
    obtain ⟨hal, hin0, hw0, hin1, hw1, -⟩ := htape
    have hb0 : to' + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin0
    have hc0 : tblk.canWrite to' 8 = true := by simpa [Mem.writable, htb] using hw0
    have hb1 : (to' + 8) + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin1
    have hc1 : tblk.canWrite (to' + 8) 8 = true := by simpa [Mem.writable, htb] using hw1
    let blk1 : Alloc := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 1))
    let m1 : Mem := storedU64 m tblk tb (to' + 8 * 0) 1
    let m2 : Mem := storedU64 m1 blk1 tb (to' + 8 * 1) 0
    have hb0q : to' + 8 * 0 + 8 ≤ tblk.size := by simpa using hb0
    have hstep1 : Step ⟨env, m, parserInvalidThen, .seq rest .stop⟩
        (.step ⟨env, m, .assign (parserTapeIdx 0) (.const (.int 1) .u64),
          .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.ret (some (.const (.int 1) .u64)))) (.seq rest .stop)⟩) := Step.seq
    have hstep2 : Step ⟨env, m, .assign (parserTapeIdx 0) (.const (.int 1) .u64),
        .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 1) .u64)))) (.seq rest .stop)⟩
        (.step ⟨env, m1,
          .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.ret (some (.const (.int 1) .u64))), .seq rest .stop⟩) :=
      scalar_store_expr_step env tb to' 0 1 m tblk (.const (.int 1) .u64)
        (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 1) .u64))))
        (.seq rest .stop) (by simp [evalExpr]) h_tape htb hb0q (by decide) hal hc0 (by decide)
    have hm1blk : m1.blocks tb = some blk1 := storedU64_blocks_same
    have hb1q : to' + 8 * 1 + 8 ≤ blk1.size := by
      simpa [blk1, Alloc.writeRange_size] using hb1
    have hc1q : blk1.canWrite (to' + 8 * 1) 8 = true := by
      simpa [blk1, Alloc.canWrite, Alloc.writeRange] using hc1
    have hstep3 : Step ⟨env, m1,
        .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 1) .u64))), .seq rest .stop⟩
        (.step ⟨env, m1, .assign (parserTapeIdx 1) (.const (.int 0) .u64),
          .seq (.ret (some (.const (.int 1) .u64))) (.seq rest .stop)⟩) := Step.seq
    have hstep4 : Step ⟨env, m1, .assign (parserTapeIdx 1) (.const (.int 0) .u64),
        .seq (.ret (some (.const (.int 1) .u64))) (.seq rest .stop)⟩
        (.step ⟨env, m2, .ret (some (.const (.int 1) .u64)), .seq rest .stop⟩) :=
      scalar_store_expr_step env tb to' 1 0 m1 blk1 (.const (.int 0) .u64)
        (.ret (some (.const (.int 1) .u64))) (.seq rest .stop)
        (by simp [evalExpr]) h_tape hm1blk hb1q (by decide) hal hc1q (by decide)
    have hstep5 : Step ⟨env, m2, .ret (some (.const (.int 1) .u64)), .seq rest .stop⟩
        (.ret (.int 1) m2) :=
      Step.retSomeResume (by simp [evalExpr]) (ResumeRet.seq (ResumeRet.stop env m2 (.int 1)))
    have hm1load : m1.load .u64 tb to' = .ok (.int 1) :=
      storedU64_load (m := m) (blk := tblk) (b := tb) (o := to') (w := 1)
        htb hb0 hal (by decide) (by decide)
    have hm2load : m2.load .u64 tb to' = .ok (.int 1) := by
      have hd := storedU64_load_disjoint (m := m1) (blk := blk1) (b := tb)
        (o := to' + 8 * 1) (w := (0 : Int)) (c := .u64) (o' := to')
        hm1blk (Or.inl (by rw [chunk_u64_size]; exact Nat.add_le_add_left (by decide : 8 ≤ 8) _))
      rw [hd]
      exact hm1load
    have hm2load1 : m2.load .u64 tb (to' + 8) = .ok (.int 0) :=
      storedU64_load (m := m1) (blk := blk1) (b := tb) (o := to' + 8 * 1) (w := 0)
        hm1blk hb1q (by rw [Nat.add_mod, hal]) (by decide) (by decide)
    refine ⟨m2, ?_, ?_, ?_⟩
    · exact HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
        (HaltsTo.step hstep4 (HaltsTo.ret hstep5))))
    · refine ⟨?_, ?_⟩
      · simpa [twoWords, invalidHeader, Json.Abi.statusWord, Json.Abi.statusCode] using hm2load
      · simpa [twoWords, invalidHeader, Json.Abi.offsetWord] using hm2load1
    · have hf0 : jsonFrame m m tb to' 16 := scalar_jsonFrame_refl m tb to' 16
      have hf1 : jsonFrame m m1 tb to' 16 :=
        jsonFrame_store (o := to' + 8 * 0) (len := 16) (w := (1 : Int)) hf0 htb
          ⟨frame_lo to' (8 * 0), by show to' + 8 ≤ to' + 16; exact frame_hi to' 8 16 (by decide)⟩
      exact jsonFrame_store (o := to' + 8 * 1) (len := 16) (w := (0 : Int)) hf1 hm1blk
        ⟨frame_lo to' (8 * 1), by show to' + 16 ≤ to' + 16; exact frame_hi to' 16 16 (by decide)⟩

/-- The invalid short-circuit at the function-body boundary. -/
private theorem scalar_invalid_halts_stop
    (env : Env) (tb : Block) (to' : Offset) (cap : Nat) (m : Mem)
    (h_tape : env "tape" = some (.ptr tb to'))
    (htape : jsonTapePre m tb to' cap) :
    ∃ m', HaltsTo ⟨env, m, parserInvalidThen, .stop⟩ (.ret (.int 1) m') ∧
      twoWords m' tb to' invalidHeader ∧ jsonFrame m m' tb to' 16 := by
  cases htb : m.blocks tb with
  | none => simp [jsonTapePre, Mem.inBounds, htb] at htape
  | some tblk =>
    obtain ⟨hal, hin0, hw0, hin1, hw1, -⟩ := htape
    have hb0 : to' + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin0
    have hc0 : tblk.canWrite to' 8 = true := by simpa [Mem.writable, htb] using hw0
    have hb1 : (to' + 8) + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin1
    have hc1 : tblk.canWrite (to' + 8) 8 = true := by simpa [Mem.writable, htb] using hw1
    let blk1 : Alloc := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 1))
    let m1 : Mem := storedU64 m tblk tb (to' + 8 * 0) 1
    let m2 : Mem := storedU64 m1 blk1 tb (to' + 8 * 1) 0
    have hb0q : to' + 8 * 0 + 8 ≤ tblk.size := by simpa using hb0
    have hstep1 : Step ⟨env, m, parserInvalidThen, .stop⟩
        (.step ⟨env, m, .assign (parserTapeIdx 0) (.const (.int 1) .u64),
          .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.ret (some (.const (.int 1) .u64)))) .stop⟩) := Step.seq
    have hstep2 : Step ⟨env, m, .assign (parserTapeIdx 0) (.const (.int 1) .u64),
        .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 1) .u64)))) .stop⟩
        (.step ⟨env, m1,
          .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.ret (some (.const (.int 1) .u64))), .stop⟩) :=
      scalar_store_expr_step env tb to' 0 1 m tblk (.const (.int 1) .u64)
        (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 1) .u64))))
        .stop (by simp [evalExpr]) h_tape htb hb0q (by decide) hal hc0 (by decide)
    have hm1blk : m1.blocks tb = some blk1 := storedU64_blocks_same
    have hb1q : to' + 8 * 1 + 8 ≤ blk1.size := by
      simpa [blk1, Alloc.writeRange_size] using hb1
    have hc1q : blk1.canWrite (to' + 8 * 1) 8 = true := by
      simpa [blk1, Alloc.canWrite, Alloc.writeRange] using hc1
    have hstep3 : Step ⟨env, m1,
        .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 1) .u64))), .stop⟩
        (.step ⟨env, m1, .assign (parserTapeIdx 1) (.const (.int 0) .u64),
          .seq (.ret (some (.const (.int 1) .u64))) .stop⟩) := Step.seq
    have hstep4 : Step ⟨env, m1, .assign (parserTapeIdx 1) (.const (.int 0) .u64),
        .seq (.ret (some (.const (.int 1) .u64))) .stop⟩
        (.step ⟨env, m2, .ret (some (.const (.int 1) .u64)), .stop⟩) :=
      scalar_store_expr_step env tb to' 1 0 m1 blk1 (.const (.int 0) .u64)
        (.ret (some (.const (.int 1) .u64))) .stop
        (by simp [evalExpr]) h_tape hm1blk hb1q (by decide) hal hc1q (by decide)
    have hstep5 : Step ⟨env, m2, .ret (some (.const (.int 1) .u64)), .stop⟩
        (.ret (.int 1) m2) :=
      Step.retSomeResume (by simp [evalExpr]) (ResumeRet.stop env m2 (.int 1))
    have hm1load : m1.load .u64 tb to' = .ok (.int 1) :=
      storedU64_load (m := m) (blk := tblk) (b := tb) (o := to') (w := 1)
        htb hb0 hal (by decide) (by decide)
    have hm2load : m2.load .u64 tb to' = .ok (.int 1) := by
      have hd := storedU64_load_disjoint (m := m1) (blk := blk1) (b := tb)
        (o := to' + 8 * 1) (w := (0 : Int)) (c := .u64) (o' := to')
        hm1blk (Or.inl (by rw [chunk_u64_size]; exact Nat.add_le_add_left (by decide : 8 ≤ 8) _))
      rw [hd]
      exact hm1load
    have hm2load1 : m2.load .u64 tb (to' + 8) = .ok (.int 0) :=
      storedU64_load (m := m1) (blk := blk1) (b := tb) (o := to' + 8 * 1) (w := 0)
        hm1blk hb1q (by rw [Nat.add_mod, hal]) (by decide) (by decide)
    refine ⟨m2, ?_, ?_, ?_⟩
    · exact HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
        (HaltsTo.step hstep4 (HaltsTo.ret hstep5))))
    · refine ⟨?_, ?_⟩
      · simpa [twoWords, invalidHeader, Json.Abi.statusWord, Json.Abi.statusCode] using hm2load
      · simpa [twoWords, invalidHeader, Json.Abi.offsetWord] using hm2load1
    · have hf0 : jsonFrame m m tb to' 16 := scalar_jsonFrame_refl m tb to' 16
      have hf1 : jsonFrame m m1 tb to' 16 :=
        jsonFrame_store (o := to' + 8 * 0) (len := 16) (w := (1 : Int)) hf0 htb
          ⟨frame_lo to' (8 * 0), by show to' + 8 ≤ to' + 16; exact frame_hi to' 8 16 (by decide)⟩
      exact jsonFrame_store (o := to' + 8 * 1) (len := 16) (w := (0 : Int)) hf1 hm1blk
        ⟨frame_lo to' (8 * 1), by show to' + 16 ≤ to' + 16; exact frame_hi to' 16 16 (by decide)⟩


private theorem scalarLoopEnv_data (db tb : Block) (do' to' : Offset) (i n cap : Nat) :
    jsonLoopEnv db tb do' to' i n cap "data" = some (.ptr db do') := by
  simp [jsonLoopEnv, Env.update, jsonEnv, jsonParseFunc, bindArgs]

private theorem scalar_zero_cond_false (db tb : Block) (do' to' : Offset) (i j n cap : Nat)
    (m : Mem) (hj0 : j ≠ 0) :
    evalCond (scalarArmEnv db tb do' to' i j n cap) m scalarZeroCond = .ok false := by
  have hj : ((j : Int)) ≠ 0 := by omega
  have hcmp : evalExpr (scalarArmEnv db tb do' to' i j n cap) m scalarZeroCond =
      .ok (.int 0) := by
    simp [evalExpr, scalarZeroCond, scalarArmEnv_j, Val.compare, Ty.interpret, Ty.isSigned,
      Ty.bitWidth, Val.normalize, hj, hj0]
  simp [evalCond, hcmp, Val.truthy, hj]

private theorem scalar_zero_cond_true (db tb : Block) (do' to' : Offset) (i n cap : Nat)
    (m : Mem) :
    evalCond (scalarArmEnv db tb do' to' i 0 n cap) m scalarZeroCond = .ok true := by
  have hcmp : evalExpr (scalarArmEnv db tb do' to' i 0 n cap) m scalarZeroCond =
      .ok (.int 1) := by
    simp [evalExpr, scalarZeroCond, scalarArmEnv_j, Val.compare, Ty.interpret, Ty.isSigned,
      Ty.bitWidth, Val.normalize]
  simp [evalCond, hcmp, Val.truthy]

private theorem scalar_cap_cond_lt (db tb : Block) (do' to' : Offset) (i j n cap : Nat)
    (m : Mem) (hc : cap < 2 ^ 64) (h : cap < 3) :
    evalCond (scalarArmEnv db tb do' to' i j n cap) m parserCapCond = .ok true := by
  have hcmp : evalExpr (scalarArmEnv db tb do' to' i j n cap) m parserCapCond = .ok (.int 1) := by
    simp [evalExpr, parserCapCond, scalarArmEnv_cap, Val.compare, Ty.interpret, Ty.isSigned,
      Ty.bitWidth, Val.normalize, Expr.ty]
    change ((cap : Nat) : Int) % (2 ^ 64 : Int) < ((3 : Nat) : Int) % (2 ^ 64 : Int)
    rw [nat_mod_2_64 cap hc, nat_mod_2_64 3 (by decide)]
    exact_mod_cast h
  simp [evalCond, hcmp, Val.truthy]

private theorem scalar_cap_cond_ge (db tb : Block) (do' to' : Offset) (i j n cap : Nat)
    (m : Mem) (hc : cap < 2 ^ 64) (h : ¬ cap < 3) :
    evalCond (scalarArmEnv db tb do' to' i j n cap) m parserCapCond = .ok false := by
  have hcmp : evalExpr (scalarArmEnv db tb do' to' i j n cap) m parserCapCond = .ok (.int 0) := by
    simp [evalExpr, parserCapCond, scalarArmEnv_cap, Val.compare, Ty.interpret, Ty.isSigned,
      Ty.bitWidth, Val.normalize, Expr.ty]
    change ((3 : Nat) : Int) % (2 ^ 64 : Int) ≤ ((cap : Nat) : Int) % (2 ^ 64 : Int)
    rw [nat_mod_2_64 cap hc, nat_mod_2_64 3 (by decide)]
    exact_mod_cast Nat.le_of_not_lt h
  simp [evalCond, hcmp, Val.truthy]

/-- The record-writing continuation of a scalar arm: the zero test is false, the
capacity test is false, and the three tape words are written. -/
private theorem scalar_record_arm (db tb : Block) (do' to' : Offset) (i j n cap : Nat)
    (m : Mem) (tag : Nat) (kind : Json.Kind) (rest : Stmt)
    (htape : jsonTapePre m tb to' cap) (hcap64 : cap < 2 ^ 64) (hcap3 : 3 ≤ cap)
    (hj0 : j ≠ 0) (hi8 : i ≤ 8) (hj8 : j ≤ 8) (htag : tag = kindTag kind) :
    ∃ m', HaltsTo ⟨scalarArmEnv db tb do' to' i j n cap, m,
        .ite scalarZeroCond parserInvalidThen
          (.ite parserCapCond parserCapThen (scalarRecordThen tag "j")), .seq rest .stop⟩
        (.ret (.int 0) m') ∧ scalarAccept m m' tb to' kind i j := by
  have hzero := scalar_zero_cond_false db tb do' to' i j n cap m hj0
  have hcapf := scalar_cap_cond_ge db tb do' to' i j n cap m hcap64 (by omega)
  have hstep1 : Step ⟨scalarArmEnv db tb do' to' i j n cap, m,
      .ite scalarZeroCond parserInvalidThen
        (.ite parserCapCond parserCapThen (scalarRecordThen tag "j")), .seq rest .stop⟩
      (.step ⟨scalarArmEnv db tb do' to' i j n cap, m,
        .ite parserCapCond parserCapThen (scalarRecordThen tag "j"), .seq rest .stop⟩) :=
    Step.iteFalse hzero
  have hstep2 : Step ⟨scalarArmEnv db tb do' to' i j n cap, m,
      .ite parserCapCond parserCapThen (scalarRecordThen tag "j"), .seq rest .stop⟩
      (.step ⟨scalarArmEnv db tb do' to' i j n cap, m,
        scalarRecordThen tag "j", .seq rest .stop⟩) :=
    Step.iteFalse hcapf
  have htagle : tag ≤ 10 := by rw [htag]; exact kindTag_le_ten kind
  have he : ∀ (mm : Mem), evalExpr (scalarArmEnv db tb do' to' i j n cap) mm
      (.arith .add
        (.arith .add (.const (.int tag) .u64)
          (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) .u64)
        (.arith .mul (.var "j" .u64) (.const (.int 17179869184) .u64) .u64) .u64) =
      .ok (.int ((tag + i * 16 + j * 2 ^ 34 : Nat) : Int)) :=
    fun mm => scalar_record_word_eval (scalarArmEnv db tb do' to' i j n cap) mm tag i j "j"
      (scalarArmEnv_i db tb do' to' i j n cap) (scalarArmEnv_j db tb do' to' i j n cap)
      hi8 hj8 htagle
  have hw64 : ((tag + i * 16 + j * 2 ^ 34 : Nat) : Int) < 2 ^ 64 := by
    exact_mod_cast (show tag + i * 16 + j * 2 ^ 34 < 2 ^ 64 by omega)
  obtain ⟨m', hhalts, htwo, hload, hframe⟩ :=
    scalar_ok_stores (scalarArmEnv db tb do' to' i j n cap) tb to' cap m
      (.arith .add
        (.arith .add (.const (.int tag) .u64)
          (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) .u64)
        (.arith .mul (.var "j" .u64) (.const (.int 17179869184) .u64) .u64) .u64)
      (tag + i * 16 + j * 2 ^ 34) rest
      (scalarArmEnv_tape db tb do' to' i j n cap) htape hcap3 he hw64
  have hW : ((tag + i * 16 + j * 2 ^ 34 : Nat) : Int) = (encodeRecord kind i j : Int) := by
    have h1 : tag + i * 16 + j * 2 ^ 34 = encodeRecord kind i j := by
      rw [htag]
      simp [encodeRecord]
    exact congrArg (fun z : Nat => (z : Int)) h1
  refine ⟨m', HaltsTo.step hstep1 (HaltsTo.step hstep2 hhalts), ?_⟩
  refine ⟨htwo, ?_, ?_, ?_, hframe⟩
  · rw [← hW]; exact hload
  · exact decodeRecord_encodeRecord kind (by omega) (by omega)
  · rw [Json.Abi.encodeTape_length]; simp

/-- The capacity short-circuit of a scalar arm. -/
private theorem scalar_arm_capacity (db tb : Block) (do' to' : Offset) (i j n cap : Nat)
    (m : Mem) (tag : Nat) (rest : Stmt)
    (htape : jsonTapePre m tb to' cap) (hcap64 : cap < 2 ^ 64)
    (hj0 : j ≠ 0) (hcap3 : cap < 3) :
    ∃ m', HaltsTo ⟨scalarArmEnv db tb do' to' i j n cap, m,
        .ite scalarZeroCond parserInvalidThen
          (.ite parserCapCond parserCapThen (scalarRecordThen tag "j")), .seq rest .stop⟩
        (.ret (.int 4) m') ∧
      twoWords m' tb to' capacityHeader ∧ jsonFrame m m' tb to' 16 := by
  have hzero := scalar_zero_cond_false db tb do' to' i j n cap m hj0
  have hcap := scalar_cap_cond_lt db tb do' to' i j n cap m hcap64 hcap3
  have hstep1 : Step ⟨scalarArmEnv db tb do' to' i j n cap, m,
      .ite scalarZeroCond parserInvalidThen
        (.ite parserCapCond parserCapThen (scalarRecordThen tag "j")), .seq rest .stop⟩
      (.step ⟨scalarArmEnv db tb do' to' i j n cap, m,
        .ite parserCapCond parserCapThen (scalarRecordThen tag "j"), .seq rest .stop⟩) :=
    Step.iteFalse hzero
  have hstep2 : Step ⟨scalarArmEnv db tb do' to' i j n cap, m,
      .ite parserCapCond parserCapThen (scalarRecordThen tag "j"), .seq rest .stop⟩
      (.step ⟨scalarArmEnv db tb do' to' i j n cap, m,
        parserCapThen, .seq rest .stop⟩) :=
    Step.iteTrue hcap
  obtain ⟨m', hhalts, htwo, hframe⟩ :=
    scalar_cap_then_halts (scalarArmEnv db tb do' to' i j n cap) tb to' cap m rest
      (scalarArmEnv_tape db tb do' to' i j n cap) htape hcap3
  exact ⟨m', HaltsTo.step hstep1 (HaltsTo.step hstep2 hhalts), htwo, hframe⟩

/-- The refusal short-circuit of a scalar arm: the helper returned `0`. -/
private theorem scalar_arm_refuse (db tb : Block) (do' to' : Offset) (i n cap : Nat)
    (m : Mem) (tag : Nat) (rest : Stmt)
    (htape : jsonTapePre m tb to' cap) :
    ∃ m', HaltsTo ⟨scalarArmEnv db tb do' to' i 0 n cap, m,
        .ite scalarZeroCond parserInvalidThen
          (.ite parserCapCond parserCapThen (scalarRecordThen tag "j")), .seq rest .stop⟩
        (.ret (.int 1) m') ∧
      twoWords m' tb to' invalidHeader ∧ jsonFrame m m' tb to' 16 := by
  have hzero := scalar_zero_cond_true db tb do' to' i n cap m
  have hstep1 : Step ⟨scalarArmEnv db tb do' to' i 0 n cap, m,
      .ite scalarZeroCond parserInvalidThen
        (.ite parserCapCond parserCapThen (scalarRecordThen tag "j")), .seq rest .stop⟩
      (.step ⟨scalarArmEnv db tb do' to' i 0 n cap, m,
        parserInvalidThen, .seq rest .stop⟩) :=
    Step.iteTrue hzero
  obtain ⟨m', hhalts, htwo, hframe⟩ :=
    scalar_invalid_halts_rest (scalarArmEnv db tb do' to' i 0 n cap) tb to' cap m rest
      (scalarArmEnv_tape db tb do' to' i 0 n cap) htape
  exact ⟨m', HaltsTo.step hstep1 hhalts, htwo, hframe⟩

/-- The null arm's accepted branch. -/
theorem scalar_null_then (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m : Mem)
    (hpre : jsonScalarsPre [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m)
    (hlen : n ≤ 8) (hi : i ≤ n) (hws : wsPrefix m db do' 0 i)
    (hnw : wsNonWs m db do' i) (hk : i + 4 ≤ n) (hnull : jsonNullAt m db do' i)
    (hcap : 3 ≤ cap) :
    ∃ m', HaltsTo ⟨jsonLoopEnv db tb do' to' i n cap, m, scalarTail, .stop⟩
        (.ret (.int 0) m') ∧ scalarAccept m m' tb to' .null i (i + 4) := by
  obtain ⟨db₀, tb₀, do₀, to₀, n₀, cap₀, hargs, hn64, hcap64, htape, hinp⟩ := hpre
  simp only [List.cons.injEq, and_true] at hargs
  rcases hargs with ⟨e1, e2, e3, e4⟩
  injection e1 with hdb hdo
  injection e2 with h2
  have hlen_eq : n = n₀ := by exact_mod_cast h2
  injection e3 with htb hto
  injection e4 with h4
  have hcap_eq : cap = cap₀ := by exact_mod_cast h4
  subst hdb; subst hdo; subst htb; subst hto; subst hlen_eq; subst hcap_eq
  have hinb : m.inBounds db do' n = true := by
    rcases hinp with hbig | hsl
    · omega
    · exact hsl.2.1
  have hread : wsReadable m db do' n := by
    rcases hinp with hbig | hsl
    · omega
    · exact hsl.2.2
  cases hdb' : m.blocks db with
  | none => simp [Mem.inBounds, hdb'] at hinb
  | some dblk =>
    have hsize : do' + n ≤ dblk.size := by simpa [Mem.inBounds, hdb'] using hinb
    have hcond : evalCond (jsonLoopEnv db tb do' to' i n cap) m parserNullCond = .ok true :=
      json_null_cond_true db tb do' to' i n cap m dblk hdb' hinb hn64 hread hi hk hnull
    have hstep1 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m, scalarTail, .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i n cap, m,
          .ite parserNullCond parserNullThen .skip,
          .seq (.seq (.ite scalarStringCond scalarStringThen .skip)
            (.seq (.ite scalarNumberCond scalarNumberThen .skip)
              (.seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen)))
            .stop⟩) := Step.seq
    have hstep2 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m,
        .ite parserNullCond parserNullThen .skip,
        .seq (.seq (.ite scalarStringCond scalarStringThen .skip)
          (.seq (.ite scalarNumberCond scalarNumberThen .skip)
            (.seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen)))
          .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i n cap, m, parserNullThen,
          .seq (.seq (.ite scalarStringCond scalarStringThen .skip)
            (.seq (.ite scalarNumberCond scalarNumberThen .skip)
              (.seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen)))
            .stop⟩) := Step.iteTrue hcond
    have hcap' : ¬ cap < 3 := by omega
    have hcapf : evalCond (jsonLoopEnv db tb do' to' i n cap) m parserCapCond = .ok false :=
      json_cap_cond_ge db tb do' to' i n cap m hcap64 hcap'
    have hstep3 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m, parserNullThen,
        .seq (.seq (.ite scalarStringCond scalarStringThen .skip)
          (.seq (.ite scalarNumberCond scalarNumberThen .skip)
            (.seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen)))
          .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i n cap, m, parserOkThen,
          .seq (.seq (.ite scalarStringCond scalarStringThen .skip)
            (.seq (.ite scalarNumberCond scalarNumberThen .skip)
              (.seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen)))
            .stop⟩) := Step.iteFalse hcapf
    have hrec : evalExpr (jsonLoopEnv db tb do' to' i n cap) m parserRecordWord =
        .ok (.int ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int)) :=
      scalar_parser_record_word_eval (jsonLoopEnv db tb do' to' i n cap) m i
        (jsonLoopEnv_i db tb do' to' i n cap) (by omega)
    have hw64 : ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int) < 2 ^ 64 := by
      exact_mod_cast (show 6 + i * 16 + (i + 4) * 2 ^ 34 < 2 ^ 64 by omega)
    obtain ⟨m', hhalts, htwo, hload, hframe⟩ :=
      scalar_ok_stores (jsonLoopEnv db tb do' to' i n cap) tb to' cap m parserRecordWord
        (6 + i * 16 + (i + 4) * 2 ^ 34)
        (.seq (.ite scalarStringCond scalarStringThen .skip)
          (.seq (.ite scalarNumberCond scalarNumberThen .skip)
            (.seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen)))
        (jsonLoopEnv_tape db tb do' to' i n cap) htape hcap
        (fun mm => scalar_parser_record_word_eval (jsonLoopEnv db tb do' to' i n cap) mm i
          (jsonLoopEnv_i db tb do' to' i n cap) (by omega)) hw64
    have hW : ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int) =
        (encodeRecord .null i (i + 4) : Int) := by
      have h1 : 6 + i * 16 + (i + 4) * 2 ^ 34 = encodeRecord .null i (i + 4) :=
        (json_record_word_form i).symm
      exact congrArg (fun z : Nat => (z : Int)) h1
    refine ⟨m', HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3 hhalts)), ?_⟩
    refine ⟨htwo, ?_, ?_, ?_, hframe⟩
    · rw [← hW]; exact hload
    · exact decodeRecord_encodeRecord .null (by omega) (by omega)
    · rw [Json.Abi.encodeTape_length]; simp

/-- The null arm's capacity branch. -/
private theorem scalar_null_capacity (db tb : Block) (do' to' : Offset) (i n cap : Nat)
    (m : Mem)
    (hpre : jsonScalarsPre [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m)
    (hlen : n ≤ 8) (hi : i ≤ n) (hws : wsPrefix m db do' 0 i)
    (hnw : wsNonWs m db do' i) (hk : i + 4 ≤ n) (hnull : jsonNullAt m db do' i)
    (hcap : cap < 3) :
    ∃ m', HaltsTo ⟨jsonLoopEnv db tb do' to' i n cap, m, scalarTail, .stop⟩
        (.ret (.int 4) m') ∧
      twoWords m' tb to' capacityHeader ∧ jsonFrame m m' tb to' 16 := by
  obtain ⟨db₀, tb₀, do₀, to₀, n₀, cap₀, hargs, hn64, hcap64, htape, hinp⟩ := hpre
  simp only [List.cons.injEq, and_true] at hargs
  rcases hargs with ⟨e1, e2, e3, e4⟩
  injection e1 with hdb hdo
  injection e2 with h2
  have hlen_eq : n = n₀ := by exact_mod_cast h2
  injection e3 with htb hto
  injection e4 with h4
  have hcap_eq : cap = cap₀ := by exact_mod_cast h4
  subst hdb; subst hdo; subst htb; subst hto; subst hlen_eq; subst hcap_eq
  have hinb : m.inBounds db do' n = true := by
    rcases hinp with hbig | hsl
    · omega
    · exact hsl.2.1
  have hread : wsReadable m db do' n := by
    rcases hinp with hbig | hsl
    · omega
    · exact hsl.2.2
  cases hdb' : m.blocks db with
  | none => simp [Mem.inBounds, hdb'] at hinb
  | some dblk =>
    have hcond : evalCond (jsonLoopEnv db tb do' to' i n cap) m parserNullCond = .ok true :=
      json_null_cond_true db tb do' to' i n cap m dblk hdb' hinb hn64 hread hi hk hnull
    have hstep1 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m, scalarTail, .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i n cap, m,
          .ite parserNullCond parserNullThen .skip,
          .seq (.seq (.ite scalarStringCond scalarStringThen .skip)
            (.seq (.ite scalarNumberCond scalarNumberThen .skip)
              (.seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen)))
            .stop⟩) := Step.seq
    have hstep2 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m,
        .ite parserNullCond parserNullThen .skip,
        .seq (.seq (.ite scalarStringCond scalarStringThen .skip)
          (.seq (.ite scalarNumberCond scalarNumberThen .skip)
            (.seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen)))
          .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i n cap, m, parserNullThen,
          .seq (.seq (.ite scalarStringCond scalarStringThen .skip)
            (.seq (.ite scalarNumberCond scalarNumberThen .skip)
              (.seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen)))
            .stop⟩) := Step.iteTrue hcond
    have hcapc : evalCond (jsonLoopEnv db tb do' to' i n cap) m parserCapCond = .ok true :=
      json_cap_cond_lt db tb do' to' i n cap m hcap64 hcap
    have hstep3 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m, parserNullThen,
        .seq (.seq (.ite scalarStringCond scalarStringThen .skip)
          (.seq (.ite scalarNumberCond scalarNumberThen .skip)
            (.seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen)))
          .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i n cap, m, parserCapThen,
          .seq (.seq (.ite scalarStringCond scalarStringThen .skip)
            (.seq (.ite scalarNumberCond scalarNumberThen .skip)
              (.seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen)))
            .stop⟩) := Step.iteTrue hcapc
    obtain ⟨m', hhalts, htwo, hframe⟩ :=
      scalar_cap_then_halts (jsonLoopEnv db tb do' to' i n cap) tb to' cap m
        (.seq (.ite scalarStringCond scalarStringThen .skip)
          (.seq (.ite scalarNumberCond scalarNumberThen .skip)
            (.seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen)))
        (jsonLoopEnv_tape db tb do' to' i n cap) htape hcap
    exact ⟨m', HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3 hhalts)),
      htwo, hframe⟩


/-- The string helper call, with its returned end matched to the caller's bytes. -/
private theorem scalar_string_extern
    (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m : Mem) {bs : List UInt8}
    (rest : Stmt)
    (hbytes : (Assertion.bytes db do' bs).holds m) (hbslen : bs.length = n)
    (hinb : m.inBounds db do' n = true)
    (hi : i < n) (hn : n < 2 ^ 64) (hn66 : n + 6 < 2 ^ 64) (hq : bs.get? i = some 0x22) :
    ∃ (j : Nat) (m' : Mem), m' = m ∧
      Step ⟨jsonLoopEnv db tb do' to' i n cap, m,
          .extern stringKernel [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "j"),
          .seq (.ite scalarZeroCond parserInvalidThen
            (.ite parserCapCond parserCapThen (scalarRecordThen 10 "j"))) (.seq rest .stop)⟩
        (.step ⟨scalarArmEnv db tb do' to' i j n cap, m,
          .ite scalarZeroCond parserInvalidThen
            (.ite parserCapCond parserCapThen (scalarRecordThen 10 "j")), .seq rest .stop⟩) ∧
      ((∃ L, scanAhead (bs.drop (i + 1)) = some L ∧ j = i + 1 + L) ∨
       (scanAhead (bs.drop (i + 1)) = none ∧ j = 0)) := by
  have hblkE : ∃ blk : Alloc, m.blocks db = some blk ∧ do' + n ≤ blk.size := by
    cases hb : m.blocks db with
    | none => simp [Mem.inBounds, hb] at hinb
    | some blk => exact ⟨blk, rfl, by simpa [Mem.inBounds, hb] using hinb⟩
  have hargsE : evalExprs (jsonLoopEnv db tb do' to' i n cap) m
      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] =
      .ok [.ptr db do', .int (i : Int), .int (n : Int)] := by
    simp [evalExprs, evalExpr, scalarLoopEnv_data, jsonLoopEnv_i, jsonLoopEnv_n]
  have hpreGen : scanGenericPre [.ptr db do', .int (i : Int), .int (n : Int)] m :=
    ⟨bs, db, do', i, n, rfl, hbslen, hi, hn, hn66, hblkE, hbytes, hq⟩
  obtain ⟨v, mpost, hpost, hstep⟩ :=
    extern_step_ofContract (f := scanStringFunc) (c := scanGenericContract)
      (h := scanString_generic) (env := jsonLoopEnv db tb do' to' i n cap) (m := m)
      (args := [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64])
      (dest := some "j")
      (k := .seq (.ite scalarZeroCond parserInvalidThen
        (.ite parserCapCond parserCapThen (scalarRecordThen 10 "j"))) (.seq rest .stop))
      hargsE hpreGen
  obtain ⟨bs', b', o', start', n', hargsP, hscanPost, hbytesP⟩ := hpost
  simp only [List.cons.injEq, and_true] at hargsP
  obtain ⟨e1, e2, e3⟩ := hargsP
  injection e1 with hb ho
  injection e2 with h2
  injection e3 with h3
  subst hb; subst ho
  have hst : i = start' := by exact_mod_cast h2
  have hnn : n = n' := by exact_mod_cast h3
  subst hst; subst hnn
  obtain ⟨bP, oP, startP, nP, hargsP2, hlenP, hcase⟩ := hscanPost
  simp only [List.cons.injEq, and_true] at hargsP2
  obtain ⟨f1, f2, f3⟩ := hargsP2
  injection f1 with hbP hoP
  injection f2 with hstP
  injection f3 with hnP
  subst hbP; subst hoP
  have hstP' : i = startP := by exact_mod_cast hstP
  have hnP' : n = nP := by exact_mod_cast hnP
  subst hstP'; subst hnP'
  have hbs' : bs' = bs := bytes_unique hlenP hbslen hbytesP hbytes
  rw [hbs'] at hcase
  rcases hcase with ⟨L, hscan, hv, hm⟩ | ⟨hscan, hv, hm⟩
  · refine ⟨i + 1 + L, m, rfl, ?_, Or.inl ⟨L, hscan, rfl⟩⟩
    simpa [finish, bindDest, scalarArmEnv, stringKernel, hv, hm] using hstep
  · refine ⟨0, m, rfl, ?_, Or.inr ⟨hscan, rfl⟩⟩
    simpa [finish, bindDest, scalarArmEnv, stringKernel, hv, hm] using hstep

/-- The number helper call, with its returned end matched to the caller's bytes. -/
private theorem scalar_number_extern
    (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m : Mem) {bs : List UInt8}
    (rest : Stmt)
    (hbytes : (Assertion.bytes db do' bs).holds m) (hbslen : bs.length = n)
    (hinb : m.inBounds db do' n = true) (hn8 : n ≤ 8)
    (hi : i < n) (hn : n < 2 ^ 64)
    (hstart : bs.get? i = some 0x2D ∨
      ∃ d : UInt8, bs.get? i = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57) :
    ∃ (j : Nat) (m' : Mem), m' = m ∧
      Step ⟨jsonLoopEnv db tb do' to' i n cap, m,
          .extern rfcNumberKernel [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64]
            (some "j"),
          .seq (.ite scalarZeroCond parserInvalidThen
            (.ite parserCapCond parserCapThen (scalarRecordThen 9 "j"))) (.seq rest .stop)⟩
        (.step ⟨scalarArmEnv db tb do' to' i j n cap, m,
          .ite scalarZeroCond parserInvalidThen
            (.ite parserCapCond parserCapThen (scalarRecordThen 9 "j")), .seq rest .stop⟩) ∧
      j = rfcEnd bs i := by
  have hblkE : ∃ blk : Alloc, m.blocks db = some blk ∧ do' + n ≤ blk.size := by
    cases hb : m.blocks db with
    | none => simp [Mem.inBounds, hb] at hinb
    | some blk => exact ⟨blk, rfl, by simpa [Mem.inBounds, hb] using hinb⟩
  have hargsE : evalExprs (jsonLoopEnv db tb do' to' i n cap) m
      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] =
      .ok [.ptr db do', .int (i : Int), .int (n : Int)] := by
    simp [evalExprs, evalExpr, scalarLoopEnv_data, jsonLoopEnv_i, jsonLoopEnv_n]
  have hpreGen : rfcNumberGenericPre [.ptr db do', .int (i : Int), .int (n : Int)] m :=
    ⟨bs, db, do', i, n, rfl, hbslen, hi, hn, hn8, hbytes, hstart⟩
  obtain ⟨v, mpost, hpost, hstep⟩ :=
    extern_step_ofContract (f := rfcNumberFunc) (c := rfcNumberGenericContract)
      (h := rfcNumber_generic) (env := jsonLoopEnv db tb do' to' i n cap) (m := m)
      (args := [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64])
      (dest := some "j")
      (k := .seq (.ite scalarZeroCond parserInvalidThen
        (.ite parserCapCond parserCapThen (scalarRecordThen 9 "j"))) (.seq rest .stop))
      hargsE hpreGen
  obtain ⟨bs', b', o', i', n', hargsP, hnumPost, hbytesP⟩ := hpost
  simp only [List.cons.injEq, and_true] at hargsP
  obtain ⟨e1, e2, e3⟩ := hargsP
  injection e1 with hb ho
  injection e2 with h2
  injection e3 with h3
  subst hb; subst ho
  have hi' : i = i' := by exact_mod_cast h2
  have hn' : n = n' := by exact_mod_cast h3
  subst hi'; subst hn'
  obtain ⟨bP, oP, iP, nP, hargsP2, hlenP, hmPost, hv⟩ := hnumPost
  simp only [List.cons.injEq, and_true] at hargsP2
  obtain ⟨f1, f2, f3⟩ := hargsP2
  injection f1 with hbP hoP
  injection f2 with hiP
  injection f3 with hnP
  subst hbP; subst hoP
  have hiP' : i = iP := by exact_mod_cast hiP
  have hnP' : n = nP := by exact_mod_cast hnP
  subst hiP'; subst hnP'
  have hbs' : bs' = bs := bytes_unique hlenP hbslen hbytesP hbytes
  rw [hbs'] at hv
  refine ⟨rfcEnd bs i, m, rfl, ?_, rfl⟩
  simpa [finish, bindDest, scalarArmEnv, rfcNumberKernel, hv, hmPost] using hstep

/-- The literal helper call; its post already speaks about the heap's cells. -/
private theorem scalar_literal_extern
    (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m : Mem)
    (rest : Stmt)
    (hinb : m.inBounds db do' n = true)
    (hcellAll : ∀ k, k < n → ∃ c : UInt8, m.cell? db (do' + k) = some (.byte c))
    (hn8 : n ≤ 8) (hi : i ≤ n) (hn : n < 2 ^ 64) :
    ∃ (j : Nat) (m' : Mem), m' = m ∧
      Step ⟨jsonLoopEnv db tb do' to' i n cap, m,
          .extern literalKernel [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64]
            (some "j"),
          .seq (.ite scalarZeroCond parserInvalidThen
            (.ite parserCapCond parserCapThen
              (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                (scalarRecordThen 8 "j")))) (.seq rest .stop)⟩
        (.step ⟨scalarArmEnv db tb do' to' i j n cap, m,
          .ite scalarZeroCond parserInvalidThen
            (.ite parserCapCond parserCapThen
              (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                (scalarRecordThen 8 "j"))), .seq rest .stop⟩) ∧
      j = literalResult m db do' i n := by
  have hi5 : i + 5 < 2 ^ 64 := by omega
  have hargsE : evalExprs (jsonLoopEnv db tb do' to' i n cap) m
      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] =
      .ok [.ptr db do', .int (i : Int), .int (n : Int)] := by
    simp [evalExprs, evalExpr, scalarLoopEnv_data, jsonLoopEnv_i, jsonLoopEnv_n]
  have hpreGen : literalPre [.ptr db do', .int (i : Int), .int (n : Int)] m :=
    ⟨db, do', i, n, rfl, hi, hn, hi5, hinb, hcellAll⟩
  obtain ⟨v, mpost, hpost, hstep⟩ :=
    extern_step_ofContract (f := literalFunc) (c := literalContract)
      (h := literal_totalCorrect) (env := jsonLoopEnv db tb do' to' i n cap) (m := m)
      (args := [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64])
      (dest := some "j")
      (k := .seq (.ite scalarZeroCond parserInvalidThen
        (.ite parserCapCond parserCapThen
          (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
            (scalarRecordThen 8 "j")))) (.seq rest .stop))
      hargsE hpreGen
  obtain ⟨b', o', i', n', hargsP, hiP, hnP, hv, hm⟩ := hpost
  simp only [List.cons.injEq, and_true] at hargsP
  obtain ⟨e1, e2, e3⟩ := hargsP
  injection e1 with hb ho
  injection e2 with h2
  injection e3 with h3
  subst hb; subst ho
  have hi' : i = i' := by exact_mod_cast h2
  have hn' : n = n' := by exact_mod_cast h3
  subst hi'; subst hn'
  refine ⟨literalResult m db do' i n, m, rfl, ?_, rfl⟩
  simpa [finish, bindDest, scalarArmEnv, literalKernel, hv, hm] using hstep


/-- The literal arm's refusal continuation. -/
private theorem scalar_literal_refuse (db tb : Block) (do' to' : Offset) (i n cap : Nat)
    (m : Mem) (rest : Stmt) (htape : jsonTapePre m tb to' cap) :
    ∃ m', HaltsTo ⟨scalarArmEnv db tb do' to' i 0 n cap, m,
        .ite scalarZeroCond parserInvalidThen
          (.ite parserCapCond parserCapThen
            (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
              (scalarRecordThen 8 "j"))), .seq rest .stop⟩
        (.ret (.int 1) m') ∧
      twoWords m' tb to' invalidHeader ∧ jsonFrame m m' tb to' 16 := by
  have hzero := scalar_zero_cond_true db tb do' to' i n cap m
  have hstep : Step ⟨scalarArmEnv db tb do' to' i 0 n cap, m,
      .ite scalarZeroCond parserInvalidThen
        (.ite parserCapCond parserCapThen
          (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
            (scalarRecordThen 8 "j"))), .seq rest .stop⟩
      (.step ⟨scalarArmEnv db tb do' to' i 0 n cap, m,
        parserInvalidThen, .seq rest .stop⟩) := Step.iteTrue hzero
  obtain ⟨m', hhalts, htwo, hframe⟩ :=
    scalar_invalid_halts_rest (scalarArmEnv db tb do' to' i 0 n cap) tb to' cap m rest
      (scalarArmEnv_tape db tb do' to' i 0 n cap) htape
  exact ⟨m', HaltsTo.step hstep hhalts, htwo, hframe⟩

/-- The literal arm's capacity continuation. -/
private theorem scalar_literal_capacity (db tb : Block) (do' to' : Offset) (i j n cap : Nat)
    (m : Mem) (rest : Stmt) (htape : jsonTapePre m tb to' cap) (hcap64 : cap < 2 ^ 64)
    (hj0 : j ≠ 0) (hcap3 : cap < 3) :
    ∃ m', HaltsTo ⟨scalarArmEnv db tb do' to' i j n cap, m,
        .ite scalarZeroCond parserInvalidThen
          (.ite parserCapCond parserCapThen
            (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
              (scalarRecordThen 8 "j"))), .seq rest .stop⟩
        (.ret (.int 4) m') ∧
      twoWords m' tb to' capacityHeader ∧ jsonFrame m m' tb to' 16 := by
  have hzero := scalar_zero_cond_false db tb do' to' i j n cap m hj0
  have hcap := scalar_cap_cond_lt db tb do' to' i j n cap m hcap64 hcap3
  have hstep1 : Step ⟨scalarArmEnv db tb do' to' i j n cap, m,
      .ite scalarZeroCond parserInvalidThen
        (.ite parserCapCond parserCapThen
          (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
            (scalarRecordThen 8 "j"))), .seq rest .stop⟩
      (.step ⟨scalarArmEnv db tb do' to' i j n cap, m,
        .ite parserCapCond parserCapThen
          (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
            (scalarRecordThen 8 "j")), .seq rest .stop⟩) := Step.iteFalse hzero
  have hstep2 : Step ⟨scalarArmEnv db tb do' to' i j n cap, m,
      .ite parserCapCond parserCapThen
        (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
          (scalarRecordThen 8 "j")), .seq rest .stop⟩
      (.step ⟨scalarArmEnv db tb do' to' i j n cap, m, parserCapThen, .seq rest .stop⟩) :=
    Step.iteTrue hcap
  obtain ⟨m', hhalts, htwo, hframe⟩ :=
    scalar_cap_then_halts (scalarArmEnv db tb do' to' i j n cap) tb to' cap m rest
      (scalarArmEnv_tape db tb do' to' i j n cap) htape hcap3
  exact ⟨m', HaltsTo.step hstep1 (HaltsTo.step hstep2 hhalts), htwo, hframe⟩

/-- Three record stores from the record statement itself. -/
private theorem scalar_record_halts (env : Env) (tb : Block) (to' : Offset)
    (cap i j : Nat) (m : Mem) (tag : Nat) (kind : Json.Kind) (rest : Stmt)
    (h_i : env "i" = some (.int (i : Int)))
    (h_j : env "j" = some (.int (j : Int)))
    (h_tape : env "tape" = some (.ptr tb to'))
    (htape : jsonTapePre m tb to' cap) (hcap3 : 3 ≤ cap)
    (hi8 : i ≤ 8) (hj8 : j ≤ 8) (htag : tag = kindTag kind) :
    ∃ m', HaltsTo ⟨env, m, scalarRecordThen tag "j", .seq rest .stop⟩
        (.ret (.int 0) m') ∧ scalarAccept m m' tb to' kind i j := by
  have htagle : tag ≤ 10 := by rw [htag]; exact kindTag_le_ten kind
  have he : ∀ (mm : Mem), evalExpr env mm
      (.arith .add
        (.arith .add (.const (.int tag) .u64)
          (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) .u64)
        (.arith .mul (.var "j" .u64) (.const (.int 17179869184) .u64) .u64) .u64) =
      .ok (.int ((tag + i * 16 + j * 2 ^ 34 : Nat) : Int)) :=
    fun mm => scalar_record_word_eval env mm tag i j "j" h_i h_j hi8 hj8 htagle
  have hw64 : ((tag + i * 16 + j * 2 ^ 34 : Nat) : Int) < 2 ^ 64 := by
    exact_mod_cast (show tag + i * 16 + j * 2 ^ 34 < 2 ^ 64 by omega)
  obtain ⟨m', hhalts, htwo, hload, hframe⟩ :=
    scalar_ok_stores env tb to' cap m
      (.arith .add
        (.arith .add (.const (.int tag) .u64)
          (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) .u64)
        (.arith .mul (.var "j" .u64) (.const (.int 17179869184) .u64) .u64) .u64)
      (tag + i * 16 + j * 2 ^ 34) rest
      h_tape htape hcap3 he hw64
  have hW : ((tag + i * 16 + j * 2 ^ 34 : Nat) : Int) = (encodeRecord kind i j : Int) := by
    have h1 : tag + i * 16 + j * 2 ^ 34 = encodeRecord kind i j := by
      rw [htag]
      simp [encodeRecord]
    exact congrArg (fun z : Nat => (z : Int)) h1
  refine ⟨m', hhalts, ?_⟩
  refine ⟨htwo, ?_, ?_, ?_, hframe⟩
  · rw [← hW]; exact hload
  · exact decodeRecord_encodeRecord kind (by omega) (by omega)
  · rw [Json.Abi.encodeTape_length]; simp

/-- The literal arm's `true` record continuation. -/
private theorem scalar_literal_true_record (db tb : Block) (do' to' : Offset)
    (i j n cap : Nat) (m : Mem) (blk : Alloc) (rest : Stmt)
    (h_blk : m.blocks db = some blk)
    (h_data : scalarArmEnv db tb do' to' i j n cap "data" = some (.ptr db do'))
    (h_i : scalarArmEnv db tb do' to' i j n cap "i" = some (.int (i : Int)))
    (hbnd : do' + i + 1 ≤ blk.size)
    (hload : m.load .u8 db (do' + i) = .ok (.int 116))
    (htape : jsonTapePre m tb to' cap) (hcap64 : cap < 2 ^ 64)
    (hj0 : j ≠ 0) (hcap3 : 3 ≤ cap) (hi8 : i ≤ 8) (hj8 : j ≤ 8) :
    ∃ m', HaltsTo ⟨scalarArmEnv db tb do' to' i j n cap, m,
        .ite scalarZeroCond parserInvalidThen
          (.ite parserCapCond parserCapThen
            (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
              (scalarRecordThen 8 "j"))), .seq rest .stop⟩
        (.ret (.int 0) m') ∧ scalarAccept m m' tb to' .boolTrue i j := by
  have hzero := scalar_zero_cond_false db tb do' to' i j n cap m hj0
  have hcapf := scalar_cap_cond_ge db tb do' to' i j n cap m hcap64 (by omega)
  have hbt : evalCond (scalarArmEnv db tb do' to' i j n cap) m (scalarByteIs 0 116) =
      .ok true := by
    have h := scalar_byte_expr_eq (scalarArmEnv db tb do' to' i j n cap) m blk db do' i 116
      116 h_blk h_data h_i (by omega) hbnd hload
    simp [evalCond, h, Val.truthy]
  have hstep1 : Step ⟨scalarArmEnv db tb do' to' i j n cap, m,
      .ite scalarZeroCond parserInvalidThen
        (.ite parserCapCond parserCapThen
          (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
            (scalarRecordThen 8 "j"))), .seq rest .stop⟩
      (.step ⟨scalarArmEnv db tb do' to' i j n cap, m,
        .ite parserCapCond parserCapThen
          (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
            (scalarRecordThen 8 "j")), .seq rest .stop⟩) := Step.iteFalse hzero
  have hstep2 : Step ⟨scalarArmEnv db tb do' to' i j n cap, m,
      .ite parserCapCond parserCapThen
        (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
          (scalarRecordThen 8 "j")), .seq rest .stop⟩
      (.step ⟨scalarArmEnv db tb do' to' i j n cap, m,
        .ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
          (scalarRecordThen 8 "j"), .seq rest .stop⟩) := Step.iteFalse hcapf
  have hstep3 : Step ⟨scalarArmEnv db tb do' to' i j n cap, m,
      .ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
        (scalarRecordThen 8 "j"), .seq rest .stop⟩
      (.step ⟨scalarArmEnv db tb do' to' i j n cap, m,
        scalarRecordThen 7 "j", .seq rest .stop⟩) := Step.iteTrue hbt
  obtain ⟨m', hhalts, hacc⟩ :=
    scalar_record_halts (scalarArmEnv db tb do' to' i j n cap) tb to' cap i j m 7 .boolTrue rest
      (scalarArmEnv_i db tb do' to' i j n cap) (scalarArmEnv_j db tb do' to' i j n cap)
      (scalarArmEnv_tape db tb do' to' i j n cap) htape hcap3 hi8 hj8 rfl
  exact ⟨m', HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3 hhalts)), hacc⟩

/-- The literal arm's `false` record continuation. -/
private theorem scalar_literal_false_record (db tb : Block) (do' to' : Offset)
    (i j n cap : Nat) (m : Mem) (blk : Alloc) (rest : Stmt)
    (h_blk : m.blocks db = some blk)
    (h_data : scalarArmEnv db tb do' to' i j n cap "data" = some (.ptr db do'))
    (h_i : scalarArmEnv db tb do' to' i j n cap "i" = some (.int (i : Int)))
    (hbnd : do' + i + 1 ≤ blk.size)
    (hload : m.load .u8 db (do' + i) = .ok (.int 102))
    (htape : jsonTapePre m tb to' cap) (hcap64 : cap < 2 ^ 64)
    (hj0 : j ≠ 0) (hcap3 : 3 ≤ cap) (hi8 : i ≤ 8) (hj8 : j ≤ 8) :
    ∃ m', HaltsTo ⟨scalarArmEnv db tb do' to' i j n cap, m,
        .ite scalarZeroCond parserInvalidThen
          (.ite parserCapCond parserCapThen
            (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
              (scalarRecordThen 8 "j"))), .seq rest .stop⟩
        (.ret (.int 0) m') ∧ scalarAccept m m' tb to' .boolFalse i j := by
  have hzero := scalar_zero_cond_false db tb do' to' i j n cap m hj0
  have hcapf := scalar_cap_cond_ge db tb do' to' i j n cap m hcap64 (by omega)
  have hbf : evalCond (scalarArmEnv db tb do' to' i j n cap) m (scalarByteIs 0 116) =
      .ok false := by
    have h := scalar_byte_expr_eq (scalarArmEnv db tb do' to' i j n cap) m blk db do' i 116
      102 h_blk h_data h_i (by omega) hbnd hload
    simp [evalCond, h, Val.truthy]
  have hstep1 : Step ⟨scalarArmEnv db tb do' to' i j n cap, m,
      .ite scalarZeroCond parserInvalidThen
        (.ite parserCapCond parserCapThen
          (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
            (scalarRecordThen 8 "j"))), .seq rest .stop⟩
      (.step ⟨scalarArmEnv db tb do' to' i j n cap, m,
        .ite parserCapCond parserCapThen
          (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
            (scalarRecordThen 8 "j")), .seq rest .stop⟩) := Step.iteFalse hzero
  have hstep2 : Step ⟨scalarArmEnv db tb do' to' i j n cap, m,
      .ite parserCapCond parserCapThen
        (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
          (scalarRecordThen 8 "j")), .seq rest .stop⟩
      (.step ⟨scalarArmEnv db tb do' to' i j n cap, m,
        .ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
          (scalarRecordThen 8 "j"), .seq rest .stop⟩) := Step.iteFalse hcapf
  have hstep3 : Step ⟨scalarArmEnv db tb do' to' i j n cap, m,
      .ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
        (scalarRecordThen 8 "j"), .seq rest .stop⟩
      (.step ⟨scalarArmEnv db tb do' to' i j n cap, m,
        scalarRecordThen 8 "j", .seq rest .stop⟩) := Step.iteFalse hbf
  obtain ⟨m', hhalts, hacc⟩ :=
    scalar_record_halts (scalarArmEnv db tb do' to' i j n cap) tb to' cap i j m 8 .boolFalse rest
      (scalarArmEnv_i db tb do' to' i j n cap) (scalarArmEnv_j db tb do' to' i j n cap)
      (scalarArmEnv_tape db tb do' to' i j n cap) htape hcap3 hi8 hj8 rfl
  exact ⟨m', HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3 hhalts)), hacc⟩
/-- The too-long-input branch: two tape words and the `2` return. -/
private theorem scalar_limit_halts (db tb : Block) (do' to' : Offset) (n cap : Nat)
    (m : Mem) (htape : jsonTapePre m tb to' cap) (h8 : 8 < n) (hn : n < 2 ^ 64) :
    ∃ m', HaltsTo ⟨jsonLoopEnv db tb do' to' 0 n cap, m, parserLimitThen,
        .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩
        (.ret (.int 2) m') ∧ twoWords m' tb to' tooLongHeader ∧ jsonFrame m m' tb to' 16 := by
  cases htb : m.blocks tb with
  | none => simp [jsonTapePre, Mem.inBounds, htb] at htape
  | some tblk =>
    obtain ⟨hal, hin0, hw0, hin1, hw1, -⟩ := htape
    have hb0 : to' + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin0
    have hc0 : tblk.canWrite to' 8 = true := by simpa [Mem.writable, htb] using hw0
    have hb1 : (to' + 8) + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin1
    have hc1 : tblk.canWrite (to' + 8) 8 = true := by simpa [Mem.writable, htb] using hw1
    let blk1 : Alloc := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2))
    let m1 : Mem := storedU64 m tblk tb (to' + 8 * 0) 2
    let m2 : Mem := storedU64 m1 blk1 tb (to' + 8 * 1) 0
    have hb0q : to' + 8 * 0 + 8 ≤ tblk.size := by simpa using hb0
    have hstep1 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m, parserLimitThen,
        .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
          .assign (parserTapeIdx 0) (.const (.int 2) .u64),
          .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.ret (some (.const (.int 2) .u64))))
            (.seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop)⟩) := Step.seq
    have hstep2 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
        .assign (parserTapeIdx 0) (.const (.int 2) .u64),
        .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 2) .u64))))
          (.seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop)⟩
        (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m1,
          .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.ret (some (.const (.int 2) .u64))),
          .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩) :=
      scalar_store_expr_step (jsonLoopEnv db tb do' to' 0 n cap) tb to' 0 2 m tblk
        (.const (.int 2) .u64)
        (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 2) .u64))))
        (.seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop)
        (by simp [evalExpr]) (jsonLoopEnv_tape db tb do' to' 0 n cap) htb hb0q (by decide) hal hc0
        (by decide)
    have hm1blk : m1.blocks tb = some blk1 := storedU64_blocks_same
    have hb1q : to' + 8 * 1 + 8 ≤ blk1.size := by
      simpa [blk1, Alloc.writeRange_size] using hb1
    have hc1q : blk1.canWrite (to' + 8 * 1) 8 = true := by
      simpa [blk1, Alloc.canWrite, Alloc.writeRange] using hc1
    have hstep3 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m1,
        .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 2) .u64))),
        .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m1,
          .assign (parserTapeIdx 1) (.const (.int 0) .u64),
          .seq (.ret (some (.const (.int 2) .u64)))
            (.seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop)⟩) := Step.seq
    have hstep4 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m1,
        .assign (parserTapeIdx 1) (.const (.int 0) .u64),
        .seq (.ret (some (.const (.int 2) .u64)))
          (.seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop)⟩
        (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m2,
          .ret (some (.const (.int 2) .u64)),
          .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩) :=
      scalar_store_expr_step (jsonLoopEnv db tb do' to' 0 n cap) tb to' 1 0 m1 blk1
        (.const (.int 0) .u64) (.ret (some (.const (.int 2) .u64)))
        (.seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop)
        (by simp [evalExpr]) (jsonLoopEnv_tape db tb do' to' 0 n cap) hm1blk hb1q (by decide) hal
        hc1q (by decide)
    have hstep5 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m2,
        .ret (some (.const (.int 2) .u64)),
        .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩
        (.ret (.int 2) m2) :=
      Step.retSomeResume (by simp [evalExpr])
        (ResumeRet.seq (ResumeRet.stop _ _ (.int 2)))
    have hm1load : m1.load .u64 tb to' = .ok (.int 2) :=
      storedU64_load (m := m) (blk := tblk) (b := tb) (o := to') (w := 2)
        htb hb0 hal (by decide) (by decide)
    have hm2load : m2.load .u64 tb to' = .ok (.int 2) := by
      have hd := storedU64_load_disjoint (m := m1) (blk := blk1) (b := tb)
        (o := to' + 8 * 1) (w := (0 : Int)) (c := .u64) (o' := to')
        hm1blk (Or.inl (by rw [chunk_u64_size]; exact Nat.add_le_add_left (by decide : 8 ≤ 8) _))
      rw [hd]
      exact hm1load
    have hm2load1 : m2.load .u64 tb (to' + 8) = .ok (.int 0) :=
      storedU64_load (m := m1) (blk := blk1) (b := tb) (o := to' + 8 * 1) (w := 0)
        hm1blk hb1q (by rw [Nat.add_mod, hal]) (by decide) (by decide)
    refine ⟨m2, ?_, ?_, ?_⟩
    · exact HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
        (HaltsTo.step hstep4 (HaltsTo.ret hstep5))))
    · refine ⟨?_, ?_⟩
      · simpa [twoWords, tooLongHeader, Json.Abi.statusWord, Json.Abi.statusCode] using hm2load
      · simpa [twoWords, tooLongHeader, Json.Abi.offsetWord] using hm2load1
    · have hf0 : jsonFrame m m tb to' 16 := scalar_jsonFrame_refl m tb to' 16
      have hf1 : jsonFrame m m1 tb to' 16 :=
        jsonFrame_store (o := to' + 8 * 0) (len := 16) (w := (2 : Int)) hf0 htb
          ⟨frame_lo to' (8 * 0), by show to' + 8 ≤ to' + 16; exact frame_hi to' 8 16 (by decide)⟩
      exact jsonFrame_store (o := to' + 8 * 1) (len := 16) (w := (0 : Int)) hf1 hm1blk
        ⟨frame_lo to' (8 * 1), by show to' + 16 ≤ to' + 16; exact frame_hi to' 16 16 (by decide)⟩

/-- A string-prefixed scalar value runs the whole tail and records the string. -/
theorem scalar_string_then {db tb : Block} {do' to' : Offset} {i cap : Nat} {m : Mem}
    {bs : List UInt8} {L : Nat}
    (hpre : jsonScalarsPre [.ptr db do', .int (bs.length : Int), .ptr tb to',
      .int (cap : Int)] m)
    (hlen : bs.length ≤ 8)
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hq : bs.get? i = some 0x22)
    (hscan : scanAhead (bs.drop (i + 1)) = some L)
    (hspan : i + 1 + L ≤ bs.length)
    (hcap : 3 ≤ cap) :
    ∃ m', HaltsTo ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, scalarTail, .stop⟩
        (.ret (.int 0) m') ∧
      scalarAccept m m' tb to' .string i (i + 1 + L) := by
  obtain ⟨db₀, tb₀, do₀, to₀, n₀, cap₀, hargs, hn64, hcap64, htape, hinp⟩ := hpre
  simp only [List.cons.injEq, and_true] at hargs
  rcases hargs with ⟨e1, e2, e3, e4⟩
  injection e1 with hdb hdo
  injection e2 with h2
  have hlen_eq : bs.length = n₀ := by exact_mod_cast h2
  injection e3 with htb hto
  injection e4 with h4
  have hcap_eq : cap = cap₀ := by exact_mod_cast h4
  subst hdb; subst hdo; subst htb; subst hto; subst hlen_eq; subst hcap_eq
  have hinb : m.inBounds db do' bs.length = true := by
    rcases hinp with hbig | hsl
    · omega
    · exact hsl.2.1
  have hread : wsReadable m db do' bs.length := by
    rcases hinp with hbig | hsl
    · omega
    · exact hsl.2.2
  have hn : bs.length < 2 ^ 64 := by omega
  have hi : i < bs.length := get?_some_lt hq
  let R3 : Stmt := .seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen
  let R2 : Stmt := .seq (.ite scalarNumberCond scalarNumberThen .skip) R3
  let R1 : Stmt := .seq (.ite scalarStringCond scalarStringThen .skip) R2
  cases hdb' : m.blocks db with
  | none => simp [Mem.inBounds, hdb'] at hinb
  | some dblk =>
    have hsize : do' + bs.length ≤ dblk.size := by simpa [Mem.inBounds, hdb'] using hinb
    have hbnd : do' + i + 1 ≤ dblk.size := by
      have h1 : i + 1 ≤ bs.length := by omega
      exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
    have hcellBs : m.cell? db (do' + i) = some (.byte 0x22) := by
      have hget := hbytes i hi
      have hq' : bs[i]? = some 0x22 := by simpa [List.get?] using hq
      have hbyte : bs.get ⟨i, hi⟩ = 0x22 := by
        rw [List.getElem?_eq_getElem hi] at hq'
        exact Option.some.inj hq'
      rw [hbyte] at hget
      exact hget
    obtain ⟨x, hxload⟩ := hread i hi
    have hcx := scalar_load_byte hxload hcellBs
    have hx34 : x = 34 := by rw [← hcx]; decide
    have hload34 : m.load .u8 db (do' + i) = .ok (.int 34) := by
      rw [hxload, ← hx34]
    have hnotnull : ¬ (i + 4 ≤ bs.length ∧ jsonNullAt m db do' i) := by
      intro h
      have h110 : m.load .u8 db (do' + i) = .ok (.int 110) := h.2.1
      rw [hload34] at h110
      injection h110 with hc
      exact absurd hc (by decide)
    have hnullfalse : evalCond (jsonLoopEnv db tb do' to' i bs.length cap) m parserNullCond =
        .ok false :=
      json_null_cond_false db tb do' to' i bs.length cap m dblk hdb' hinb hn hread
        (by omega) (by omega) hnotnull
    have hstrcond : evalCond (jsonLoopEnv db tb do' to' i bs.length cap) m scalarStringCond =
        .ok true :=
      scalar_string_cond_true (jsonLoopEnv db tb do' to' i bs.length cap) m dblk db do' i
        bs.length hdb' (scalarLoopEnv_data db tb do' to' i bs.length cap)
        (jsonLoopEnv_i db tb do' to' i bs.length cap)
        (jsonLoopEnv_n db tb do' to' i bs.length cap)
        (by omega) hn hi hbnd hload34
    have hstepA : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, scalarTail, .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .ite parserNullCond parserNullThen .skip, .seq R1 .stop⟩) := Step.seq
    have hstepB : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
        .ite parserNullCond parserNullThen .skip, .seq R1 .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .skip, .seq R1 .stop⟩) := Step.iteFalse hnullfalse
    have hstepC : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
        .skip, .seq R1 .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R1, .stop⟩) :=
      Step.skip (Resume.seq _ _ _ _)
    have hstepD : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R1, .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .ite scalarStringCond scalarStringThen .skip, .seq R2 .stop⟩) := Step.seq
    have hstepE : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
        .ite scalarStringCond scalarStringThen .skip, .seq R2 .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          scalarStringThen, .seq R2 .stop⟩) := Step.iteTrue hstrcond
    have hstepF : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
        scalarStringThen, .seq R2 .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .extern stringKernel [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64]
            (some "j"),
          .seq (.ite scalarZeroCond parserInvalidThen
            (.ite parserCapCond parserCapThen (scalarRecordThen 10 "j")))
            (.seq R2 .stop)⟩) := Step.seq
    obtain ⟨j, m', hm', hextern, hcase⟩ :=
      scalar_string_extern db tb do' to' i bs.length cap m R2 hbytes rfl hinb hi hn (by omega) hq
    rcases hcase with ⟨L', hscan', hj⟩ | ⟨hscan', -⟩
    · have hL : L' = L := by
        rw [hscan'] at hscan
        exact Option.some.inj hscan
      subst L'
      have hj0 : j ≠ 0 := by omega
      obtain ⟨m'', hhalts, hacc⟩ :=
        scalar_record_arm db tb do' to' i (i + 1 + L) bs.length cap m 10 .string R2
          htape hcap64 hcap (by omega) (by omega) (by omega) rfl
      have hextern' : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .extern stringKernel [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64]
            (some "j"),
          .seq (.ite scalarZeroCond parserInvalidThen
            (.ite parserCapCond parserCapThen (scalarRecordThen 10 "j")))
            (.seq R2 .stop)⟩
          (.step ⟨scalarArmEnv db tb do' to' i (i + 1 + L) bs.length cap, m,
            .ite scalarZeroCond parserInvalidThen
              (.ite parserCapCond parserCapThen (scalarRecordThen 10 "j")),
            .seq R2 .stop⟩) := by
        simpa [hj, hm'] using hextern
      refine ⟨m'', ?_, hacc⟩
      exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
        (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
          (HaltsTo.step hextern' hhalts))))))
    · exfalso
      rw [hscan'] at hscan
      exact absurd hscan (by simp)

/-- A number-prefixed scalar value runs the whole tail and records the number. -/
theorem scalar_number_then {db tb : Block} {do' to' : Offset} {i cap : Nat} {m : Mem}
    {bs : List UInt8}
    (hpre : jsonScalarsPre [.ptr db do', .int (bs.length : Int), .ptr tb to',
      .int (cap : Int)] m)
    (hlen : bs.length ≤ 8)
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hstart : bs.get? i = some 0x2D ∨
      ∃ d : UInt8, bs.get? i = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57)
    (hnum : RfcNumber (runOf bs i) = true)
    (hcap : 3 ≤ cap) :
    ∃ m', HaltsTo ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, scalarTail, .stop⟩
        (.ret (.int 0) m') ∧
      scalarAccept m m' tb to' .number i (scalarEnd bs i) := by
  obtain ⟨db₀, tb₀, do₀, to₀, n₀, cap₀, hargs, hn64, hcap64, htape, hinp⟩ := hpre
  simp only [List.cons.injEq, and_true] at hargs
  rcases hargs with ⟨e1, e2, e3, e4⟩
  injection e1 with hdb hdo
  injection e2 with h2
  have hlen_eq : bs.length = n₀ := by exact_mod_cast h2
  injection e3 with htb hto
  injection e4 with h4
  have hcap_eq : cap = cap₀ := by exact_mod_cast h4
  subst hdb; subst hdo; subst htb; subst hto; subst hlen_eq; subst hcap_eq
  have hinb : m.inBounds db do' bs.length = true := by
    rcases hinp with hbig | hsl
    · omega
    · exact hsl.2.1
  have hread : wsReadable m db do' bs.length := by
    rcases hinp with hbig | hsl
    · omega
    · exact hsl.2.2
  have hn : bs.length < 2 ^ 64 := by omega
  have hi : i < bs.length := by
    rcases hstart with h | ⟨d, h, -, -⟩
    · exact get?_some_lt h
    · exact get?_some_lt h
  let R3 : Stmt := .seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen
  let R2 : Stmt := .seq (.ite scalarNumberCond scalarNumberThen .skip) R3
  let R1 : Stmt := .seq (.ite scalarStringCond scalarStringThen .skip) R2
  cases hdb' : m.blocks db with
  | none => simp [Mem.inBounds, hdb'] at hinb
  | some dblk =>
    have hsize : do' + bs.length ≤ dblk.size := by simpa [Mem.inBounds, hdb'] using hinb
    have hbnd : do' + i + 1 ≤ dblk.size := by
      have h1 : i + 1 ≤ bs.length := by omega
      exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
    obtain ⟨x, hxload⟩ := hread i hi
    obtain ⟨c, hcell, hcx⟩ := cell_of_load_u8 hxload
    have hloadc : m.load .u8 db (do' + i) = .ok (.int (c.toNat : Int)) := by
      rw [hxload, ← hcx]
    have hgetCell : bs.get? i = some c := by
      have hb := hbytes i hi
      rw [hcell] at hb
      injection hb with hb1
      injection hb1 with hb2
      rw [List.get?]
      rw [List.getElem?_eq_getElem hi]
      exact congrArg some hb2.symm
    have hcnum : c = 0x2D ∨ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
      rcases hstart with h | ⟨d, h, h48, h57⟩
      · left
        rw [hgetCell] at h
        injection h with hcd
      · right
        rw [hgetCell] at h
        injection h with hcd
        subst hcd
        exact ⟨h48, h57⟩
    have hcnot34 : c.toNat ≠ 34 := by
      rcases hcnum with h45 | ⟨h48, h57⟩
      · rw [h45]; decide
      · omega
    have hnotnull : ¬ (i + 4 ≤ bs.length ∧ jsonNullAt m db do' i) := by
      rintro ⟨-, h110, -, -, -⟩
      rw [hloadc] at h110
      simp only [Except.ok.injEq, Val.int.injEq] at h110
      rcases hcnum with h45 | ⟨h48, h57⟩
      · have h45n : c.toNat = 45 := by rw [h45]; decide
        omega
      · omega
    have hnullfalse : evalCond (jsonLoopEnv db tb do' to' i bs.length cap) m parserNullCond =
        .ok false :=
      json_null_cond_false db tb do' to' i bs.length cap m dblk hdb' hinb hn hread
        (by omega) (by omega) hnotnull
    have hxne : x ≠ 34 := by
      have hcx' := scalar_load_byte hxload hcell
      omega
    have hstrfalse : evalCond (jsonLoopEnv db tb do' to' i bs.length cap) m scalarStringCond =
        .ok false :=
      scalar_string_cond_false (jsonLoopEnv db tb do' to' i bs.length cap) m dblk db do' i
        bs.length x hdb' (scalarLoopEnv_data db tb do' to' i bs.length cap)
        (jsonLoopEnv_i db tb do' to' i bs.length cap)
        (jsonLoopEnv_n db tb do' to' i bs.length cap)
        (by omega) hn hi hbnd hxload hxne
    have hnumcond : evalCond (jsonLoopEnv db tb do' to' i bs.length cap) m scalarNumberCond =
        .ok true := by
      rcases hcnum with h45 | ⟨h48, h57⟩
      · exact scalar_number_cond_true_minus (jsonLoopEnv db tb do' to' i bs.length cap) m dblk
          db do' i bs.length c hdb' (scalarLoopEnv_data db tb do' to' i bs.length cap)
          (jsonLoopEnv_i db tb do' to' i bs.length cap)
          (jsonLoopEnv_n db tb do' to' i bs.length cap)
          (by omega) hn hi hbnd hcell hloadc (by rw [h45]; decide)
      · have hminus : c.toNat ≠ 45 := by omega
        exact scalar_number_cond_true_digit (jsonLoopEnv db tb do' to' i bs.length cap) m dblk
          db do' i bs.length c hdb' (scalarLoopEnv_data db tb do' to' i bs.length cap)
          (jsonLoopEnv_i db tb do' to' i bs.length cap)
          (jsonLoopEnv_n db tb do' to' i bs.length cap)
          (by omega) hn hi hbnd hcell hloadc hminus h48 h57
    have hstepA : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, scalarTail, .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .ite parserNullCond parserNullThen .skip, .seq R1 .stop⟩) := Step.seq
    have hstepB : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
        .ite parserNullCond parserNullThen .skip, .seq R1 .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .skip, .seq R1 .stop⟩) := Step.iteFalse hnullfalse
    have hstepC : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
        .skip, .seq R1 .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R1, .stop⟩) :=
      Step.skip (Resume.seq _ _ _ _)
    have hstepD : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R1, .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .ite scalarStringCond scalarStringThen .skip, .seq R2 .stop⟩) := Step.seq
    have hstepE : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
        .ite scalarStringCond scalarStringThen .skip, .seq R2 .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .skip, .seq R2 .stop⟩) := Step.iteFalse hstrfalse
    have hstepF : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
        .skip, .seq R2 .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R2, .stop⟩) :=
      Step.skip (Resume.seq _ _ _ _)
    have hstepG : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R2, .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .ite scalarNumberCond scalarNumberThen .skip, .seq R3 .stop⟩) := Step.seq
    have hstepH : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
        .ite scalarNumberCond scalarNumberThen .skip, .seq R3 .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          scalarNumberThen, .seq R3 .stop⟩) := Step.iteTrue hnumcond
    have hstepI : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
        scalarNumberThen, .seq R3 .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .extern rfcNumberKernel [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64]
            (some "j"),
          .seq (.ite scalarZeroCond parserInvalidThen
            (.ite parserCapCond parserCapThen (scalarRecordThen 9 "j")))
            (.seq R3 .stop)⟩) := Step.seq
    obtain ⟨j, m1, hm1, hextern, hj⟩ :=
      scalar_number_extern db tb do' to' i bs.length cap m R3 hbytes rfl hinb hlen hi hn hstart
    have hjE : j = scalarEnd bs i := by rw [hj, rfcEnd_complete hnum]
    have hne : runOf bs i ≠ [] := by
      intro hnil
      rw [hnil, RfcNumber_nil] at hnum
      exact Bool.noConfusion hnum
    have hscgt : i < scalarEnd bs i := scalarEnd_gt_of_runOf_ne_nil hne
    have hj0 : j ≠ 0 := by rw [hjE]; omega
    have hj8 : j ≤ 8 := by
      rw [hjE]
      have := scalarEnd_le_length (bs := bs) (i := i) (by omega)
      omega
    obtain ⟨m2, hhalts, hacc⟩ :=
      scalar_record_arm db tb do' to' i j bs.length cap m 9 .number R3
        htape hcap64 hcap hj0 (by omega) hj8 rfl
    refine ⟨m2, ?_, ?_⟩
    · exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
        (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
          (HaltsTo.step hstepG (HaltsTo.step hstepH (HaltsTo.step hstepI
            (HaltsTo.step hextern hhalts)))))))))
    · simpa [hjE] using hacc
/-- A literal-prefixed scalar value runs the whole tail and records the keyword. -/
theorem scalar_literal_then {db tb : Block} {do' to' : Offset} {i cap : Nat} {m : Mem}
    {bs : List UInt8} {kind : Json.Kind} {j : Nat}
    (hpre : jsonScalarsPre [.ptr db do', .int (bs.length : Int), .ptr tb to',
      .int (cap : Int)] m)
    (hlen : bs.length ≤ 8)
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hcap : 3 ≤ cap)
    (hlit : (kind = .boolTrue ∧ j = i + 4 ∧ i + 4 ≤ bs.length ∧
        (bs.drop i).take 4 = [0x74, 0x72, 0x75, 0x65]) ∨
      (kind = .boolFalse ∧ j = i + 5 ∧ i + 5 ≤ bs.length ∧
        (bs.drop i).take 5 = [0x66, 0x61, 0x6C, 0x73, 0x65])) :
    ∃ m', HaltsTo ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, scalarTail, .stop⟩
        (.ret (.int 0) m') ∧ scalarAccept m m' tb to' kind i j := by
  obtain ⟨db₀, tb₀, do₀, to₀, n₀, cap₀, hargs, hn64, hcap64, htape, hinp⟩ := hpre
  simp only [List.cons.injEq, and_true] at hargs
  rcases hargs with ⟨e1, e2, e3, e4⟩
  injection e1 with hdb hdo
  injection e2 with h2
  have hlen_eq : bs.length = n₀ := by exact_mod_cast h2
  injection e3 with htb hto
  injection e4 with h4
  have hcap_eq : cap = cap₀ := by exact_mod_cast h4
  subst hdb; subst hdo; subst htb; subst hto; subst hlen_eq; subst hcap_eq
  have hinb : m.inBounds db do' bs.length = true := by
    rcases hinp with hbig | hsl
    · omega
    · exact hsl.2.1
  have hread : wsReadable m db do' bs.length := by
    rcases hinp with hbig | hsl
    · omega
    · exact hsl.2.2
  have hn : bs.length < 2 ^ 64 := by omega
  have hcellAll : ∀ k, k < bs.length → ∃ cc : UInt8, m.cell? db (do' + k) = some (.byte cc) := by
    intro k hk
    exact ⟨_, hbytes k hk⟩
  let R3 : Stmt := .seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen
  let R2 : Stmt := .seq (.ite scalarNumberCond scalarNumberThen .skip) R3
  let R1 : Stmt := .seq (.ite scalarStringCond scalarStringThen .skip) R2
  cases hdb' : m.blocks db with
  | none => simp [Mem.inBounds, hdb'] at hinb
  | some dblk =>
    have hsize : do' + bs.length ≤ dblk.size := by simpa [Mem.inBounds, hdb'] using hinb
    rcases hlit with ⟨rfl, hj, hspan, hslice⟩ | ⟨rfl, hj, hspan, hslice⟩
    · -- `true`
      have hi : i < bs.length := by omega
      have hbnd : do' + i + 1 ≤ dblk.size := by
        have h1 : i + 1 ≤ bs.length := by omega
        exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
      have hslice' : (bs.drop i).take literalBytesTrue.length = literalBytesTrue := by
        rw [show literalBytesTrue.length = 4 from rfl]
        exact hslice
      have hspan' : i + literalBytesTrue.length ≤ bs.length := by
        rw [show literalBytesTrue.length = 4 from rfl]
        exact hspan
      have hcells := scalar_slice_cells (v := literalBytesTrue) hbytes hslice' hspan'
      have hcell : m.cell? db (do' + i) = some (.byte 0x74) := by
        have h := hcells 0 (by decide)
        simpa [literalBytesTrue] using h
      have hreads : literalReads m db (do' + i) literalBytesTrue = true :=
        scalar_slice_true_reads hbytes hslice hspan
      have hres : literalResult m db do' i bs.length = i + 4 :=
        scalar_literalResult_true m db do' i bs.length hcell hreads hspan
      obtain ⟨x, hxload⟩ := hread i hi
      have hxeq : x = 116 := by
        have hcx := scalar_load_byte hxload hcell
        rw [← hcx]; decide
      have hload116 : m.load .u8 db (do' + i) = .ok (.int 116) := by
        rw [hxload, hxeq]
      have hstringf : evalCond (jsonLoopEnv db tb do' to' i bs.length cap) m scalarStringCond =
          .ok false :=
        scalar_string_cond_false (jsonLoopEnv db tb do' to' i bs.length cap) m dblk db do' i
          bs.length 116 hdb' (scalarLoopEnv_data db tb do' to' i bs.length cap)
          (jsonLoopEnv_i db tb do' to' i bs.length cap)
          (jsonLoopEnv_n db tb do' to' i bs.length cap)
          (by omega) hn hi hbnd hload116 (by decide)
      have hnotnull : ¬ (i + 4 ≤ bs.length ∧ jsonNullAt m db do' i) := by
        rintro ⟨-, h110, -, -, -⟩
        rw [hload116] at h110
        simp only [Except.ok.injEq, Val.int.injEq] at h110
        omega
      have hnullfalse : evalCond (jsonLoopEnv db tb do' to' i bs.length cap) m parserNullCond =
          .ok false :=
        json_null_cond_false db tb do' to' i bs.length cap m dblk hdb' hinb hn hread
          (by omega) (by omega) hnotnull
      have hnumfalse : evalCond (jsonLoopEnv db tb do' to' i bs.length cap) m scalarNumberCond =
          .ok false :=
        scalar_number_cond_false (jsonLoopEnv db tb do' to' i bs.length cap) m dblk db do' i
          bs.length 0x74 hdb' (scalarLoopEnv_data db tb do' to' i bs.length cap)
          (jsonLoopEnv_i db tb do' to' i bs.length cap)
          (jsonLoopEnv_n db tb do' to' i bs.length cap)
          (by omega) hn hi hbnd hcell hload116 (by decide) (by decide)
      have hlitcond : evalCond (jsonLoopEnv db tb do' to' i bs.length cap) m scalarLiteralCond =
          .ok true :=
        scalar_literal_cond_true (jsonLoopEnv db tb do' to' i bs.length cap) m dblk db do' i
          bs.length 0x74 hdb' (scalarLoopEnv_data db tb do' to' i bs.length cap)
          (jsonLoopEnv_i db tb do' to' i bs.length cap)
          (jsonLoopEnv_n db tb do' to' i bs.length cap)
          (by omega) hn hi hbnd hload116 (Or.inl (by decide))
      have hstepA : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, scalarTail, .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .ite parserNullCond parserNullThen .skip, .seq R1 .stop⟩) := Step.seq
      have hstepB : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .ite parserNullCond parserNullThen .skip, .seq R1 .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .skip, .seq R1 .stop⟩) := Step.iteFalse hnullfalse
      have hstepC : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .skip, .seq R1 .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R1, .stop⟩) :=
        Step.skip (Resume.seq _ _ _ _)
      have hstepD : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R1, .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .ite scalarStringCond scalarStringThen .skip, .seq R2 .stop⟩) := Step.seq
      have hstepE : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .ite scalarStringCond scalarStringThen .skip, .seq R2 .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .skip, .seq R2 .stop⟩) := Step.iteFalse hstringf
      have hstepF : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .skip, .seq R2 .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R2, .stop⟩) :=
        Step.skip (Resume.seq _ _ _ _)
      have hstepG : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R2, .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .ite scalarNumberCond scalarNumberThen .skip, .seq R3 .stop⟩) := Step.seq
      have hstepH : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .ite scalarNumberCond scalarNumberThen .skip, .seq R3 .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .skip, .seq R3 .stop⟩) := Step.iteFalse hnumfalse
      have hstepI : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .skip, .seq R3 .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R3, .stop⟩) :=
        Step.skip (Resume.seq _ _ _ _)
      have hstepJ : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R3, .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .ite scalarLiteralCond scalarLiteralThen .skip, .seq parserInvalidThen .stop⟩) :=
        Step.seq
      have hstepK : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .ite scalarLiteralCond scalarLiteralThen .skip, .seq parserInvalidThen .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            scalarLiteralThen, .seq parserInvalidThen .stop⟩) := Step.iteTrue hlitcond
      have hstepL : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          scalarLiteralThen, .seq parserInvalidThen .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .extern literalKernel [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64]
              (some "j"),
            .seq (.ite scalarZeroCond parserInvalidThen
              (.ite parserCapCond parserCapThen
                (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                  (scalarRecordThen 8 "j"))))
              (.seq parserInvalidThen .stop)⟩) := Step.seq
      obtain ⟨jj, m1, hm1, hextern, hjval⟩ :=
        scalar_literal_extern db tb do' to' i bs.length cap m parserInvalidThen hinb hcellAll
          hlen (by omega) hn
      have hjE : jj = i + 4 := by rw [hjval, hres]
      have hj0 : jj ≠ 0 := by omega
      obtain ⟨m2, hhalts, hacc⟩ :=
        scalar_literal_true_record db tb do' to' i jj bs.length cap m dblk parserInvalidThen
          hdb' (scalarArmEnv_data db tb do' to' i jj bs.length cap)
          (scalarArmEnv_i db tb do' to' i jj bs.length cap) hbnd hload116 htape hcap64 hj0
          hcap (by omega) (by omega)
      subst hjE
      subst hj
      refine ⟨m2, ?_, hacc⟩
      exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
        (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
          (HaltsTo.step hstepG (HaltsTo.step hstepH (HaltsTo.step hstepI
            (HaltsTo.step hstepJ (HaltsTo.step hstepK (HaltsTo.step hstepL
              (HaltsTo.step hextern hhalts))))))))))))
    · -- `false`
      have hi : i < bs.length := by omega
      have hbnd : do' + i + 1 ≤ dblk.size := by
        have h1 : i + 1 ≤ bs.length := by omega
        exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
      have hslice' : (bs.drop i).take literalBytesFalse.length = literalBytesFalse := by
        rw [show literalBytesFalse.length = 5 from rfl]
        exact hslice
      have hspan' : i + literalBytesFalse.length ≤ bs.length := by
        rw [show literalBytesFalse.length = 5 from rfl]
        exact hspan
      have hcells := scalar_slice_cells (v := literalBytesFalse) hbytes hslice' hspan'
      have hcell : m.cell? db (do' + i) = some (.byte 0x66) := by
        have h := hcells 0 (by decide)
        simpa [literalBytesFalse] using h
      have hreads : literalReads m db (do' + i) literalBytesFalse = true :=
        scalar_slice_false_reads hbytes hslice hspan
      have hres : literalResult m db do' i bs.length = i + 5 :=
        scalar_literalResult_false m db do' i bs.length hcell hreads hspan
      obtain ⟨x, hxload⟩ := hread i hi
      have hxeq : x = 102 := by
        have hcx := scalar_load_byte hxload hcell
        rw [← hcx]; decide
      have hload102 : m.load .u8 db (do' + i) = .ok (.int 102) := by
        rw [hxload, hxeq]
      have hstringf : evalCond (jsonLoopEnv db tb do' to' i bs.length cap) m scalarStringCond =
          .ok false :=
        scalar_string_cond_false (jsonLoopEnv db tb do' to' i bs.length cap) m dblk db do' i
          bs.length 102 hdb' (scalarLoopEnv_data db tb do' to' i bs.length cap)
          (jsonLoopEnv_i db tb do' to' i bs.length cap)
          (jsonLoopEnv_n db tb do' to' i bs.length cap)
          (by omega) hn hi hbnd hload102 (by decide)
      have hnotnull : ¬ (i + 4 ≤ bs.length ∧ jsonNullAt m db do' i) := by
        rintro ⟨-, h110, -, -, -⟩
        rw [hload102] at h110
        simp only [Except.ok.injEq, Val.int.injEq] at h110
        omega
      have hnullfalse : evalCond (jsonLoopEnv db tb do' to' i bs.length cap) m parserNullCond =
          .ok false :=
        json_null_cond_false db tb do' to' i bs.length cap m dblk hdb' hinb hn hread
          (by omega) (by omega) hnotnull
      have hnumfalse : evalCond (jsonLoopEnv db tb do' to' i bs.length cap) m scalarNumberCond =
          .ok false :=
        scalar_number_cond_false (jsonLoopEnv db tb do' to' i bs.length cap) m dblk db do' i
          bs.length 0x66 hdb' (scalarLoopEnv_data db tb do' to' i bs.length cap)
          (jsonLoopEnv_i db tb do' to' i bs.length cap)
          (jsonLoopEnv_n db tb do' to' i bs.length cap)
          (by omega) hn hi hbnd hcell hload102 (by decide) (by decide)
      have hlitcond : evalCond (jsonLoopEnv db tb do' to' i bs.length cap) m scalarLiteralCond =
          .ok true :=
        scalar_literal_cond_true (jsonLoopEnv db tb do' to' i bs.length cap) m dblk db do' i
          bs.length 0x66 hdb' (scalarLoopEnv_data db tb do' to' i bs.length cap)
          (jsonLoopEnv_i db tb do' to' i bs.length cap)
          (jsonLoopEnv_n db tb do' to' i bs.length cap)
          (by omega) hn hi hbnd hload102 (Or.inr (by decide))
      have hstepA : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, scalarTail, .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .ite parserNullCond parserNullThen .skip, .seq R1 .stop⟩) := Step.seq
      have hstepB : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .ite parserNullCond parserNullThen .skip, .seq R1 .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .skip, .seq R1 .stop⟩) := Step.iteFalse hnullfalse
      have hstepC : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .skip, .seq R1 .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R1, .stop⟩) :=
        Step.skip (Resume.seq _ _ _ _)
      have hstepD : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R1, .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .ite scalarStringCond scalarStringThen .skip, .seq R2 .stop⟩) := Step.seq
      have hstepE : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .ite scalarStringCond scalarStringThen .skip, .seq R2 .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .skip, .seq R2 .stop⟩) := Step.iteFalse hstringf
      have hstepF : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .skip, .seq R2 .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R2, .stop⟩) :=
        Step.skip (Resume.seq _ _ _ _)
      have hstepG : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R2, .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .ite scalarNumberCond scalarNumberThen .skip, .seq R3 .stop⟩) := Step.seq
      have hstepH : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .ite scalarNumberCond scalarNumberThen .skip, .seq R3 .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .skip, .seq R3 .stop⟩) := Step.iteFalse hnumfalse
      have hstepI : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .skip, .seq R3 .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R3, .stop⟩) :=
        Step.skip (Resume.seq _ _ _ _)
      have hstepJ : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, R3, .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .ite scalarLiteralCond scalarLiteralThen .skip, .seq parserInvalidThen .stop⟩) :=
        Step.seq
      have hstepK : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          .ite scalarLiteralCond scalarLiteralThen .skip, .seq parserInvalidThen .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            scalarLiteralThen, .seq parserInvalidThen .stop⟩) := Step.iteTrue hlitcond
      have hstepL : Step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
          scalarLiteralThen, .seq parserInvalidThen .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i bs.length cap, m,
            .extern literalKernel [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64]
              (some "j"),
            .seq (.ite scalarZeroCond parserInvalidThen
              (.ite parserCapCond parserCapThen
                (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                  (scalarRecordThen 8 "j"))))
              (.seq parserInvalidThen .stop)⟩) := Step.seq
      obtain ⟨jj, m1, hm1, hextern, hjval⟩ :=
        scalar_literal_extern db tb do' to' i bs.length cap m parserInvalidThen hinb hcellAll
          hlen (by omega) hn
      have hjE : jj = i + 5 := by rw [hjval, hres]
      have hj0 : jj ≠ 0 := by omega
      obtain ⟨m2, hhalts, hacc⟩ :=
        scalar_literal_false_record db tb do' to' i jj bs.length cap m dblk parserInvalidThen
          hdb' (scalarArmEnv_data db tb do' to' i jj bs.length cap)
          (scalarArmEnv_i db tb do' to' i jj bs.length cap) hbnd hload102 htape hcap64 hj0
          hcap (by omega) (by omega)
      subst hjE
      subst hj
      refine ⟨m2, ?_, hacc⟩
      exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
        (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
          (HaltsTo.step hstepG (HaltsTo.step hstepH (HaltsTo.step hstepI
            (HaltsTo.step hstepJ (HaltsTo.step hstepK (HaltsTo.step hstepL
              (HaltsTo.step hextern hhalts))))))))))))
/-- The scalar tail: after the whitespace loop, one scalar value is consumed (or
a capacity/invalid result produced) and the matching post holds. -/
theorem jsonScalars_tail_total
    (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m₀ : Mem)
    (htape : jsonTapePre m₀ tb to' cap)
    (hinb : m₀.inBounds db do' n = true)
    (hn : n < 2 ^ 64)
    (hn8 : n ≤ 8)
    (hread : wsReadable m₀ db do' n)
    (hi : i ≤ n)
    (hpre : wsPrefix m₀ db do' 0 i)
    (hstop : i = n ∨ wsNonWs m₀ db do' i)
    (hcap64 : cap < 2 ^ 64) :
    ∃ v m', HaltsTo ⟨jsonLoopEnv db tb do' to' i n cap, m₀, scalarTail, .stop⟩ (.ret v m') ∧
      jsonScalarsPost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m₀ v m' := by
  cases hdb : m₀.blocks db with
  | none => simp [Mem.inBounds, hdb] at hinb
  | some dblk =>
    have hsize : do' + n ≤ dblk.size := by simpa [Mem.inBounds, hdb] using hinb
    obtain ⟨bs, hbslen, hbs⟩ := input_bytes_of_readable hread
    let R3 : Stmt := .seq (.ite scalarLiteralCond scalarLiteralThen .skip) parserInvalidThen
    let R2 : Stmt := .seq (.ite scalarNumberCond scalarNumberThen .skip) R3
    let R1 : Stmt := .seq (.ite scalarStringCond scalarStringThen .skip) R2
    have hstepA : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, scalarTail, .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
          .ite parserNullCond parserNullThen .skip, .seq R1 .stop⟩) := Step.seq
    by_cases hnull : i + 4 ≤ n ∧ jsonNullAt m₀ db do' i
    · have hnw : wsNonWs m₀ db do' i := by
        rcases hstop with heq | h
        · exfalso; omega
        · exact h
      have hpreS : jsonScalarsPre
          [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m₀ :=
        ⟨db, tb, do', to', n, cap, rfl, hn, hcap64, htape, Or.inr ⟨hn8, hinb, hread⟩⟩
      by_cases hcap3 : cap < 3
      · obtain ⟨m', hhalts, htwo, hframe⟩ :=
          scalar_null_capacity db tb do' to' i n cap m₀ hpreS hn8 hi hpre hnw hnull.1 hnull.2
            hcap3
        refine ⟨.int 4, m', hhalts, ?_⟩
        exact ⟨db, tb, do', to', n, cap, rfl,
          Or.inr ⟨hn8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hcap3, ⟨i, hnull.1, hpre, hnw, hnull.2⟩, rfl, htwo, hframe⟩)))))⟩⟩
      · have hcap3' : 3 ≤ cap := by omega
        obtain ⟨m', hhalts, hacc⟩ :=
          scalar_null_then db tb do' to' i n cap m₀ hpreS hn8 hi hpre hnw hnull.1 hnull.2 hcap3'
        refine ⟨.int 0, m', hhalts, ?_⟩
        exact ⟨db, tb, do', to', n, cap, rfl,
          Or.inr ⟨hn8, Or.inl ⟨i, hnull.1, hpre, hnw, hnull.2, hcap3', rfl, hacc⟩⟩⟩
    · have hnullfalse : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ parserNullCond =
          .ok false :=
        json_null_cond_false db tb do' to' i n cap m₀ dblk hdb hinb hn hread hi (by omega) hnull
      have hstepB : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
          .ite parserNullCond parserNullThen .skip, .seq R1 .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, .skip, .seq R1 .stop⟩) :=
        Step.iteFalse hnullfalse
      have hstepC : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, .skip, .seq R1 .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, R1, .stop⟩) :=
        Step.skip (Resume.seq _ _ _ _)
      have hstepD : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, R1, .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
            .ite scalarStringCond scalarStringThen .skip, .seq R2 .stop⟩) := Step.seq
      by_cases hin : i < n
      · have hnw : wsNonWs m₀ db do' i := by
          rcases hstop with heq | h
          · exfalso; omega
          · exact h
        obtain ⟨x, hxload⟩ := hread i hin
        obtain ⟨c, hcell, hcx⟩ := cell_of_load_u8 hxload
        have hloadc : m₀.load .u8 db (do' + i) = .ok (.int (c.toNat : Int)) := by
          rw [hxload, ← hcx]
        have hbnd : do' + i + 1 ≤ dblk.size := by
          have h1 : i + 1 ≤ n := by omega
          exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
        have hi64 : i < 2 ^ 64 := by omega
        have hgetCell : bs.get? i = some c := by
          have hb := hbs i (by omega)
          rw [hcell] at hb
          injection hb with hb1
          injection hb1 with hb2
          simp only [List.get?]
          rw [List.getElem?_eq_getElem (by omega)]
          exact congrArg some hb2.symm
        by_cases hc34 : c.toNat = 34
        · -- string, accepted
          have hc22 : c = 0x22 := by
            have h : c.toNat = (0x22 : UInt8).toNat := by rw [hc34]; decide
            exact UInt8.toNat_inj.mp h
          have hq22 : bs.get? i = some 0x22 := by rw [hgetCell, hc22]
          have hload34 : m₀.load .u8 db (do' + i) = .ok (.int 34) := by
            rw [hloadc, hc34]
            rfl
          have hstrcond : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ scalarStringCond =
              .ok true :=
            scalar_string_cond_true (jsonLoopEnv db tb do' to' i n cap) m₀ dblk db do' i n hdb
              (scalarLoopEnv_data db tb do' to' i n cap)
              (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap)
              hi64 hn hin hbnd hload34
          have hstepE : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
              .ite scalarStringCond scalarStringThen .skip, .seq R2 .stop⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                scalarStringThen, .seq R2 .stop⟩) := Step.iteTrue hstrcond
          have hstepF : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
              scalarStringThen, .seq R2 .stop⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                .extern stringKernel [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64]
                  (some "j"),
                .seq (.ite scalarZeroCond parserInvalidThen
                  (.ite parserCapCond parserCapThen (scalarRecordThen 10 "j")))
                  (.seq R2 .stop)⟩) := Step.seq
          obtain ⟨j, m1, hm1, hextern, hcase⟩ :=
            scalar_string_extern db tb do' to' i n cap m₀ R2 hbs hbslen hinb hin hn (by omega) hq22
          rcases hcase with ⟨L, hscan, hj⟩ | ⟨hscan, hjzero⟩
          · have hj0ne : j ≠ 0 := by omega
            have hjle : j ≤ n := by
              have hL := scalar_scanAhead_le_length (bs.drop (i + 1)) L hscan
              have hdl : (bs.drop (i + 1)).length = n - (i + 1) := by rw [List.length_drop, hbslen]
              omega
            by_cases hcap3 : cap < 3
            · obtain ⟨m2, hhalts, htwo, hframe⟩ :=
                scalar_arm_capacity db tb do' to' i j n cap m₀ 10 R2 htape hcap64 hj0ne hcap3
              have hextern' : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                  .extern stringKernel [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64]
                    (some "j"),
                  .seq (.ite scalarZeroCond parserInvalidThen
                    (.ite parserCapCond parserCapThen (scalarRecordThen 10 "j")))
                    (.seq R2 .stop)⟩
                  (.step ⟨scalarArmEnv db tb do' to' i j n cap, m₀,
                    .ite scalarZeroCond parserInvalidThen
                      (.ite parserCapCond parserCapThen (scalarRecordThen 10 "j")),
                    .seq R2 .stop⟩) := by
                simpa [hm1] using hextern
              refine ⟨.int 4, m2, ?_, ?_⟩
              · exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
                  (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
                    (HaltsTo.step hextern' hhalts))))))
              · have hpend : scalarPending m₀ db do' n :=
                  ⟨i, hpre, hnw, ⟨hin, Or.inl hload34⟩⟩
                exact ⟨db, tb, do', to', n, cap, rfl,
                  Or.inr ⟨hn8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨hcap3, hpend, rfl, htwo, hframe⟩))))))⟩⟩
            · have hcap3' : 3 ≤ cap := by omega
              obtain ⟨m2, hhalts, hacc⟩ :=
                scalar_record_arm db tb do' to' i j n cap m₀ 10 .string R2 htape hcap64 hcap3'
                  hj0ne (by omega) (by omega) rfl
              have hextern' : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                  .extern stringKernel [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64]
                    (some "j"),
                  .seq (.ite scalarZeroCond parserInvalidThen
                    (.ite parserCapCond parserCapThen (scalarRecordThen 10 "j")))
                    (.seq R2 .stop)⟩
                  (.step ⟨scalarArmEnv db tb do' to' i j n cap, m₀,
                    .ite scalarZeroCond parserInvalidThen
                      (.ite parserCapCond parserCapThen (scalarRecordThen 10 "j")),
                    .seq R2 .stop⟩) := by
                simpa [hm1] using hextern
              refine ⟨.int 0, m2, ?_, ?_⟩
              · exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
                  (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
                    (HaltsTo.step hextern' hhalts))))))
              · refine ⟨db, tb, do', to', n, cap, rfl,
                  Or.inr ⟨hn8, Or.inr (Or.inl ?_)⟩⟩
                refine ⟨i, j, bs, hbslen, hbs, hpre, hnw, hq22, by omega, hjle, ?_,
                  hcap3', rfl, hacc⟩
                rw [hscan, hj]
                congr 1
                omega
          · obtain ⟨m2, hhalts, htwo, hframe⟩ :=
              scalar_arm_refuse db tb do' to' i n cap m₀ 10 R2 htape
            have hextern' : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                .extern stringKernel [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64]
                  (some "j"),
                .seq (.ite scalarZeroCond parserInvalidThen
                  (.ite parserCapCond parserCapThen (scalarRecordThen 10 "j")))
                  (.seq R2 .stop)⟩
                (.step ⟨scalarArmEnv db tb do' to' i 0 n cap, m₀,
                  .ite scalarZeroCond parserInvalidThen
                    (.ite parserCapCond parserCapThen (scalarRecordThen 10 "j")),
                  .seq R2 .stop⟩) := by
              simpa [hjzero, hm1] using hextern
            refine ⟨.int 1, m2, ?_, ?_⟩
            · exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
                (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
                  (HaltsTo.step hextern' hhalts))))))
            · exact ⟨db, tb, do', to', n, cap, rfl,
                Or.inr ⟨hn8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨rfl, htwo, hframe⟩))))))⟩⟩
        · -- string refused
          have hx34 : x ≠ 34 := by
            intro hx
            have hcx' := scalar_load_byte hxload hcell
            rw [hx] at hcx'
            exact hc34 (by exact_mod_cast hcx')
          have hstrfalse : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ scalarStringCond =
              .ok false :=
            scalar_string_cond_false (jsonLoopEnv db tb do' to' i n cap) m₀ dblk db do' i n x hdb
              (scalarLoopEnv_data db tb do' to' i n cap)
              (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap)
              hi64 hn hin hbnd hxload hx34
          have hstepE : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
              .ite scalarStringCond scalarStringThen .skip, .seq R2 .stop⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, .skip, .seq R2 .stop⟩) :=
            Step.iteFalse hstrfalse
          have hstepF : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, .skip, .seq R2 .stop⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, R2, .stop⟩) :=
            Step.skip (Resume.seq _ _ _ _)
          have hstepG : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, R2, .stop⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                .ite scalarNumberCond scalarNumberThen .skip, .seq R3 .stop⟩) := Step.seq
          by_cases hcnum : c.toNat = 45 ∨ 48 ≤ c.toNat ∧ c.toNat ≤ 57
          · -- number, accepted
            have hstart : bs.get? i = some 0x2D ∨
                ∃ d : UInt8, bs.get? i = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
              rcases hcnum with h45 | ⟨h48, h57⟩
              · left
                have hc45 : c = 0x2D := by
                  have h : c.toNat = (0x2D : UInt8).toNat := by rw [h45]; decide
                  exact UInt8.toNat_inj.mp h
                rw [hgetCell, hc45]
              · right
                exact ⟨c, hgetCell, h48, h57⟩
            have hnumcond : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ scalarNumberCond =
                .ok true := by
              rcases hcnum with h45 | ⟨h48, h57⟩
              · have hc45 : c = 0x2D := by
                  have h : c.toNat = (0x2D : UInt8).toNat := by rw [h45]; decide
                  exact UInt8.toNat_inj.mp h
                have hload45 : m₀.load .u8 db (do' + i) = .ok (.int (c.toNat : Int)) := hloadc
                exact scalar_number_cond_true_minus (jsonLoopEnv db tb do' to' i n cap) m₀ dblk db
                  do' i n c hdb (scalarLoopEnv_data db tb do' to' i n cap)
                  (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap)
                  hi64 hn hin hbnd hcell hloadc h45
              · have hminus : c.toNat ≠ 45 := by omega
                exact scalar_number_cond_true_digit (jsonLoopEnv db tb do' to' i n cap) m₀ dblk db
                  do' i n c hdb (scalarLoopEnv_data db tb do' to' i n cap)
                  (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap)
                  hi64 hn hin hbnd hcell hloadc hminus h48 h57
            have hstepH : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                .ite scalarNumberCond scalarNumberThen .skip, .seq R3 .stop⟩
                (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                  scalarNumberThen, .seq R3 .stop⟩) := Step.iteTrue hnumcond
            have hstepI : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                scalarNumberThen, .seq R3 .stop⟩
                (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                  .extern rfcNumberKernel
                    [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "j"),
                  .seq (.ite scalarZeroCond parserInvalidThen
                    (.ite parserCapCond parserCapThen (scalarRecordThen 9 "j")))
                    (.seq R3 .stop)⟩) := Step.seq
            obtain ⟨j, m1, hm1, hextern, hj⟩ :=
              scalar_number_extern db tb do' to' i n cap m₀ R3 hbs hbslen hinb hn8 hin hn hstart
            by_cases hjzero : j = 0
            · obtain ⟨m2, hhalts, htwo, hframe⟩ :=
                scalar_arm_refuse db tb do' to' i n cap m₀ 9 R3 htape
              have hextern' : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                  .extern rfcNumberKernel
                    [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "j"),
                  .seq (.ite scalarZeroCond parserInvalidThen
                    (.ite parserCapCond parserCapThen (scalarRecordThen 9 "j")))
                    (.seq R3 .stop)⟩
                  (.step ⟨scalarArmEnv db tb do' to' i 0 n cap, m₀,
                    .ite scalarZeroCond parserInvalidThen
                      (.ite parserCapCond parserCapThen (scalarRecordThen 9 "j")),
                    .seq R3 .stop⟩) := by
                simpa [hjzero, hm1] using hextern
              refine ⟨.int 1, m2, ?_, ?_⟩
              · exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
                  (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
                    (HaltsTo.step hstepG (HaltsTo.step hstepH (HaltsTo.step hstepI
                      (HaltsTo.step hextern' hhalts)))))))))
              · exact ⟨db, tb, do', to', n, cap, rfl,
                  Or.inr ⟨hn8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨rfl, htwo, hframe⟩))))))⟩⟩
            · have hjne : rfcEnd bs i ≠ 0 := by rw [← hj]; exact hjzero
              obtain ⟨hilt, hle, -⟩ := rfcEnd_sound hjne
              have hscle : scalarEnd bs i ≤ bs.length :=
                scalarEnd_le_length (by omega)
              have hjle : j ≤ n := by rw [hj]; omega
              have hj0ne : j ≠ 0 := hjzero
              by_cases hcap3 : cap < 3
              · obtain ⟨m2, hhalts, htwo, hframe⟩ :=
                  scalar_arm_capacity db tb do' to' i j n cap m₀ 9 R3 htape hcap64 hj0ne hcap3
                have hextern' : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                    .extern rfcNumberKernel
                      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "j"),
                    .seq (.ite scalarZeroCond parserInvalidThen
                      (.ite parserCapCond parserCapThen (scalarRecordThen 9 "j")))
                      (.seq R3 .stop)⟩
                    (.step ⟨scalarArmEnv db tb do' to' i j n cap, m₀,
                      .ite scalarZeroCond parserInvalidThen
                        (.ite parserCapCond parserCapThen (scalarRecordThen 9 "j")),
                      .seq R3 .stop⟩) := by
                  simpa [hm1] using hextern
                refine ⟨.int 4, m2, ?_, ?_⟩
                · exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
                    (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
                      (HaltsTo.step hstepG (HaltsTo.step hstepH (HaltsTo.step hstepI
                        (HaltsTo.step hextern' hhalts)))))))))
                · have hpend : scalarPending m₀ db do' n := by
                    refine ⟨i, hpre, hnw, ⟨hin, ?_⟩⟩
                    rcases hcnum with h45 | ⟨h48, h57⟩
                    · have hc45 : c = 0x2D := by
                        have h : c.toNat = (0x2D : UInt8).toNat := by rw [h45]; decide
                        exact UInt8.toNat_inj.mp h
                      have hl45 : m₀.load .u8 db (do' + i) = .ok (.int 45) := by
                        rw [hloadc, h45]
                        rfl
                      exact Or.inr (Or.inl hl45)
                    · have hld : m₀.load .u8 db (do' + i) = .ok (.int (c.toNat : Int)) := hloadc
                      exact Or.inr (Or.inr (Or.inl
                        ⟨(c.toNat : Int), hld, by exact_mod_cast h48, by exact_mod_cast h57⟩))
                  exact ⟨db, tb, do', to', n, cap, rfl,
                    Or.inr ⟨hn8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨hcap3, hpend, rfl, htwo, hframe⟩))))))⟩⟩
              · have hcap3' : 3 ≤ cap := by omega
                obtain ⟨m2, hhalts, hacc⟩ :=
                  scalar_record_arm db tb do' to' i j n cap m₀ 9 .number R3 htape hcap64 hcap3'
                    hj0ne (by omega) (by omega) rfl
                have hextern' : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                    .extern rfcNumberKernel
                      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "j"),
                    .seq (.ite scalarZeroCond parserInvalidThen
                      (.ite parserCapCond parserCapThen (scalarRecordThen 9 "j")))
                      (.seq R3 .stop)⟩
                    (.step ⟨scalarArmEnv db tb do' to' i j n cap, m₀,
                      .ite scalarZeroCond parserInvalidThen
                        (.ite parserCapCond parserCapThen (scalarRecordThen 9 "j")),
                      .seq R3 .stop⟩) := by
                  simpa [hm1] using hextern
                refine ⟨.int 0, m2, ?_, ?_⟩
                · exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
                    (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
                      (HaltsTo.step hstepG (HaltsTo.step hstepH (HaltsTo.step hstepI
                        (HaltsTo.step hextern' hhalts)))))))))
                · refine ⟨db, tb, do', to', n, cap, rfl,
                    Or.inr ⟨hn8, Or.inr (Or.inr (Or.inl ?_))⟩⟩
                  exact ⟨i, j, bs, hbslen, hbs, hpre, hnw, hj, hjzero, by omega, hjle,
                    hcap3', rfl, hacc⟩
          · -- not numeric: literal or invalid
            by_cases hlit : c.toNat = 116 ∨ c.toNat = 102
            · -- literal
              have h45ne : c.toNat ≠ 45 := by intro h; exact hcnum (Or.inl h)
              have hnotdig : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
                intro h; exact hcnum (Or.inr h)
              have hnumfalse : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ scalarNumberCond =
                  .ok false :=
                scalar_number_cond_false (jsonLoopEnv db tb do' to' i n cap) m₀ dblk db do' i n c
                  hdb (scalarLoopEnv_data db tb do' to' i n cap)
                  (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap)
                  hi64 hn hin hbnd hcell hloadc h45ne hnotdig
              have hstepH : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                  .ite scalarNumberCond scalarNumberThen .skip, .seq R3 .stop⟩
                  (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                    .skip, .seq R3 .stop⟩) := Step.iteFalse hnumfalse
              have hstepI : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                  .skip, .seq R3 .stop⟩
                  (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, R3, .stop⟩) :=
                Step.skip (Resume.seq _ _ _ _)
              have hlitcond : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ scalarLiteralCond =
                  .ok true := by
                rcases hlit with h116 | h102
                · exact scalar_literal_cond_true (jsonLoopEnv db tb do' to' i n cap) m₀ dblk db do' i
                    n c hdb (scalarLoopEnv_data db tb do' to' i n cap)
                    (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap)
                    hi64 hn hin hbnd hloadc (Or.inl h116)
                · exact scalar_literal_cond_true (jsonLoopEnv db tb do' to' i n cap) m₀ dblk db do' i
                    n c hdb (scalarLoopEnv_data db tb do' to' i n cap)
                    (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap)
                    hi64 hn hin hbnd hloadc (Or.inr h102)
              have hstepJ : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, R3, .stop⟩
                  (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                    .ite scalarLiteralCond scalarLiteralThen .skip,
                    .seq parserInvalidThen .stop⟩) := Step.seq
              have hstepK : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                  .ite scalarLiteralCond scalarLiteralThen .skip, .seq parserInvalidThen .stop⟩
                  (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                    scalarLiteralThen, .seq parserInvalidThen .stop⟩) := Step.iteTrue hlitcond
              have hstepL : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                  scalarLiteralThen, .seq parserInvalidThen .stop⟩
                  (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                    .extern literalKernel
                      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "j"),
                    .seq (.ite scalarZeroCond parserInvalidThen
                      (.ite parserCapCond parserCapThen
                        (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                          (scalarRecordThen 8 "j"))))
                      (.seq parserInvalidThen .stop)⟩) := Step.seq
              have hcellAll : ∀ k, k < n → ∃ cc : UInt8, m₀.cell? db (do' + k) = some (.byte cc) := by
                intro k hk
                obtain ⟨xk, hxk⟩ := hread k hk
                obtain ⟨cc, hcc, -⟩ := cell_of_load_u8 hxk
                exact ⟨cc, hcc⟩
              obtain ⟨j, m1, hm1, hextern, hjval⟩ :=
                scalar_literal_extern db tb do' to' i n cap m₀ parserInvalidThen hinb hcellAll hn8 hi hn
              by_cases hjzero : j = 0
              · obtain ⟨m2, hhalts, htwo, hframe⟩ :=
                  scalar_literal_refuse db tb do' to' i n cap m₀ parserInvalidThen htape
                have hextern' : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                    .extern literalKernel
                      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "j"),
                    .seq (.ite scalarZeroCond parserInvalidThen
                      (.ite parserCapCond parserCapThen
                        (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                          (scalarRecordThen 8 "j"))))
                      (.seq parserInvalidThen .stop)⟩
                    (.step ⟨scalarArmEnv db tb do' to' i 0 n cap, m₀,
                      .ite scalarZeroCond parserInvalidThen
                        (.ite parserCapCond parserCapThen
                          (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                            (scalarRecordThen 8 "j"))),
                      .seq parserInvalidThen .stop⟩) := by
                  simpa [hjzero, hm1] using hextern
                refine ⟨.int 1, m2, ?_, ?_⟩
                · exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
                          (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
                            (HaltsTo.step hstepG (HaltsTo.step hstepH (HaltsTo.step hstepI
                              (HaltsTo.step hstepJ (HaltsTo.step hstepK (HaltsTo.step hstepL
                                (HaltsTo.step hextern' hhalts))))))))))))
                · exact ⟨db, tb, do', to', n, cap, rfl,
                    Or.inr ⟨hn8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      ⟨rfl, htwo, hframe⟩))))))⟩⟩
              · by_cases h116 : c.toNat = 116
                · have hc74 : c = 0x74 := by
                    have h : c.toNat = (0x74 : UInt8).toNat := by rw [h116]; decide
                    exact UInt8.toNat_inj.mp h
                  have hcell74 : m₀.cell? db (do' + i) = some (.byte 0x74) := by rw [hcell, hc74]
                  have hres : literalResult m₀ db do' i n = i + 4 :=
                    scalar_literalResult_true_val m₀ db do' i n hcell74 (by rw [← hjval]; exact hjzero)
                  obtain ⟨hspan, hreads⟩ :=
                    scalar_literal_true_reads m₀ db do' i n hcell74 hres
                  have hcells := scalar_literalReads_cells literalBytesTrue hreads
                  have hslice : (bs.drop i).take 4 = [0x74, 0x72, 0x75, 0x65] := by
                    apply scalar_take_drop_eq (v := [0x74, 0x72, 0x75, 0x65])
                    · simp only [List.length_cons, List.length_nil]
                      omega
                    · intro k hk
                      have hk4 : k < 4 := by
                        simpa only [List.length_cons, List.length_nil] using hk
                      have hik : i + k < bs.length := by omega
                      have hc1 : m₀.cell? db (do' + (i + k)) = some (.byte (bs.get ⟨i + k, hik⟩)) := by
                        simpa [Nat.add_assoc] using hbs (i + k) hik
                      have hc2 : m₀.cell? db (do' + (i + k)) =
                          some (.byte (literalBytesTrue.get ⟨k, hk⟩)) := by
                        have := hcells k hk
                        simpa [Nat.add_assoc] using this
                      rw [hc1] at hc2
                      injection hc2 with hh
                      injection hh with hh2
                      simp only [List.get?]
                      rw [List.getElem?_eq_getElem hik]
                      rw [List.getElem?_eq_getElem hk]
                      simpa [literalBytesTrue] using congrArg some hh2
                  have hjle : j ≤ n := by rw [hjval, hres]; omega
                  have hj0ne : j ≠ 0 := hjzero
                  have hload116 : m₀.load .u8 db (do' + i) = .ok (.int 116) := by
                    rw [hloadc, h116]
                    rfl
                  by_cases hcap3 : cap < 3
                  · obtain ⟨m2, hhalts, htwo, hframe⟩ :=
                      scalar_literal_capacity db tb do' to' i j n cap m₀ parserInvalidThen htape
                        hcap64 hj0ne hcap3
                    have hextern' : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                        .extern literalKernel
                          [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "j"),
                        .seq (.ite scalarZeroCond parserInvalidThen
                          (.ite parserCapCond parserCapThen
                            (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                              (scalarRecordThen 8 "j"))))
                          (.seq parserInvalidThen .stop)⟩
                        (.step ⟨scalarArmEnv db tb do' to' i j n cap, m₀,
                          .ite scalarZeroCond parserInvalidThen
                            (.ite parserCapCond parserCapThen
                              (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                                (scalarRecordThen 8 "j"))),
                          .seq parserInvalidThen .stop⟩) := by
                      simpa [hm1] using hextern
                    refine ⟨.int 4, m2, ?_, ?_⟩
                    · exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
                          (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
                            (HaltsTo.step hstepG (HaltsTo.step hstepH (HaltsTo.step hstepI
                              (HaltsTo.step hstepJ (HaltsTo.step hstepK (HaltsTo.step hstepL
                                (HaltsTo.step hextern' hhalts))))))))))))
                    · have hpend : scalarPending m₀ db do' n :=
                        ⟨i, hpre, hnw, ⟨hin, Or.inr (Or.inr (Or.inr (Or.inl hload116)))⟩⟩
                      exact ⟨db, tb, do', to', n, cap, rfl,
                        Or.inr ⟨hn8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                          ⟨hcap3, hpend, rfl, htwo, hframe⟩))))))⟩⟩
                  · have hcap3' : 3 ≤ cap := by omega
                    obtain ⟨m2, hhalts, hacc⟩ :=
                      scalar_literal_true_record db tb do' to' i j n cap m₀ dblk parserInvalidThen
                        hdb (scalarArmEnv_data db tb do' to' i j n cap)
                        (scalarArmEnv_i db tb do' to' i j n cap) hbnd hload116 htape hcap64 hj0ne
                        hcap3' (by omega) (by omega)
                    have hextern' : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                        .extern literalKernel
                          [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "j"),
                        .seq (.ite scalarZeroCond parserInvalidThen
                          (.ite parserCapCond parserCapThen
                            (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                              (scalarRecordThen 8 "j"))))
                          (.seq parserInvalidThen .stop)⟩
                        (.step ⟨scalarArmEnv db tb do' to' i j n cap, m₀,
                          .ite scalarZeroCond parserInvalidThen
                            (.ite parserCapCond parserCapThen
                              (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                                (scalarRecordThen 8 "j"))),
                          .seq parserInvalidThen .stop⟩) := by
                      simpa [hm1] using hextern
                    refine ⟨.int 0, m2, ?_, ?_⟩
                    · exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
                          (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
                            (HaltsTo.step hstepG (HaltsTo.step hstepH (HaltsTo.step hstepI
                              (HaltsTo.step hstepJ (HaltsTo.step hstepK (HaltsTo.step hstepL
                                (HaltsTo.step hextern' hhalts))))))))))))
                    · refine ⟨db, tb, do', to', n, cap, rfl,
                        Or.inr ⟨hn8, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩⟩
                      exact ⟨i, j, bs, hbslen, hbs, hpre, hnw, hslice, by rw [hjval, hres], hjle,
                        hcap3', rfl, hacc⟩
                · have h102 : c.toNat = 102 := by rcases hlit with h | h <;> omega
                  have hc66 : c = 0x66 := by
                    have h : c.toNat = (0x66 : UInt8).toNat := by rw [h102]; decide
                    exact UInt8.toNat_inj.mp h
                  have hcell66 : m₀.cell? db (do' + i) = some (.byte 0x66) := by rw [hcell, hc66]
                  have hres : literalResult m₀ db do' i n = i + 5 :=
                    scalar_literalResult_false_val m₀ db do' i n hcell66 (by rw [← hjval]; exact hjzero)
                  obtain ⟨hspan, hreads⟩ :=
                    scalar_literal_false_reads m₀ db do' i n hcell66 hres
                  have hcells := scalar_literalReads_cells literalBytesFalse hreads
                  have hslice : (bs.drop i).take 5 = [0x66, 0x61, 0x6C, 0x73, 0x65] := by
                    apply scalar_take_drop_eq (v := [0x66, 0x61, 0x6C, 0x73, 0x65])
                    · simp only [List.length_cons, List.length_nil]
                      omega
                    · intro k hk
                      have hk5 : k < 5 := by
                        simpa only [List.length_cons, List.length_nil] using hk
                      have hik : i + k < bs.length := by omega
                      have hc1 : m₀.cell? db (do' + (i + k)) = some (.byte (bs.get ⟨i + k, hik⟩)) := by
                        simpa [Nat.add_assoc] using hbs (i + k) hik
                      have hc2 : m₀.cell? db (do' + (i + k)) =
                          some (.byte (literalBytesFalse.get ⟨k, hk⟩)) := by
                        have := hcells k hk
                        simpa [Nat.add_assoc] using this
                      rw [hc1] at hc2
                      injection hc2 with hh
                      injection hh with hh2
                      simp only [List.get?]
                      rw [List.getElem?_eq_getElem hik]
                      rw [List.getElem?_eq_getElem hk]
                      simpa [literalBytesFalse] using congrArg some hh2
                  have hjle : j ≤ n := by rw [hjval, hres]; omega
                  have hj0ne : j ≠ 0 := hjzero
                  have hload102 : m₀.load .u8 db (do' + i) = .ok (.int 102) := by
                    rw [hloadc, h102]
                    rfl
                  by_cases hcap3 : cap < 3
                  · obtain ⟨m2, hhalts, htwo, hframe⟩ :=
                      scalar_literal_capacity db tb do' to' i j n cap m₀ parserInvalidThen htape
                        hcap64 hj0ne hcap3
                    have hextern' : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                        .extern literalKernel
                          [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "j"),
                        .seq (.ite scalarZeroCond parserInvalidThen
                          (.ite parserCapCond parserCapThen
                            (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                              (scalarRecordThen 8 "j"))))
                          (.seq parserInvalidThen .stop)⟩
                        (.step ⟨scalarArmEnv db tb do' to' i j n cap, m₀,
                          .ite scalarZeroCond parserInvalidThen
                            (.ite parserCapCond parserCapThen
                              (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                                (scalarRecordThen 8 "j"))),
                          .seq parserInvalidThen .stop⟩) := by
                      simpa [hm1] using hextern
                    refine ⟨.int 4, m2, ?_, ?_⟩
                    · exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
                          (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
                            (HaltsTo.step hstepG (HaltsTo.step hstepH (HaltsTo.step hstepI
                              (HaltsTo.step hstepJ (HaltsTo.step hstepK (HaltsTo.step hstepL
                                (HaltsTo.step hextern' hhalts))))))))))))
                    · have hpend : scalarPending m₀ db do' n :=
                        ⟨i, hpre, hnw, ⟨hin, Or.inr (Or.inr (Or.inr (Or.inr hload102)))⟩⟩
                      exact ⟨db, tb, do', to', n, cap, rfl,
                        Or.inr ⟨hn8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                          ⟨hcap3, hpend, rfl, htwo, hframe⟩))))))⟩⟩
                  · have hcap3' : 3 ≤ cap := by omega
                    obtain ⟨m2, hhalts, hacc⟩ :=
                      scalar_literal_false_record db tb do' to' i j n cap m₀ dblk parserInvalidThen
                        hdb (scalarArmEnv_data db tb do' to' i j n cap)
                        (scalarArmEnv_i db tb do' to' i j n cap) hbnd hload102 htape hcap64 hj0ne
                        hcap3' (by omega) (by omega)
                    have hextern' : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                        .extern literalKernel
                          [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64] (some "j"),
                        .seq (.ite scalarZeroCond parserInvalidThen
                          (.ite parserCapCond parserCapThen
                            (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                              (scalarRecordThen 8 "j"))))
                          (.seq parserInvalidThen .stop)⟩
                        (.step ⟨scalarArmEnv db tb do' to' i j n cap, m₀,
                          .ite scalarZeroCond parserInvalidThen
                            (.ite parserCapCond parserCapThen
                              (.ite (scalarByteIs 0 116) (scalarRecordThen 7 "j")
                                (scalarRecordThen 8 "j"))),
                          .seq parserInvalidThen .stop⟩) := by
                      simpa [hm1] using hextern
                    refine ⟨.int 0, m2, ?_, ?_⟩
                    · exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
                          (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
                            (HaltsTo.step hstepG (HaltsTo.step hstepH (HaltsTo.step hstepI
                              (HaltsTo.step hstepJ (HaltsTo.step hstepK (HaltsTo.step hstepL
                                (HaltsTo.step hextern' hhalts))))))))))))
                    · refine ⟨db, tb, do', to', n, cap, rfl,
                        Or.inr ⟨hn8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩⟩
                      exact ⟨i, j, bs, hbslen, hbs, hpre, hnw, hslice, by rw [hjval, hres], hjle,
                        hcap3', rfl, hacc⟩

            · -- literal condition false: invalid
              have h116ne : c.toNat ≠ 116 := by intro h; exact hlit (Or.inl h)
              have h102ne : c.toNat ≠ 102 := by intro h; exact hlit (Or.inr h)
              have hlitfalse : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ scalarLiteralCond =
                  .ok false :=
                scalar_literal_cond_false (jsonLoopEnv db tb do' to' i n cap) m₀ dblk db do' i n c
                  hdb (scalarLoopEnv_data db tb do' to' i n cap)
                  (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap)
                  hi64 hn hin hbnd hloadc h116ne h102ne
              have hnumfalse : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ scalarNumberCond =
                  .ok false :=
                scalar_number_cond_false (jsonLoopEnv db tb do' to' i n cap) m₀ dblk db do' i n c
                  hdb (scalarLoopEnv_data db tb do' to' i n cap)
                  (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap)
                  hi64 hn hin hbnd hcell hloadc
                  (by
                    intro h45
                    exact hcnum (Or.inl h45))
                  (by
                    intro hdig
                    exact hcnum (Or.inr hdig))
              have hstepH : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                  .ite scalarNumberCond scalarNumberThen .skip, .seq R3 .stop⟩
                  (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                    .skip, .seq R3 .stop⟩) := Step.iteFalse hnumfalse
              have hstepI : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                  .skip, .seq R3 .stop⟩
                  (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, R3, .stop⟩) :=
                Step.skip (Resume.seq _ _ _ _)
              have hstepJ2 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, R3, .stop⟩
                  (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                    .ite scalarLiteralCond scalarLiteralThen .skip,
                    .seq parserInvalidThen .stop⟩) := Step.seq
              have hstepK2 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                  .ite scalarLiteralCond scalarLiteralThen .skip,
                  .seq parserInvalidThen .stop⟩
                  (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, .skip,
                    .seq parserInvalidThen .stop⟩) := Step.iteFalse hlitfalse
              have hstepL2 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, .skip,
                  .seq parserInvalidThen .stop⟩
                  (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, parserInvalidThen,
                    .stop⟩) := Step.skip (Resume.seq _ _ _ _)
              obtain ⟨m2, hhalts, htwo, hframe⟩ :=
                scalar_invalid_halts_stop (jsonLoopEnv db tb do' to' i n cap) tb to' cap m₀
                  (jsonLoopEnv_tape db tb do' to' i n cap) htape
              refine ⟨.int 1, m2, ?_, ?_⟩
              · exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
                  (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
                    (HaltsTo.step hstepG (HaltsTo.step hstepH (HaltsTo.step hstepI
                      (HaltsTo.step hstepJ2 (HaltsTo.step hstepK2 (HaltsTo.step hstepL2
                        hhalts)))))))))))
              · exact ⟨db, tb, do', to', n, cap, rfl,
                  Or.inr ⟨hn8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨rfl, htwo, hframe⟩))))))⟩⟩

      · -- past the buffer end: invalid
        have hieq : i = n := by omega
        have hstrfalse : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ scalarStringCond =
            .ok false :=
          scalar_string_cond_false_range (jsonLoopEnv db tb do' to' i n cap) m₀ i n
            (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap)
            (by omega) hn hin
        have hstepE : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
            .ite scalarStringCond scalarStringThen .skip, .seq R2 .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, .skip, .seq R2 .stop⟩) :=
          Step.iteFalse hstrfalse
        have hstepF : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, .skip, .seq R2 .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, R2, .stop⟩) :=
          Step.skip (Resume.seq _ _ _ _)
        have hstepG : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, R2, .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
              .ite scalarNumberCond scalarNumberThen .skip, .seq R3 .stop⟩) := Step.seq
        have hnumfalse : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ scalarNumberCond =
            .ok false :=
          scalar_number_cond_false_range (jsonLoopEnv db tb do' to' i n cap) m₀ i n
            (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap)
            (by omega) hn hin
        have hstepH : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
            .ite scalarNumberCond scalarNumberThen .skip, .seq R3 .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, .skip, .seq R3 .stop⟩) :=
          Step.iteFalse hnumfalse
        have hstepI : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, .skip, .seq R3 .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, R3, .stop⟩) :=
          Step.skip (Resume.seq _ _ _ _)
        have hstepJ : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, R3, .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
              .ite scalarLiteralCond scalarLiteralThen .skip, .seq parserInvalidThen .stop⟩) :=
          Step.seq
        have hlitfalse : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ scalarLiteralCond =
            .ok false :=
          scalar_literal_cond_false_range (jsonLoopEnv db tb do' to' i n cap) m₀ i n
            (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap)
            (by omega) hn hin
        have hstepK : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
            .ite scalarLiteralCond scalarLiteralThen .skip, .seq parserInvalidThen .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, .skip,
              .seq parserInvalidThen .stop⟩) := Step.iteFalse hlitfalse
        have hstepL : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, .skip,
            .seq parserInvalidThen .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, parserInvalidThen, .stop⟩) :=
          Step.skip (Resume.seq _ _ _ _)
        obtain ⟨m2, hhalts, htwo, hframe⟩ :=
          scalar_invalid_halts_stop (jsonLoopEnv db tb do' to' i n cap) tb to' cap m₀
            (jsonLoopEnv_tape db tb do' to' i n cap) htape
        refine ⟨.int 1, m2, ?_, ?_⟩
        · exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC
            (HaltsTo.step hstepD (HaltsTo.step hstepE (HaltsTo.step hstepF
              (HaltsTo.step hstepG (HaltsTo.step hstepH (HaltsTo.step hstepI
                (HaltsTo.step hstepJ (HaltsTo.step hstepK (HaltsTo.step hstepL hhalts)))))))))))
        · exact ⟨db, tb, do', to', n, cap, rfl,
            Or.inr ⟨hn8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨rfl, htwo, hframe⟩))))))⟩⟩



theorem jsonScalars_totalCorrect :
    SatisfiesTotal jsonScalarsFunc jsonScalarsContract := by
  intro args m hpre
  rcases hpre with ⟨db, tb, do', to', n, cap, hargs, hn64, hcap64, htape, hinp⟩
  subst hargs
  have hstep1 : Step ⟨jsonScalarsEnv db tb do' to' n cap, m, jsonScalarsFunc.body, .stop⟩
      (.step ⟨jsonScalarsEnv db tb do' to' n cap, m,
        .assign (.local "i") (.const (.int 0) .u64),
        .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) scalarTail)) .stop⟩) := Step.seq
  have hstep2 : Step ⟨jsonScalarsEnv db tb do' to' n cap, m,
      .assign (.local "i") (.const (.int 0) .u64),
      .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
        (.seq (.while parserWsCond parserWsBody) scalarTail)) .stop⟩
      (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
        .seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) scalarTail), .stop⟩) := by
    simpa [scalar_assign_i_step db tb do' to' n cap m] using
      Step_stepFun ⟨jsonScalarsEnv db tb do' to' n cap, m,
        .assign (.local "i") (.const (.int 0) .u64),
        .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) scalarTail)) .stop⟩
  have hstep3 : Step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
      .seq (.ite parserLimitCond parserLimitThen .skip)
        (.seq (.while parserWsCond parserWsBody) scalarTail), .stop⟩
      (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
        .ite parserLimitCond parserLimitThen .skip,
        .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩) := Step.seq
  by_cases h8 : 8 < n
  · have hcond : evalCond (jsonScalarsLoopEnv db tb do' to' 0 n cap) m parserLimitCond =
        .ok true :=
      json_limit_cond_gt db tb do' to' 0 n cap m hn64 h8
    have hstep4 : Step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
        .ite parserLimitCond parserLimitThen .skip,
        .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩
        (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m, parserLimitThen,
          .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩) :=
      Step.iteTrue hcond
    obtain ⟨m', hhalts, htwo, hframe⟩ :=
      scalar_limit_halts db tb do' to' n cap m htape h8 hn64
    refine ⟨.int 2, m', ?_, ?_⟩
    · exact HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
        (HaltsTo.step hstep4 hhalts)))
    · exact ⟨db, tb, do', to', n, cap, rfl, Or.inl ⟨h8, rfl, htwo, hframe⟩⟩
  · have hn8 : n ≤ 8 := by omega
    have hcond : evalCond (jsonScalarsLoopEnv db tb do' to' 0 n cap) m parserLimitCond =
        .ok false :=
      json_limit_cond_le db tb do' to' 0 n cap m hn64 h8
    have hstep4 : Step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
        .ite parserLimitCond parserLimitThen .skip,
        .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩
        (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m, .skip,
          .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩) :=
      Step.iteFalse hcond
    have hstep5 : Step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m, .skip,
        .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩
        (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
          .seq (.while parserWsCond parserWsBody) scalarTail, .stop⟩) :=
      Step.skip (Resume.seq _ _ _ _)
    have hstep6 : Step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
        .seq (.while parserWsCond parserWsBody) scalarTail, .stop⟩
        (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 n cap, m,
          .while parserWsCond parserWsBody, .seq scalarTail .stop⟩) := Step.seq
    have hinb : m.inBounds db do' n = true := by
      rcases hinp with hbig | hsl
      · omega
      · exact hsl.2.1
    have hread : wsReadable m db do' n := by
      rcases hinp with hbig | hsl
      · omega
      · exact hsl.2.2
    cases hdb : m.blocks db with
    | none => simp [Mem.inBounds, hdb] at hinb
    | some dblk =>
      obtain ⟨v, m', hhalts, hpost⟩ :=
        json_ws_total_for dblk db tb do' to' n cap m scalarTail
          (fun v m' => jsonScalarsPost [.ptr db do', .int (n : Int), .ptr tb to',
            .int (cap : Int)] m v m')
          hdb htape hinb hn64 hn8 hread hcap64
          (fun i hi hpre hstop =>
            jsonScalars_tail_total db tb do' to' i n cap m htape hinb hn64 hn8 hread hi
              hpre hstop hcap64)
      refine ⟨v, m', ?_, hpost⟩
      exact HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
        (HaltsTo.step hstep4 (HaltsTo.step hstep5 (HaltsTo.step hstep6 hhalts)))))


theorem jsonScalars_verified :
    Verified jsonScalarsFunc jsonScalarsContract :=
  satisfiesTotal_verified jsonScalars_totalCorrect

/-! ## Slice proof apparatus -/

/-- A `u8` load from a cell holding a byte succeeds with that byte's value. -/
private theorem scalar_load_of_cell {m : Mem} {b : Block} {o : Offset} {c : UInt8}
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

/-- The whitespace loop stops at the first non-whitespace byte: two prefixes
that stop at non-whitespace bytes stop at the same index. -/
private theorem scalar_ws_stop_unique {m : Mem} {db : Block} {do' : Offset}
    {n i k : Nat} (hkn : k < n)
    (hpi : wsPrefix m db do' 0 i) (hsi : i = n ∨ wsNonWs m db do' i)
    (hpk : wsPrefix m db do' 0 k) (hnk : wsNonWs m db do' k) :
    i = k := by
  rcases Nat.lt_trichotomy i k with hlt | heq | hgt
  · obtain ⟨x, hx, hwx⟩ := hpk i (Nat.zero_le i) hlt
    rcases hsi with hin | hnwi
    · omega
    · obtain ⟨y, hy, hwy⟩ := hnwi
      have hxy : x = y := by
        have h1 : (Val.int x : Val) = .int y := by simpa using hx.symm.trans hy
        injection h1
      exact absurd (hxy ▸ hwx) hwy
  · exact heq
  · obtain ⟨x, hx, hwx⟩ := hpi k (Nat.zero_le k) hgt
    obtain ⟨y, hy, hwy⟩ := hnk
    have hxy : x = y := by
      have h1 : (Val.int x : Val) = .int y := by simpa using hx.symm.trans hy
      injection h1
    exact absurd (hxy ▸ hwx) hwy

/-- A concrete null literal at the cursor is a four-byte null cell run. -/
private theorem scalar_jsonNullAt_of_take {m : Mem} {db : Block} {do' : Offset}
    {bs : List UInt8} {k : Nat}
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hspan : k + 4 ≤ bs.length)
    (htake : (bs.drop k).take 4 = [0x6E, 0x75, 0x6C, 0x6C]) :
    jsonNullAt m db do' k := by
  have hgetj : ∀ j, j < 4 →
      bs[k + j]? = ([0x6E, 0x75, 0x6C, 0x6C] : List UInt8)[j]? := by
    intro j hj
    have h1 : ((bs.drop k).take 4)[j]? = ([0x6E, 0x75, 0x6C, 0x6C] : List UInt8)[j]? := by
      rw [htake]
    rw [List.getElem?_take, if_pos hj, List.getElem?_drop] at h1
    simpa [Nat.add_comm] using h1
  have hb0 : bs[k + 0]? = some 0x6E := by
    have h := hgetj 0 (by decide); simpa using h
  have hb1 : bs[k + 1]? = some 0x75 := by
    have h := hgetj 1 (by decide); simpa using h
  have hb2 : bs[k + 2]? = some 0x6C := by
    have h := hgetj 2 (by decide); simpa using h
  have hb3 : bs[k + 3]? = some 0x6C := by
    have h := hgetj 3 (by decide); simpa using h
  have hload0 : m.load .u8 db (do' + k) = .ok (.int 110) := by
    have hbl : k + 0 < bs.length := by omega
    have hg : bs.get ⟨k + 0, hbl⟩ = 0x6E := by
      have h := hb0
      rw [List.getElem?_eq_getElem hbl] at h
      exact Option.some.inj h
    have hcell := hbytes (k + 0) hbl
    rw [hg] at hcell
    have hl := scalar_load_of_cell hcell
    simpa using hl
  have hload1 : m.load .u8 db (do' + k + 1) = .ok (.int 117) := by
    have hbl : k + 1 < bs.length := by omega
    have hg : bs.get ⟨k + 1, hbl⟩ = 0x75 := by
      have h := hb1
      rw [List.getElem?_eq_getElem hbl] at h
      exact Option.some.inj h
    have hcell := hbytes (k + 1) hbl
    rw [hg] at hcell
    have hl := scalar_load_of_cell hcell
    simpa [Nat.add_assoc] using hl
  have hload2 : m.load .u8 db (do' + k + 2) = .ok (.int 108) := by
    have hbl : k + 2 < bs.length := by omega
    have hg : bs.get ⟨k + 2, hbl⟩ = 0x6C := by
      have h := hb2
      rw [List.getElem?_eq_getElem hbl] at h
      exact Option.some.inj h
    have hcell := hbytes (k + 2) hbl
    rw [hg] at hcell
    have hl := scalar_load_of_cell hcell
    simpa [Nat.add_assoc] using hl
  have hload3 : m.load .u8 db (do' + k + 3) = .ok (.int 108) := by
    have hbl : k + 3 < bs.length := by omega
    have hg : bs.get ⟨k + 3, hbl⟩ = 0x6C := by
      have h := hb3
      rw [List.getElem?_eq_getElem hbl] at h
      exact Option.some.inj h
    have hcell := hbytes (k + 3) hbl
    rw [hg] at hcell
    have hl := scalar_load_of_cell hcell
    simpa [Nat.add_assoc] using hl
  exact ⟨hload0, hload1, hload2, hload3⟩

/-- Run the entry on a bounded input, given the scalar tail's behaviour at the
whitespace loop's stop index. -/
private theorem jsonScalars_run_entry {db tb : Block} {do' to' : Offset}
    {m : Mem} {bs : List UInt8} {cap : Nat} {P : Mem → Prop}
    (hpre : jsonScalarsPre [.ptr db do', .int (bs.length : Int),
      .ptr tb to', .int (cap : Int)] m)
    (hlen : bs.length ≤ 8)
    (htail : ∀ (i : Nat), i ≤ bs.length → wsPrefix m db do' 0 i →
      (i = bs.length ∨ wsNonWs m db do' i) →
      ∃ m', HaltsTo ⟨jsonLoopEnv db tb do' to' i bs.length cap, m, scalarTail, .stop⟩
        (.ret (.int 0) m') ∧ P m') :
    ∃ m', HaltsTo (initState jsonScalarsFunc
        [.ptr db do', .int (bs.length : Int), .ptr tb to', .int (cap : Int)] m)
        (.ret (.int 0) m') ∧ P m' := by
  obtain ⟨db₀, tb₀, do₀, to₀, n₀, cap₀, hargs, hn64, hcap64, htape, hinp⟩ := hpre
  simp only [List.cons.injEq, and_true] at hargs
  rcases hargs with ⟨e1, e2, e3, e4⟩
  injection e1 with hdb hdo
  injection e2 with h2
  injection e3 with htb hto
  injection e4 with h4
  subst hdb; subst hdo; subst htb; subst hto
  have hn₀ : n₀ = bs.length := by exact_mod_cast h2.symm
  have hcap₀ : cap₀ = cap := by exact_mod_cast h4.symm
  subst hn₀
  have htape' : jsonTapePre m tb to' cap := by
    have h := htape
    rw [hcap₀] at h
    exact h
  have hcap64' : cap < 2 ^ 64 := by
    have h := hcap64
    rw [hcap₀] at h
    exact h
  have hinb : m.inBounds db do' bs.length = true := by
    rcases hinp with hbig | hsl
    · omega
    · exact hsl.2.1
  have hread : wsReadable m db do' bs.length := by
    rcases hinp with hbig | hsl
    · omega
    · exact hsl.2.2
  have hstep1 : Step ⟨jsonScalarsEnv db tb do' to' bs.length cap, m,
      jsonScalarsFunc.body, .stop⟩
      (.step ⟨jsonScalarsEnv db tb do' to' bs.length cap, m,
        .assign (.local "i") (.const (.int 0) .u64),
        .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) scalarTail)) .stop⟩) := Step.seq
  have hstep2 : Step ⟨jsonScalarsEnv db tb do' to' bs.length cap, m,
      .assign (.local "i") (.const (.int 0) .u64),
      .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
        (.seq (.while parserWsCond parserWsBody) scalarTail)) .stop⟩
      (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 bs.length cap, m,
        .seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) scalarTail), .stop⟩) := by
    simpa [scalar_assign_i_step db tb do' to' bs.length cap m] using
      Step_stepFun ⟨jsonScalarsEnv db tb do' to' bs.length cap, m,
        .assign (.local "i") (.const (.int 0) .u64),
        .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) scalarTail)) .stop⟩
  have hstep3 : Step ⟨jsonScalarsLoopEnv db tb do' to' 0 bs.length cap, m,
      .seq (.ite parserLimitCond parserLimitThen .skip)
        (.seq (.while parserWsCond parserWsBody) scalarTail), .stop⟩
      (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 bs.length cap, m,
        .ite parserLimitCond parserLimitThen .skip,
        .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩) := Step.seq
  have hcond : evalCond (jsonScalarsLoopEnv db tb do' to' 0 bs.length cap) m
      parserLimitCond = .ok false :=
    json_limit_cond_le db tb do' to' 0 bs.length cap m hn64 (by omega)
  have hstep4 : Step ⟨jsonScalarsLoopEnv db tb do' to' 0 bs.length cap, m,
      .ite parserLimitCond parserLimitThen .skip,
      .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩
      (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 bs.length cap, m, .skip,
        .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩) :=
    Step.iteFalse hcond
  have hstep5 : Step ⟨jsonScalarsLoopEnv db tb do' to' 0 bs.length cap, m, .skip,
      .seq (.seq (.while parserWsCond parserWsBody) scalarTail) .stop⟩
      (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 bs.length cap, m,
        .seq (.while parserWsCond parserWsBody) scalarTail, .stop⟩) :=
    Step.skip (Resume.seq _ _ _ _)
  have hstep6 : Step ⟨jsonScalarsLoopEnv db tb do' to' 0 bs.length cap, m,
      .seq (.while parserWsCond parserWsBody) scalarTail, .stop⟩
      (.step ⟨jsonScalarsLoopEnv db tb do' to' 0 bs.length cap, m,
        .while parserWsCond parserWsBody, .seq scalarTail .stop⟩) := Step.seq
  cases hdb : m.blocks db with
  | none => simp [Mem.inBounds, hdb] at hinb
  | some dblk =>
    obtain ⟨v, m', hhalts, hpost⟩ :=
      json_ws_total_for dblk db tb do' to' bs.length cap m scalarTail
        (fun v m' => v = .int 0 ∧ P m')
        hdb htape' hinb hn64 hlen hread hcap64'
        (fun i hi hprei hstopi => by
          obtain ⟨m', h, hp⟩ := htail i hi hprei hstopi
          exact ⟨.int 0, m', h, rfl, hp⟩)
    rw [hpost.1] at hhalts
    exact ⟨m', HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
      (HaltsTo.step hstep4 (HaltsTo.step hstep5 (HaltsTo.step hstep6 hhalts))))),
      hpost.2⟩

/-- The null value at the whitespace-stopped cursor is consumed and recorded. -/
private theorem jsonScalars_null_slice {db tb : Block} {do' to' : Offset}
    {m : Mem} {bs : List UInt8} {k cap : Nat}
    (hpre : jsonScalarsPre [.ptr db do', .int (bs.length : Int),
      .ptr tb to', .int (cap : Int)] m)
    (hlen : bs.length ≤ 8)
    (hws : wsPrefix m db do' 0 k) (hnw : wsNonWs m db do' k)
    (hnull : jsonNullAt m db do' k) (hspan : k + 4 ≤ bs.length) (hcap : 3 ≤ cap) :
    ∃ m', HaltsTo (initState jsonScalarsFunc
        [.ptr db do', .int (bs.length : Int), .ptr tb to', .int (cap : Int)] m)
        (.ret (.int 0) m') ∧
      m'.load .u64 tb (to' + 16) =
        .ok (.int (encodeRecord .null k (k + 4) : Int)) ∧
      decodeRecord (encodeRecord .null k (k + 4)) = some ⟨.null, k, k + 4⟩ ∧
      jsonFrame m m' tb to' 24 := by
  have hklt : k < bs.length := by omega
  obtain ⟨m', hhalt, hload, hdec, hframe⟩ :=
    jsonScalars_run_entry (P := fun m' =>
      m'.load .u64 tb (to' + 16) =
        .ok (.int (encodeRecord .null k (k + 4) : Int)) ∧
      decodeRecord (encodeRecord .null k (k + 4)) = some ⟨.null, k, k + 4⟩ ∧
      jsonFrame m m' tb to' 24) hpre hlen (fun i hi hprei hstopi => by
        have hik : i = k := scalar_ws_stop_unique hklt hprei hstopi hws hnw
        rw [hik]
        obtain ⟨m2, hhalt, hacc⟩ :=
          scalar_null_then db tb do' to' k bs.length cap m hpre hlen (by omega) hws hnw
            hspan hnull hcap
        exact ⟨m2, hhalt, hacc.2.1, hacc.2.2.1, hacc.2.2.2.2⟩)
  exact ⟨m', hhalt, hload, hdec, hframe⟩

/-! ## S6 — Grammar-agreement arm corollaries -/

theorem jsonScalars_string_slice {db tb : Block} {do' to' : Offset}
    {m : Mem} {bs : List UInt8} {k L cap : Nat}
    (hpre : jsonScalarsPre [.ptr db do', .int (bs.length : Int),
      .ptr tb to', .int (cap : Int)] m)
    (hlen : bs.length ≤ 8)
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hws : wsPrefix m db do' 0 k) (hnw : wsNonWs m db do' k)
    (hq : bs.get? k = some 0x22)
    (hscan : scanAhead (bs.drop (k + 1)) = some L)
    (hspan : k + 1 + L ≤ bs.length) (hcap : 3 ≤ cap) :
    ∃ m', HaltsTo (initState jsonScalarsFunc
        [.ptr db do', .int (bs.length : Int), .ptr tb to', .int (cap : Int)] m)
        (.ret (.int 0) m') ∧
      m'.load .u64 tb (to' + 16) =
        .ok (.int (encodeRecord .string k (k + 1 + L) : Int)) ∧
      decodeRecord (encodeRecord .string k (k + 1 + L)) =
        some ⟨.string, k, k + 1 + L⟩ ∧
      TokSpell bs ⟨.string, k, k + 1 + L⟩ ∧
      StructValid [.string] ∧ jsonFrame m m' tb to' 24 := by
  have hklt : k < bs.length := get?_some_lt hq
  obtain ⟨m', hhalt, hload, hdec, hframe⟩ :=
    jsonScalars_run_entry (P := fun m' =>
      m'.load .u64 tb (to' + 16) =
        .ok (.int (encodeRecord .string k (k + 1 + L) : Int)) ∧
      decodeRecord (encodeRecord .string k (k + 1 + L)) =
        some ⟨.string, k, k + 1 + L⟩ ∧
      jsonFrame m m' tb to' 24) hpre hlen (fun i hi hprei hstopi => by
        have hik : i = k := scalar_ws_stop_unique hklt hprei hstopi hws hnw
        rw [hik]
        obtain ⟨m2, hhalt, hacc⟩ :=
          scalar_string_then hpre hlen hbytes hq hscan hspan hcap
        exact ⟨m2, hhalt, hacc.2.1, hacc.2.2.1, hacc.2.2.2.2⟩)
  refine ⟨m', hhalt, hload, hdec, ?_, ?_, hframe⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show k < 2 ^ 30
      omega
    · show k + 1 + L < 2 ^ 30
      omega
    · show k ≤ k + 1 + L
      omega
    · refine ⟨hq, ?_⟩
      have hsub : k + 1 + L - k - 1 = L := by omega
      simpa [hsub] using hscan
  · exact V.atom (by decide)

theorem jsonScalars_number_slice {db tb : Block} {do' to' : Offset}
    {m : Mem} {bs : List UInt8} {k cap : Nat}
    (hpre : jsonScalarsPre [.ptr db do', .int (bs.length : Int),
      .ptr tb to', .int (cap : Int)] m)
    (hlen : bs.length ≤ 8)
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hws : wsPrefix m db do' 0 k) (hnw : wsNonWs m db do' k)
    (hnum : RfcNumber (runOf bs k) = true) (hcap : 3 ≤ cap) :
    ∃ m', HaltsTo (initState jsonScalarsFunc
        [.ptr db do', .int (bs.length : Int), .ptr tb to', .int (cap : Int)] m)
        (.ret (.int 0) m') ∧
      m'.load .u64 tb (to' + 16) =
        .ok (.int (encodeRecord .number k (scalarEnd bs k) : Int)) ∧
      decodeRecord (encodeRecord .number k (scalarEnd bs k)) =
        some ⟨.number, k, scalarEnd bs k⟩ ∧
      TokSpell bs ⟨.number, k, scalarEnd bs k⟩ ∧
      StructValid [.number] ∧
      k < scalarEnd bs k ∧ scalarEnd bs k ≤ bs.length ∧
      jsonFrame m m' tb to' 24 := by
  have hne : runOf bs k ≠ [] := by
    intro hnil
    rw [hnil, RfcNumber_nil] at hnum
    exact Bool.noConfusion hnum
  have hlenpos : 0 < (runOf bs k).length := by
    cases hr : runOf bs k with
    | nil => exact absurd hr hne
    | cons a as => simp
  have hleLen : (runOf bs k).length ≤ bs.length - k := by
    unfold runOf
    rw [List.length_take, List.length_drop]
    exact Nat.min_le_right _ _
  have hklt : k < bs.length := by omega
  have hscgt : k < scalarEnd bs k := by
    have h := runOf_length bs k
    omega
  have hscle : scalarEnd bs k ≤ bs.length := scalarEnd_le_length (by omega)
  have hstart : bs.get? k = some 0x2D ∨
      ∃ d : UInt8, bs.get? k = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
    cases hr : runOf bs k with
    | nil => exact absurd hr hne
    | cons a as =>
      have hhead : (runOf bs k).head? = some a := by rw [hr]; rfl
      have hget := runOf_head hne hhead
      have hR : RfcNumber (a :: as) = true := by rw [← hr]; exact hnum
      rcases RfcNumber_head_digit_or_minus hR a rfl with hd | hm
      · right
        have hda : 48 ≤ a.toNat ∧ a.toNat ≤ 57 := by
          have := of_decide_eq_true hd
          simpa [isDigitByte] using this
        exact ⟨a, hget, hda.1, hda.2⟩
      · left
        rw [hget, hm]
  obtain ⟨m', hhalt, hload, hdec, hframe⟩ :=
    jsonScalars_run_entry (P := fun m' =>
      m'.load .u64 tb (to' + 16) =
        .ok (.int (encodeRecord .number k (scalarEnd bs k) : Int)) ∧
      decodeRecord (encodeRecord .number k (scalarEnd bs k)) =
        some ⟨.number, k, scalarEnd bs k⟩ ∧
      jsonFrame m m' tb to' 24) hpre hlen (fun i hi hprei hstopi => by
        have hik : i = k := scalar_ws_stop_unique hklt hprei hstopi hws hnw
        rw [hik]
        obtain ⟨m2, hhalt, hacc⟩ :=
          scalar_number_then hpre hlen hbytes hstart hnum hcap
        exact ⟨m2, hhalt, hacc.2.1, hacc.2.2.1, hacc.2.2.2.2⟩)
  refine ⟨m', hhalt, hload, hdec, ?_, V.atom (by decide), hscgt, hscle, hframe⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show k < 2 ^ 30
      omega
    · show scalarEnd bs k < 2 ^ 30
      omega
    · show k ≤ scalarEnd bs k
      omega
    · show RfcNumber (tokSpan bs ⟨.number, k, scalarEnd bs k⟩) = true
      simpa [tokSpan, runOf] using hnum

theorem jsonScalars_true_slice {db tb : Block} {do' to' : Offset}
    {m : Mem} {bs : List UInt8} {k cap : Nat}
    (hpre : jsonScalarsPre [.ptr db do', .int (bs.length : Int),
      .ptr tb to', .int (cap : Int)] m)
    (hlen : bs.length ≤ 8)
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hws : wsPrefix m db do' 0 k) (hnw : wsNonWs m db do' k)
    (htrue : (bs.drop k).take 4 = [0x74, 0x72, 0x75, 0x65])
    (hspan : k + 4 ≤ bs.length) (hcap : 3 ≤ cap) :
    ∃ m', HaltsTo (initState jsonScalarsFunc
        [.ptr db do', .int (bs.length : Int), .ptr tb to', .int (cap : Int)] m)
        (.ret (.int 0) m') ∧
      m'.load .u64 tb (to' + 16) =
        .ok (.int (encodeRecord .boolTrue k (k + 4) : Int)) ∧
      decodeRecord (encodeRecord .boolTrue k (k + 4)) =
        some ⟨.boolTrue, k, k + 4⟩ ∧
      TokSpell bs ⟨.boolTrue, k, k + 4⟩ ∧
      StructValid [.boolTrue] ∧ jsonFrame m m' tb to' 24 := by
  have hklt : k < bs.length := by omega
  obtain ⟨m', hhalt, hload, hdec, hframe⟩ :=
    jsonScalars_run_entry (P := fun m' =>
      m'.load .u64 tb (to' + 16) =
        .ok (.int (encodeRecord .boolTrue k (k + 4) : Int)) ∧
      decodeRecord (encodeRecord .boolTrue k (k + 4)) =
        some ⟨.boolTrue, k, k + 4⟩ ∧
      jsonFrame m m' tb to' 24) hpre hlen (fun i hi hprei hstopi => by
        have hik : i = k := scalar_ws_stop_unique hklt hprei hstopi hws hnw
        rw [hik]
        obtain ⟨m2, hhalt, hacc⟩ :=
          scalar_literal_then (kind := .boolTrue) (j := k + 4) hpre hlen hbytes hcap
            (Or.inl ⟨rfl, by omega, hspan, htrue⟩)
        exact ⟨m2, hhalt, hacc.2.1, hacc.2.2.1, hacc.2.2.2.2⟩)
  refine ⟨m', hhalt, hload, hdec, ?_, ?_, hframe⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show k < 2 ^ 30
      omega
    · show k + 4 < 2 ^ 30
      omega
    · show k ≤ k + 4
      omega
    · show LitSpell bs ⟨.boolTrue, k, k + 4⟩ [0x74, 0x72, 0x75, 0x65]
      constructor
      · show k + 4 = k + [0x74, 0x72, 0x75, 0x65].length
        simp
      · have hsub : k + 4 - k = 4 := by omega
        simpa [tokSpan, hsub] using htrue
  · exact V.atom (by decide)

theorem jsonScalars_false_slice {db tb : Block} {do' to' : Offset}
    {m : Mem} {bs : List UInt8} {k cap : Nat}
    (hpre : jsonScalarsPre [.ptr db do', .int (bs.length : Int),
      .ptr tb to', .int (cap : Int)] m)
    (hlen : bs.length ≤ 8)
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hws : wsPrefix m db do' 0 k) (hnw : wsNonWs m db do' k)
    (hfalse : (bs.drop k).take 5 = [0x66, 0x61, 0x6C, 0x73, 0x65])
    (hspan : k + 5 ≤ bs.length) (hcap : 3 ≤ cap) :
    ∃ m', HaltsTo (initState jsonScalarsFunc
        [.ptr db do', .int (bs.length : Int), .ptr tb to', .int (cap : Int)] m)
        (.ret (.int 0) m') ∧
      m'.load .u64 tb (to' + 16) =
        .ok (.int (encodeRecord .boolFalse k (k + 5) : Int)) ∧
      decodeRecord (encodeRecord .boolFalse k (k + 5)) =
        some ⟨.boolFalse, k, k + 5⟩ ∧
      TokSpell bs ⟨.boolFalse, k, k + 5⟩ ∧
      StructValid [.boolFalse] ∧ jsonFrame m m' tb to' 24 := by
  have hklt : k < bs.length := by omega
  obtain ⟨m', hhalt, hload, hdec, hframe⟩ :=
    jsonScalars_run_entry (P := fun m' =>
      m'.load .u64 tb (to' + 16) =
        .ok (.int (encodeRecord .boolFalse k (k + 5) : Int)) ∧
      decodeRecord (encodeRecord .boolFalse k (k + 5)) =
        some ⟨.boolFalse, k, k + 5⟩ ∧
      jsonFrame m m' tb to' 24) hpre hlen (fun i hi hprei hstopi => by
        have hik : i = k := scalar_ws_stop_unique hklt hprei hstopi hws hnw
        rw [hik]
        obtain ⟨m2, hhalt, hacc⟩ :=
          scalar_literal_then (kind := .boolFalse) (j := k + 5) hpre hlen hbytes hcap
            (Or.inr ⟨rfl, by omega, hspan, hfalse⟩)
        exact ⟨m2, hhalt, hacc.2.1, hacc.2.2.1, hacc.2.2.2.2⟩)
  refine ⟨m', hhalt, hload, hdec, ?_, ?_, hframe⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show k < 2 ^ 30
      omega
    · show k + 5 < 2 ^ 30
      omega
    · show k ≤ k + 5
      omega
    · show LitSpell bs ⟨.boolFalse, k, k + 5⟩ [0x66, 0x61, 0x6C, 0x73, 0x65]
      constructor
      · show k + 5 = k + [0x66, 0x61, 0x6C, 0x73, 0x65].length
        simp
      · have hsub : k + 5 - k = 5 := by omega
        simpa [tokSpan, hsub] using hfalse
  · exact V.atom (by decide)

theorem jsonScalars_tokenAt_accept {db tb : Block} {do' to' : Offset}
    {m : Mem} {bs : List UInt8} {k cap : Nat} {tk : Json.Token}
    (hpre : jsonScalarsPre [.ptr db do', .int (bs.length : Int),
      .ptr tb to', .int (cap : Int)] m)
    (hlen : bs.length ≤ 8)
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hws : wsPrefix m db do' 0 k) (hnw : wsNonWs m db do' k)
    (hcap : 3 ≤ cap)
    (htk : tokenAt bs k = some tk)
    (hkind : tk.kind = .string ∨ tk.kind = .number ∨
      tk.kind = .boolTrue ∨ tk.kind = .boolFalse ∨ tk.kind = .null) :
    ∃ m', HaltsTo (initState jsonScalarsFunc
        [.ptr db do', .int (bs.length : Int), .ptr tb to', .int (cap : Int)] m)
        (.ret (.int 0) m') ∧
      m'.load .u64 tb (to' + 16) =
        .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)) ∧
      decodeRecord (encodeRecord tk.kind tk.start tk.stop) = some tk ∧
      TokSpell bs tk ∧ StructValid [tk.kind] ∧
      tk.start = k ∧ jsonFrame m m' tb to' 24 := by
  have h30 : bs.length < 2 ^ 30 := by omega
  obtain ⟨hstart, hstopgt, hstople, htok⟩ := tokenAt_spec h30 htk
  rcases hkind with hkstr | hknum | hktrue | hkfalse | hknull
  · have hsp : bs.get? tk.start = some 0x22 ∧
        scanAhead (bs.drop (tk.start + 1)) = some (tk.stop - tk.start - 1) := by
      have h := htok
      unfold TokSpell at h
      rw [hkstr] at h
      exact h.2.2.2
    obtain ⟨hq, hscan⟩ := hsp
    have hq' : bs.get? k = some 0x22 := by rw [← hstart]; exact hq
    have hscan' : scanAhead (bs.drop (k + 1)) = some (tk.stop - k - 1) := by
      rw [← hstart]; exact hscan
    have hklt : k < tk.stop := hstopgt
    have hstopEq : tk.stop = k + 1 + (tk.stop - k - 1) := by omega
    have hspan : k + 1 + (tk.stop - k - 1) ≤ bs.length := by omega
    obtain ⟨m', hhalt, hload, hdec, -, hstruct, hframe⟩ :=
      jsonScalars_string_slice hpre hlen hbytes hws hnw hq' hscan' hspan hcap
    have htkEq : tk = ⟨.string, k, k + 1 + (tk.stop - k - 1)⟩ := by
      cases tk
      subst hkstr
      dsimp only at *
      rw [hstart]
      exact congrArg (fun z => (⟨.string, k, z⟩ : Json.Token)) hstopEq
    refine ⟨m', hhalt, ?_, ?_, htok, ?_, hstart, hframe⟩
    · rw [hkstr, hstart, hstopEq]; exact hload
    · rw [hkstr, hstart, hstopEq, hdec]
      exact congrArg some htkEq.symm
    · rw [hkstr]; exact hstruct
  · have hnumSpec := tokenAt_number_spec htk hknum
    obtain ⟨hstopNum, hR⟩ := hnumSpec
    have hne : runOf bs k ≠ [] := by
      intro hnil
      rw [hnil, RfcNumber_nil] at hR
      exact Bool.noConfusion hR
    have hlenpos : 0 < (runOf bs k).length := by
      cases hr : runOf bs k with
      | nil => exact absurd hr hne
      | cons a as => simp
    have hleLen : (runOf bs k).length ≤ bs.length - k := by
      unfold runOf
      rw [List.length_take, List.length_drop]
      exact Nat.min_le_right _ _
    have hklt : k < bs.length := by omega
    have hstopNum' : tk.stop = scalarEnd bs k := hstopNum
    obtain ⟨m', hhalt, hload, hdec, -, hstruct, hlt, hle, hframe⟩ :=
      jsonScalars_number_slice hpre hlen hbytes hws hnw hR hcap
    have htkEq : tk = ⟨.number, k, scalarEnd bs k⟩ := by
      cases tk
      subst hknum
      dsimp only at *
      rw [hstart]
      exact congrArg (fun z => (⟨.number, k, z⟩ : Json.Token)) hstopNum'
    refine ⟨m', hhalt, ?_, ?_, htok, ?_, hstart, hframe⟩
    · rw [hknum, hstart, hstopNum']; exact hload
    · rw [hknum, hstart, hstopNum', hdec]
      exact congrArg some htkEq.symm
    · rw [hknum]; exact hstruct
  · have hsp : LitSpell bs tk [0x74, 0x72, 0x75, 0x65] := by
      have h := htok
      unfold TokSpell at h
      rw [hktrue] at h
      exact h.2.2.2
    obtain ⟨hstopLit, hspanLit⟩ := hsp
    have hstop4 : tk.stop = k + 4 := by
      rw [hstart] at hstopLit
      simpa using hstopLit
    have htake : (bs.drop k).take 4 = [0x74, 0x72, 0x75, 0x65] := by
      have h := hspanLit
      unfold tokSpan at h
      rw [hstart, hstop4] at h
      simpa [Nat.add_sub_cancel_left] using h
    have hspan4 : k + 4 ≤ bs.length := by omega
    obtain ⟨m', hhalt, hload, hdec, -, hstruct, hframe⟩ :=
      jsonScalars_true_slice hpre hlen hbytes hws hnw htake hspan4 hcap
    have htkEq : tk = ⟨.boolTrue, k, k + 4⟩ := by
      cases tk
      subst hktrue
      dsimp only at *
      rw [hstart]
      exact congrArg (fun z => (⟨.boolTrue, k, z⟩ : Json.Token)) hstop4
    refine ⟨m', hhalt, ?_, ?_, htok, ?_, hstart, hframe⟩
    · rw [hktrue, hstart, hstop4]; exact hload
    · rw [hktrue, hstart, hstop4, hdec]
      exact congrArg some htkEq.symm
    · rw [hktrue]; exact hstruct
  · have hsp : LitSpell bs tk [0x66, 0x61, 0x6C, 0x73, 0x65] := by
      have h := htok
      unfold TokSpell at h
      rw [hkfalse] at h
      exact h.2.2.2
    obtain ⟨hstopLit, hspanLit⟩ := hsp
    have hstop5 : tk.stop = k + 5 := by
      rw [hstart] at hstopLit
      simpa using hstopLit
    have htake : (bs.drop k).take 5 = [0x66, 0x61, 0x6C, 0x73, 0x65] := by
      have h := hspanLit
      unfold tokSpan at h
      rw [hstart, hstop5] at h
      simpa [Nat.add_sub_cancel_left] using h
    have hspan5 : k + 5 ≤ bs.length := by omega
    obtain ⟨m', hhalt, hload, hdec, -, hstruct, hframe⟩ :=
      jsonScalars_false_slice hpre hlen hbytes hws hnw htake hspan5 hcap
    have htkEq : tk = ⟨.boolFalse, k, k + 5⟩ := by
      cases tk
      subst hkfalse
      dsimp only at *
      rw [hstart]
      exact congrArg (fun z => (⟨.boolFalse, k, z⟩ : Json.Token)) hstop5
    refine ⟨m', hhalt, ?_, ?_, htok, ?_, hstart, hframe⟩
    · rw [hkfalse, hstart, hstop5]; exact hload
    · rw [hkfalse, hstart, hstop5, hdec]
      exact congrArg some htkEq.symm
    · rw [hkfalse]; exact hstruct
  · have hsp : LitSpell bs tk [0x6E, 0x75, 0x6C, 0x6C] := by
      have h := htok
      unfold TokSpell at h
      rw [hknull] at h
      exact h.2.2.2
    obtain ⟨hstopLit, hspanLit⟩ := hsp
    have hstop4 : tk.stop = k + 4 := by
      rw [hstart] at hstopLit
      simpa using hstopLit
    have htake : (bs.drop k).take 4 = [0x6E, 0x75, 0x6C, 0x6C] := by
      have h := hspanLit
      unfold tokSpan at h
      rw [hstart, hstop4] at h
      simpa [Nat.add_sub_cancel_left] using h
    have hspan4 : k + 4 ≤ bs.length := by omega
    have hnull : jsonNullAt m db do' k :=
      scalar_jsonNullAt_of_take hbytes hspan4 htake
    obtain ⟨m', hhalt, hload, hdec, hframe⟩ :=
      jsonScalars_null_slice hpre hlen hws hnw hnull hspan4 hcap
    have htkEq : tk = ⟨.null, k, k + 4⟩ := by
      cases tk
      subst hknull
      dsimp only at *
      rw [hstart]
      exact congrArg (fun z => (⟨.null, k, z⟩ : Json.Token)) hstop4
    refine ⟨m', hhalt, ?_, ?_, htok, ?_, hstart, hframe⟩
    · rw [hknull, hstart, hstop4]; exact hload
    · rw [hknull, hstart, hstop4, hdec]
      exact congrArg some htkEq.symm
    · rw [hknull]; exact V.atom (by decide)

/-! ## S7 — Extent and frame preservation -/

theorem jsonScalars_frame_of_post {args : List Val} {m m' : Mem} {v : Val}
    (h : jsonScalarsPost args m v m') :
    ∃ (tb : Block) (to' : Offset) (len : Nat),
      (v = .int 0 → len = 24) ∧ (v ≠ .int 0 → len = 16) ∧
        jsonFrame m m' tb to' len := by
  obtain ⟨_, tb, _, to', _, _, _, hcase⟩ := h
  rcases hcase with ⟨_, hv, _, hf⟩ | ⟨_, hcase⟩
  · exact ⟨tb, to', 16, by intro h0; rw [hv] at h0; exact absurd h0 (by decide),
      by intro _; rfl, hf⟩
  · rcases hcase with ⟨k, _, _, _, _, _, hv, hacc⟩
                   | ⟨k, j, _, _, _, _, _, _, _, _, _, _, hv, hacc⟩
                   | ⟨k, j, _, _, _, _, _, _, _, _, _, _, hv, hacc⟩
                   | ⟨k, j, _, _, _, _, _, _, _, _, _, hv, hacc⟩
                   | ⟨k, j, _, _, _, _, _, _, _, _, _, hv, hacc⟩
                   | ⟨_, _, hv, _, hf⟩
                   | ⟨_, _, hv, _, hf⟩
                   | ⟨hv, _, hf⟩
    · exact ⟨tb, to', 24, by intro _; rfl, by intro hne; exact absurd hv hne,
        hacc.2.2.2.2⟩
    · exact ⟨tb, to', 24, by intro _; rfl, by intro hne; exact absurd hv hne,
        hacc.2.2.2.2⟩
    · exact ⟨tb, to', 24, by intro _; rfl, by intro hne; exact absurd hv hne,
        hacc.2.2.2.2⟩
    · exact ⟨tb, to', 24, by intro _; rfl, by intro hne; exact absurd hv hne,
        hacc.2.2.2.2⟩
    · exact ⟨tb, to', 24, by intro _; rfl, by intro hne; exact absurd hv hne,
        hacc.2.2.2.2⟩
    · exact ⟨tb, to', 16, by intro h0; rw [hv] at h0; exact absurd h0 (by decide),
        by intro _; rfl, hf⟩
    · exact ⟨tb, to', 16, by intro h0; rw [hv] at h0; exact absurd h0 (by decide),
        by intro _; rfl, hf⟩
    · exact ⟨tb, to', 16, by intro h0; rw [hv] at h0; exact absurd h0 (by decide),
        by intro _; rfl, hf⟩

theorem jsonScalars_header_of_post {args : List Val} {m m' : Mem} {v : Val}
    (h : jsonScalarsPost args m v m') :
    ∃ (tb : Block) (to' : Offset),
      (twoWords m' tb to' okHeader ∨ twoWords m' tb to' tooLongHeader ∨
        twoWords m' tb to' capacityHeader ∨ twoWords m' tb to' invalidHeader) := by
  obtain ⟨_, tb, _, to', _, _, _, hcase⟩ := h
  rcases hcase with ⟨_, _, hw, _⟩ | ⟨_, hcase⟩
  · exact ⟨tb, to', Or.inr (Or.inl hw)⟩
  · rcases hcase with ⟨_, _, _, _, _, _, _, hacc⟩
                   | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hacc⟩
                   | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hacc⟩
                   | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hacc⟩
                   | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hacc⟩
                   | ⟨_, _, _, hw, _⟩
                   | ⟨_, _, _, hw, _⟩
                   | ⟨_, hw, _⟩
    · exact ⟨tb, to', Or.inl hacc.1⟩
    · exact ⟨tb, to', Or.inl hacc.1⟩
    · exact ⟨tb, to', Or.inl hacc.1⟩
    · exact ⟨tb, to', Or.inl hacc.1⟩
    · exact ⟨tb, to', Or.inl hacc.1⟩
    · exact ⟨tb, to', Or.inr (Or.inr (Or.inl hw))⟩
    · exact ⟨tb, to', Or.inr (Or.inr (Or.inl hw))⟩
    · exact ⟨tb, to', Or.inr (Or.inr (Or.inr hw))⟩

theorem jsonScalars_record_of_post {args : List Val} {m m' : Mem} {v : Val}
    (h : jsonScalarsPost args m v m') (hok : v = .int 0) :
    ∃ (tb : Block) (to' : Offset) (tk : Json.Token),
      m'.load .u64 tb (to' + 16) =
        .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)) ∧
      decodeRecord (encodeRecord tk.kind tk.start tk.stop) = some tk ∧
      (Json.Abi.encodeTape okHeader [tk]).length = 24 := by
  obtain ⟨_, tb, _, to', _, _, _, hcase⟩ := h
  rcases hcase with ⟨_, hv, _, _⟩ | ⟨_, hcase⟩
  · exact absurd (hok.symm.trans hv) (by decide)
  · rcases hcase with ⟨k, _, _, _, _, _, hv, hacc⟩
                   | ⟨k, j, _, _, _, _, _, _, _, _, _, _, hv, hacc⟩
                   | ⟨k, j, _, _, _, _, _, _, _, _, _, _, hv, hacc⟩
                   | ⟨k, j, _, _, _, _, _, _, _, _, _, hv, hacc⟩
                   | ⟨k, j, _, _, _, _, _, _, _, _, _, hv, hacc⟩
                   | ⟨_, _, hv, _, _⟩
                   | ⟨_, _, hv, _, _⟩
                   | ⟨hv, _, _⟩
    · exact ⟨tb, to', ⟨.null, k, k + 4⟩, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1⟩
    · exact ⟨tb, to', ⟨.string, k, j⟩, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1⟩
    · exact ⟨tb, to', ⟨.number, k, j⟩, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1⟩
    · exact ⟨tb, to', ⟨.boolTrue, k, j⟩, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1⟩
    · exact ⟨tb, to', ⟨.boolFalse, k, j⟩, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1⟩
    · exact absurd (hok.symm.trans hv) (by decide)
    · exact absurd (hok.symm.trans hv) (by decide)
    · exact absurd (hok.symm.trans hv) (by decide)

/-! ## S8 — Layered source binding -/

set_option maxRecDepth 100000 in
theorem scalarsBodyLines_nonempty :
    scalarsBodyLines.all (fun l => l.length != 0) = true := by
  decide

/-! ## S9 — Non-triviality witnesses -/

/-- The witness heap's byte at an in-bounds index, in cell form. -/
private theorem scalarWitnessMem_cell {bs : Json.Bytes} {i : Nat} (hi : i < bs.length) :
    (scalarWitnessMem bs).cell? 1 i = some (.byte (bs.get ⟨i, hi⟩)) := by
  simp [Mem.cell?, scalarWitnessMem, hi]

/-- The witness heap holds exactly its byte list. -/
private theorem scalarWitnessMem_bytes (bs : Json.Bytes) :
    (Assertion.bytes 1 0 bs).holds (scalarWitnessMem bs) := by
  intro i hi
  simpa using scalarWitnessMem_cell (bs := bs) hi

/-- A byte read from the witness heap's input block succeeds. -/
private theorem scalarWitnessMem_load {bs : Json.Bytes} {i : Nat} (hi : i < bs.length) :
    (scalarWitnessMem bs).load .u8 1 i =
      .ok (.int (Val.normalize 8 ((bs.get ⟨i, hi⟩).toNat : Int))) := by
  have h1 : ¬ (bs.length < i + 1) := by omega
  have h2 : i % 1 = 0 := Nat.mod_one i
  simp [Mem.load, scalarWitnessMem, hi, Chunk.decode, Chunk.decodeBytes, Chunk.interpret,
    Val.normalize, h1, h2]

/-- Every in-bounds byte of the witness heap's input block is readable. -/
private theorem scalarWitnessMem_readable (bs : Json.Bytes) {n : Nat} (hn : n ≤ bs.length) :
    wsReadable (scalarWitnessMem bs) 1 0 n := by
  intro k hk
  have h := scalarWitnessMem_load (bs := bs) (i := k) (Nat.lt_of_lt_of_le hk hn)
  exact ⟨_, by simpa using h⟩

/-- The witness heap's tape block is a valid 24-byte tape for capacity 3. -/
private theorem scalarWitnessMem_tape (bs : Json.Bytes) :
    jsonTapePre (scalarWitnessMem bs) 2 0 3 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Mem.inBounds, Mem.writable, scalarWitnessMem, Alloc.canWrite]

/-- The input range of the witness heap lies in its block. -/
private theorem scalarWitnessMem_inBounds (bs : Json.Bytes) :
    (scalarWitnessMem bs).inBounds 1 0 bs.length = true := by
  simp [Mem.inBounds, scalarWitnessMem]

/-- The witness heap with a bounded input satisfies the entry precondition. -/
private theorem scalarWitnessPre (bs : Json.Bytes) (hlen : bs.length ≤ 8) :
    jsonScalarsPre [.ptr 1 0, .int (bs.length : Int), .ptr 2 0, .int (3 : Int)]
      (scalarWitnessMem bs) := by
  refine ⟨1, 2, 0, 0, bs.length, 3, rfl, by omega, by decide, ?_,
    Or.inr ⟨by omega, scalarWitnessMem_inBounds bs, scalarWitnessMem_readable bs (by omega)⟩⟩
  exact scalarWitnessMem_tape bs

theorem jsonScalarsWitness_string_escape :
    ∃ m', HaltsTo (initState jsonScalarsFunc
        [.ptr 1 0, .int (4 : Int), .ptr 2 0, .int (3 : Int)]
        (scalarWitnessMem [0x22, 0x5C, 0x6E, 0x22]))
        (.ret (.int 0) m') ∧
      m'.load .u64 2 16 = .ok (.int (encodeRecord .string 0 4 : Int)) ∧
      decodeRecord (encodeRecord .string 0 4) = some ⟨.string, 0, 4⟩ ∧
      TokSpell [0x22, 0x5C, 0x6E, 0x22] ⟨.string, 0, 4⟩ ∧
      StructValid [.string] := by
  have hnw : wsNonWs (scalarWitnessMem [0x22, 0x5C, 0x6E, 0x22]) 1 0 0 := by
    refine ⟨34, ?_, by decide⟩
    simp [Mem.load, scalarWitnessMem, Chunk.decode, Chunk.decodeBytes, Chunk.interpret,
      Val.normalize]
  obtain ⟨m', hhalt, hload, hdec, htok, hstruct, -⟩ :=
    jsonScalars_string_slice (db := 1) (tb := 2) (do' := 0) (to' := 0)
      (m := scalarWitnessMem [0x22, 0x5C, 0x6E, 0x22])
      (bs := [0x22, 0x5C, 0x6E, 0x22]) (k := 0) (L := 3) (cap := 3)
      (scalarWitnessPre _ (by decide)) (by decide) (scalarWitnessMem_bytes _)
      (fun _ _ hj => absurd hj (by omega)) hnw (by decide) (by decide) (by decide) (by decide)
  exact ⟨m', hhalt, hload, hdec, htok, hstruct⟩

theorem jsonScalarsWitness_string_utf8 :
    ∃ m', HaltsTo (initState jsonScalarsFunc
        [.ptr 1 0, .int (4 : Int), .ptr 2 0, .int (3 : Int)]
        (scalarWitnessMem [0x22, 0xC3, 0xA9, 0x22]))
        (.ret (.int 0) m') ∧
      m'.load .u64 2 16 = .ok (.int (encodeRecord .string 0 4 : Int)) ∧
      decodeRecord (encodeRecord .string 0 4) = some ⟨.string, 0, 4⟩ ∧
      TokSpell [0x22, 0xC3, 0xA9, 0x22] ⟨.string, 0, 4⟩ ∧
      StructValid [.string] := by
  have hnw : wsNonWs (scalarWitnessMem [0x22, 0xC3, 0xA9, 0x22]) 1 0 0 := by
    refine ⟨34, ?_, by decide⟩
    simp [Mem.load, scalarWitnessMem, Chunk.decode, Chunk.decodeBytes, Chunk.interpret,
      Val.normalize]
  obtain ⟨m', hhalt, hload, hdec, htok, hstruct, -⟩ :=
    jsonScalars_string_slice (db := 1) (tb := 2) (do' := 0) (to' := 0)
      (m := scalarWitnessMem [0x22, 0xC3, 0xA9, 0x22])
      (bs := [0x22, 0xC3, 0xA9, 0x22]) (k := 0) (L := 3) (cap := 3)
      (scalarWitnessPre _ (by decide)) (by decide) (scalarWitnessMem_bytes _)
      (fun _ _ hj => absurd hj (by omega)) hnw (by decide) (by decide) (by decide) (by decide)
  exact ⟨m', hhalt, hload, hdec, htok, hstruct⟩

theorem jsonScalarsWitness_number :
    ∃ m', HaltsTo (initState jsonScalarsFunc
        [.ptr 1 0, .int (8 : Int), .ptr 2 0, .int (3 : Int)]
        (scalarWitnessMem
          [0x2D, 0x31, 0x32, 0x2E, 0x35, 0x65, 0x2B, 0x33]))
        (.ret (.int 0) m') ∧
      m'.load .u64 2 16 = .ok (.int (encodeRecord .number 0 8 : Int)) ∧
      decodeRecord (encodeRecord .number 0 8) = some ⟨.number, 0, 8⟩ ∧
      TokSpell [0x2D, 0x31, 0x32, 0x2E, 0x35, 0x65, 0x2B, 0x33]
        ⟨.number, 0, 8⟩ ∧
      StructValid [.number] := by
  have hnw : wsNonWs (scalarWitnessMem
      [0x2D, 0x31, 0x32, 0x2E, 0x35, 0x65, 0x2B, 0x33]) 1 0 0 := by
    refine ⟨45, ?_, by decide⟩
    simp [Mem.load, scalarWitnessMem, Chunk.decode, Chunk.decodeBytes, Chunk.interpret,
      Val.normalize]
  obtain ⟨m', hhalt, hload, hdec, htok, hstruct, -, -, -⟩ :=
    jsonScalars_number_slice (db := 1) (tb := 2) (do' := 0) (to' := 0)
      (m := scalarWitnessMem [0x2D, 0x31, 0x32, 0x2E, 0x35, 0x65, 0x2B, 0x33])
      (bs := [0x2D, 0x31, 0x32, 0x2E, 0x35, 0x65, 0x2B, 0x33]) (k := 0) (cap := 3)
      (scalarWitnessPre _ (by decide)) (by decide) (scalarWitnessMem_bytes _)
      (fun _ _ hj => absurd hj (by omega)) hnw (by decide) (by decide)
  exact ⟨m', hhalt, hload, hdec, htok, hstruct⟩

/-! ## Axiom report -/

#print axioms extern_step_ofContract
#print axioms input_bytes_of_readable
#print axioms bytes_unique
#print axioms rfcEnd_sound
#print axioms rfcEnd_complete
#print axioms rfcEnd_eq_scalarEnd_iff
#print axioms rfcEnd_le_scalarEnd
#print axioms stringKernel_pre
#print axioms numberKernel_pre
#print axioms literalKernel_pre
#print axioms rfcNumber_totalCorrect
#print axioms rfcNumber_accepts
#print axioms rfcNumber_refuses
#print axioms rfcNumberKernel_pre
#print axioms rfcNumber_generic
#print axioms jsonScalars_entry_steps
#print axioms jsonScalars_totalCorrect
#print axioms jsonScalars_verified
#print axioms jsonScalars_string_slice
#print axioms jsonScalars_number_slice
#print axioms jsonScalars_true_slice
#print axioms jsonScalars_false_slice
#print axioms jsonScalars_tokenAt_accept
#print axioms jsonScalars_frame_of_post
#print axioms jsonScalars_header_of_post
#print axioms jsonScalars_record_of_post
#print axioms scalarsBodyLines_nonempty
#print axioms jsonScalarsWitness_string_escape
#print axioms jsonScalarsWitness_string_utf8
#print axioms jsonScalarsWitness_number

end Sealean.Examples
