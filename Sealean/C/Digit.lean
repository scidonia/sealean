/-
The shipped digit scanner's checked boundary: the widened scan loop, the
source body of `scan_number`, the verified kernel call, and the concrete
boundary and malformed runs.

`numberFunc` models `uint64_t scan_number(const uint8_t *data, uint64_t n,
uint64_t i)`. The widened total-correctness theorem runs it from every
in-bounds cursor `i ≤ n` and returns the end of the maximal digit run with the
heap unchanged; `numberPre` restricts the contract to `i < n` with a digit at
`i`. The source body transports that result along `source_scan_number_eq` to
the elaborated translation unit, the kernel theorem joins the verified call
with the source body at the same value and frame, and the witness theorem pins
the digit bounds 47/48/57/58, a non-digit first byte, the cursor at the buffer
end, a multi-digit run, a long run and the no-wrap step.
-/

import Sealean.Examples.Number
import Sealean.Examples.ParserScalars
import Sealean.C.SourceSemantics
import Sealean.Contracts.Contract
import Sealean.Semantics.Run
import Sealean.Proofs.While

namespace Sealean.C.Digit

open Sealean Sealean.Examples Sealean.Contracts Sealean.Proofs Sealean.C.SourceSemantics

/-- The digit loop terminates on every in-bounds cursor `i ≤ n` and returns the
end of the maximal digit run, the buffer end and a non-digit byte included. -/
theorem number_totalCorrect_wide (b o n i : Nat) (m : Mem)
    (hie : i ≤ n) (hn : n < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c)) :
    HaltsTo (initState numberFunc [.ptr b o, .int (n : Int), .int (i : Int)] m)
      (.ret (.int (scanStop (byteOf m b o) n i : Int)) m) := by
  classical
  obtain ⟨out, hP, hhalt⟩ := while_rule
    (c := numberCond) (body := .assign (.local "i") numberIncExpr) (k := numberK)
    (I := numberInv b o n i m) (V := numberVar n) (P := numberLoopPost b o n i m)
    (env₀ := numberEnv b o n i) (m₀ := m)
    ⟨i, by omega, hie, rfl, rfl, by intro k _ hlt; omega⟩
    (numberInv_step b o n i m hn hbuf)
    (numberInv_exit b o n i m hn hbuf)
    (numberInv_fault b o n i m hn hbuf)
  rcases hP with ⟨v, m', hout, hm', hv⟩
  subst out
  rw [hm', hv] at hhalt
  simpa [numberResult] using Steps.sound (number_init_steps b o n i m) hhalt

/-- The shipped `scan_number` body halts at the scan end with the heap
unchanged. -/
theorem sourceScanNumber_body (b o n i : Nat) (m : Mem)
    (hie : i ≤ n) (hn : n < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c)) :
    HaltsTo (initState sourceScanNumber [.ptr b o, .int (n : Int), .int (i : Int)] m)
      (.ret (.int (scanStop (byteOf m b o) n i : Int)) m) := by
  rw [source_scan_number_eq]
  exact number_totalCorrect_wide b o n i m hie hn hbuf

/-- The verified scanner kernel returns the scan end under `numberPre`, and the
source body agrees at the same value and frame. -/
theorem numberKernel_exec (b o n i : Nat) (m : Mem)
    (hin : i < n) (hn : n < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c))
    (hdig : isDigitNat (byteOf m b o i)) :
    numberKernel.kernel.exec [.ptr b o, .int (n : Int), .int (i : Int)] m =
        .ok (.int (scanStop (byteOf m b o) n i : Int)) m ∧
      HaltsTo (initState sourceScanNumber [.ptr b o, .int (n : Int), .int (i : Int)] m)
        (.ret (.int (scanStop (byteOf m b o) n i : Int)) m) := by
  classical
  have hpre : numberPre [.ptr b o, .int (n : Int), .int (i : Int)] m :=
    ⟨b, o, n, i, rfl, hin, hn, hbuf, hdig⟩
  refine ⟨?_, sourceScanNumber_body b o n i m (by omega) hn hbuf⟩
  have hh := number_totalCorrect [.ptr b o, .int (n : Int), .int (i : Int)] m hpre
  have hpost : numberPost [.ptr b o, .int (n : Int), .int (i : Int)] m
      (Classical.choose hh) (Classical.choose (Classical.choose_spec hh)) :=
    (Classical.choose_spec (Classical.choose_spec hh)).2
  unfold numberPost at hpost
  rcases hpost with ⟨b', o', n', i', hargs, hm', hv, -⟩
  simp only [List.cons.injEq, and_true] at hargs
  rcases hargs with ⟨h1, h2, h3⟩
  injection h1 with hb ho
  injection h2 with hn'
  injection h3 with hi
  cases hb
  cases ho
  cases hn'
  cases hi
  dsimp only [numberKernel, Kernel.ofContract]
  have hpre' : numberContract.pre [.ptr b o, .int (n : Int), .int (i : Int)] m := hpre
  have hstep : (if hp : numberContract.pre [.ptr b o, .int (n : Int), .int (i : Int)] m then
      KernelOutcome.ok (Classical.choose (number_totalCorrect [.ptr b o, .int (n : Int), .int (i : Int)] m hp))
        (Classical.choose (Classical.choose_spec
          (number_totalCorrect [.ptr b o, .int (n : Int), .int (i : Int)] m hp)))
    else KernelOutcome.fault Fault.undefinedValue)
      = KernelOutcome.ok (Classical.choose (number_totalCorrect [.ptr b o, .int (n : Int), .int (i : Int)] m hpre'))
          (Classical.choose (Classical.choose_spec
            (number_totalCorrect [.ptr b o, .int (n : Int), .int (i : Int)] m hpre'))) := by
    exact dite_eq_left hpre'
  have hexec := hstep.trans (by rw [hm', hv])
  simpa [numberResult] using hexec

/-- Concrete digit runs at the digit bounds, empty runs, the buffer end, a
multi-digit run, a long run, the kernel call and the no-wrap step. -/
theorem scan_number_boundary_witness :
    HaltsTo (initState numberFunc [.ptr 1 0, .int 1, .int 0]
        (numberTestMem [47])) (.ret (.int 0) (numberTestMem [47])) ∧
    HaltsTo (initState numberFunc [.ptr 1 0, .int 2, .int 2]
        (numberTestMem [48, 49])) (.ret (.int 2) (numberTestMem [48, 49])) ∧
    HaltsTo (initState sourceScanNumber [.ptr 1 0, .int 3, .int 0]
        (numberTestMem [47, 48, 49])) (.ret (.int 0) (numberTestMem [47, 48, 49])) ∧
    HaltsTo (initState sourceScanNumber [.ptr 1 0, .int 4, .int 0]
        (numberTestMem [48, 49, 57, 58])) (.ret (.int 3) (numberTestMem [48, 49, 57, 58])) ∧
    HaltsTo (initState sourceScanNumber [.ptr 1 0, .int 2, .int 2]
        (numberTestMem [48, 49])) (.ret (.int 2) (numberTestMem [48, 49])) ∧
    HaltsTo (initState sourceScanNumber [.ptr 1 0, .int 3, .int 0]
        (numberTestMem [49, 50, 51])) (.ret (.int 3) (numberTestMem [49, 50, 51])) ∧
    HaltsTo (initState sourceScanNumber [.ptr 1 0, .int 21, .int 0]
        (numberTestConstMem 49 21)) (.ret (.int 21) (numberTestConstMem 49 21)) ∧
    numberKernel.kernel.exec [.ptr 1 0, .int 3, .int 0] (numberTestMem [49, 50, 51]) =
        .ok (.int 3) (numberTestMem [49, 50, 51]) ∧
    (∀ i n : Nat, i < n → n < 2 ^ 64 → i + 1 < 2 ^ 64) := by
  have hscan123 : scanStop (byteOf (numberTestMem [49, 50, 51]) 1 0) 3 0 = 3 := by
    refine scanStop_eq _ (Or.inl rfl) ?_ (by omega) (by omega)
    intro k _ hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl <;> decide
  have hbuf123 : ∀ k, k < 3 →
      ∃ c : UInt8, (numberTestMem [49, 50, 51]).cell? 1 (0 + k) = some (.byte c) := by
    intro k hk
    exact ⟨_, by simpa using numberTestMem_cell [49, 50, 51] (k := k) hk⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hscan : scanStop (byteOf (numberTestMem [47]) 1 0) 1 0 = 0 := by
      rw [scanStop_def]
      simp [byteOf, numberTestMem, Mem.cell?, isDigitNat]
    have h := number_totalCorrect_wide 1 0 1 0 (numberTestMem [47])
      (by decide) (by decide)
      (by
        intro k hk
        exact ⟨_, by simpa using numberTestMem_cell [47] (k := k) hk⟩)
    simpa [hscan] using h
  · have hscan : scanStop (byteOf (numberTestMem [48, 49]) 1 0) 2 2 = 2 := by
      rw [scanStop_def]
      simp
    have h := number_totalCorrect_wide 1 0 2 2 (numberTestMem [48, 49])
      (by decide) (by decide)
      (by
        intro k hk
        exact ⟨_, by simpa using numberTestMem_cell [48, 49] (k := k) hk⟩)
    simpa [hscan] using h
  · have hscan : scanStop (byteOf (numberTestMem [47, 48, 49]) 1 0) 3 0 = 0 := by
      rw [scanStop_def]
      simp [byteOf, numberTestMem, Mem.cell?, isDigitNat]
    have h := sourceScanNumber_body 1 0 3 0 (numberTestMem [47, 48, 49])
      (by decide) (by decide)
      (by
        intro k hk
        exact ⟨_, by simpa using numberTestMem_cell [47, 48, 49] (k := k) hk⟩)
    simpa [hscan] using h
  · have hscan : scanStop (byteOf (numberTestMem [48, 49, 57, 58]) 1 0) 4 0 = 3 := by
      refine scanStop_eq _ (Or.inr ?_) ?_ (by omega) (by omega)
      · simp [byteOf, numberTestMem, Mem.cell?, isDigitNat]
      · intro k _ hk
        have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk' with rfl | rfl | rfl <;> decide
    have h := sourceScanNumber_body 1 0 4 0 (numberTestMem [48, 49, 57, 58])
      (by decide) (by decide)
      (by
        intro k hk
        exact ⟨_, by simpa using numberTestMem_cell [48, 49, 57, 58] (k := k) hk⟩)
    simpa [hscan] using h
  · have hscan : scanStop (byteOf (numberTestMem [48, 49]) 1 0) 2 2 = 2 := by
      rw [scanStop_def]
      simp
    have h := sourceScanNumber_body 1 0 2 2 (numberTestMem [48, 49])
      (by decide) (by decide)
      (by
        intro k hk
        exact ⟨_, by simpa using numberTestMem_cell [48, 49] (k := k) hk⟩)
    simpa [hscan] using h
  · have h := sourceScanNumber_body 1 0 3 0 (numberTestMem [49, 50, 51])
      (by decide) (by decide) hbuf123
    simpa [hscan123] using h
  · have hscan : scanStop (byteOf (numberTestConstMem 49 21) 1 0) 21 0 = 21 := by
      refine scanStop_eq _ (Or.inl rfl) ?_ (by omega) (by omega)
      intro k _ hk
      simp [byteOf, numberTestConstMem, Mem.cell?, hk, isDigitNat]
    have h := sourceScanNumber_body 1 0 21 0 (numberTestConstMem 49 21)
      (by decide) (by decide)
      (by
        intro k hk
        exact ⟨49, by simp [numberTestConstMem, Mem.cell?, hk]⟩)
    simpa [hscan] using h
  · have h := (numberKernel_exec 1 0 3 0 (numberTestMem [49, 50, 51])
      (by decide) (by decide) hbuf123
      (by simp [byteOf, numberTestMem, Mem.cell?, isDigitNat])).1
    simpa [hscan123] using h
  · intro i n hin hn
    omega

#print axioms number_totalCorrect_wide
#print axioms sourceScanNumber_body
#print axioms numberKernel_exec
#print axioms scan_number_boundary_witness

end Sealean.C.Digit
