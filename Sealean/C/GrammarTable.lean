/-
The shipped grammar table's checked boundary: the source body of
`grammar_step`, the verified kernel call, and the concrete table, refusal and
boundary words.

`grammarStepFunc` models `uint64_t grammar_step(uint64_t st, uint64_t tag)`.
On the table's admitted domain `st < 10 ∧ tag < 11`, the source body returns
the packed transition word with the heap unchanged, transported along
`source_grammar_step_eq` to the elaborated translation unit; the kernel theorem
joins the verified call with the source body at the same word and frame. The
witness theorem pins the replace, push and pop entries and the refusals, the
state-9 transitions, and the model-level words for a tag and a state outside
the table.
-/

import Sealean.Examples.ParserFull
import Sealean.Examples.Grammar
import Sealean.C.SourceSemantics
import Sealean.Contracts.Contract
import Sealean.Semantics.Run

namespace Sealean.C.GrammarTable

open Sealean Sealean.Examples Sealean.Contracts Sealean.C.SourceSemantics

/-- The shipped `grammar_step` body halts at the packed table word with the heap
unchanged on the table's admitted domain. -/
theorem sourceGrammarStep_body (st tag : Nat) (m : Mem)
    (hst : st < 10) (htag : tag < 11) :
    HaltsTo (initState sourceGrammarStep [.int (st : Int), .int (tag : Int)] m)
      (.ret (.int (grammarStepWord st tag)) m) := by
  rw [source_grammar_step_eq]
  obtain ⟨v, m', hhalt, hpost⟩ :=
    grammarStep_totalCorrect [.int (st : Int), .int (tag : Int)] m
      ⟨st, tag, rfl, hst, htag⟩
  rcases hpost with ⟨st', tag', hargs, hm', hv⟩
  simp only [List.cons.injEq, and_true] at hargs
  rcases hargs with ⟨h1, h2⟩
  injection h1 with hs
  injection h2 with ht
  have hs' : st' = st := (Int.ofNat_inj.mp hs).symm
  have ht' : tag' = tag := (Int.ofNat_inj.mp ht).symm
  subst st'
  subst tag'
  rw [hm', hv] at hhalt
  exact hhalt

/-- The verified grammar kernel returns the table word on the admitted domain,
and the source body agrees at the same word and frame. -/
theorem grammarStep_kernel_exec (st tag : Nat) (m : Mem)
    (hst : st < 10) (htag : tag < 11) :
    grammarStepVerified.kernel.exec [.int (st : Int), .int (tag : Int)] m =
        .ok (.int (grammarStepWord st tag)) m ∧
      HaltsTo (initState sourceGrammarStep [.int (st : Int), .int (tag : Int)] m)
        (.ret (.int (grammarStepWord st tag)) m) := by
  exact ⟨grammarStepKernel_exec st tag m, sourceGrammarStep_body st tag m hst htag⟩

/-- Concrete packed words and source runs for replace, push, pop, refusal and
the state-9 boundary. -/
theorem grammarStep_boundary_witness :
    grammarStepWord 0 6 = 5 ∧
    grammarStepWord 0 0 = 134 ∧
    grammarStepWord 2 1 = 3 ∧
    grammarStepWord 1 0 = 0 ∧
    grammarStepWord 9 4 = 25 ∧
    grammarStepWord 9 3 = 3 ∧
    grammarStepWord 9 0 = 0 ∧
    grammarStepWord 9 10 = 0 ∧
    grammarStepWord 0 11 = 0 ∧
    grammarStepWord 10 0 = 0 ∧
    grammarStepVerified.kernel.exec [.int 0, .int 6] Mem.empty =
        .ok (.int 5) Mem.empty ∧
    HaltsTo (initState sourceGrammarStep [.int 0, .int 6] Mem.empty)
        (.ret (.int 5) Mem.empty) ∧
    HaltsTo (initState sourceGrammarStep [.int 0, .int 0] Mem.empty)
        (.ret (.int 134) Mem.empty) ∧
    HaltsTo (initState sourceGrammarStep [.int 2, .int 1] Mem.empty)
        (.ret (.int 3) Mem.empty) ∧
    HaltsTo (initState sourceGrammarStep [.int 1, .int 0] Mem.empty)
        (.ret (.int 0) Mem.empty) := by
  have h06 : grammarStepWord 0 6 = 5 := by decide
  have h00 : grammarStepWord 0 0 = 134 := by decide
  have h21 : grammarStepWord 2 1 = 3 := by decide
  have h10 : grammarStepWord 1 0 = 0 := by decide
  have h94 : grammarStepWord 9 4 = 25 := by decide
  have h93 : grammarStepWord 9 3 = 3 := by decide
  have h90 : grammarStepWord 9 0 = 0 := by decide
  have h910 : grammarStepWord 9 10 = 0 := by decide
  have h011 : grammarStepWord 0 11 = 0 := by decide
  have h100 : grammarStepWord 10 0 = 0 := by decide
  refine ⟨h06, h00, h21, h10, h94, h93, h90, h910, h011, h100, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (grammarStep_kernel_exec 0 6 Mem.empty (by decide) (by decide)).1
    simpa [h06] using h
  · simpa [h06] using sourceGrammarStep_body 0 6 Mem.empty (by decide) (by decide)
  · simpa [h00] using sourceGrammarStep_body 0 0 Mem.empty (by decide) (by decide)
  · simpa [h21] using sourceGrammarStep_body 2 1 Mem.empty (by decide) (by decide)
  · simpa [h10] using sourceGrammarStep_body 1 0 Mem.empty (by decide) (by decide)

#print axioms sourceGrammarStep_body
#print axioms grammarStep_kernel_exec
#print axioms grammarStep_boundary_witness

end Sealean.C.GrammarTable
