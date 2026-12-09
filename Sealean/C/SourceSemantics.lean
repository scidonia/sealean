/-
The source-semantics boundary of the shipped JSON parser: the translation unit
and header are elaborated at build time, and the kernel checks that each
required function's elaborated term is definitionally equal to its proved
model.

## What is checked

`c_source_gate` reads the exact bytes of `c/json_parser.c` and
`c/json_parser.h` (the `include_str` terms below), parses the admitted subset,
lowers five functions and emits, for each, a reducible definition and the
equality

  sourceJsonParse   = jsonFullFunc
  sourceJsonLex     = jsonLexFunc
  sourceJsonMachine = jsonMachineFunc
  sourceGrammarStep = grammarStepFunc
  sourceScanNumber  = numberFunc

Each equality is a ground term equality closed by the kernel's definitional
equality (`Eq.refl`); the `#print axioms` reports at the end are the evidence.
A changed C branch or store changes the emitted term and the equality fails:
`tools/check_parser_source.sh --gate` re-elaborates this module and
`./Sealean/C/Source/Program.lean`, the two `include_str` reads of the pinned
bytes, plus the source-body modules (a plain `lake build` does not track the C
file), and
`tools/check_parser_source.sh --negative` runs four fixtures: a control must
elaborate, a store mutation and a branch mutation must each fail the named
equality, and a copy of the reader over the mutated store must fail with the
`sourceProgram:` marker.

## Assumption record

The front end in `Sealean/C/Frontend.lean` is trusted; the kernel checks only
the term equality. The assumptions the lowering makes are:

1. Target model and header expansion. LP64: pointer 64 bits, `long` 64, `int`
   32, `char` 8. `uint8_t` is `Ty.u8` (1 byte, alignment 1, width 8,
   unsigned) and `uint64_t` is `Ty.u64` (8 bytes, alignment 8, width 64,
   unsigned) (`Sealean/Core/Ty.lean`; D11). The header is expanded through its
   include guard: the two exact-width typedefs are modelled directly; the
   header's `#include <stdint.h>` and the TU's `#include "json_parser.h"` lines
   are required; `#define` lines are recorded as text (a macro use in an
   elaborated body is rejected). The entry
   prototype is checked against the definition: same return type, same
   parameter types, four parameters. Integers are little-endian in memory
   (`docs/c-semantics.md:119`). ABI revision 2: `cap >= 2`, the tape is 8-byte
   aligned, the region `[tape, tape + 8*cap)` is disjoint from the input, word
   0 is the status, word 1 is the committed count on success or the refusal
   offset on refusal (`c/json_parser.h:14-21`).

2. Widths and exact-width typedefs. `Ty.sizeOf .u8 = 1`,
   `Ty.sizeOf .u64 = 8`, `Ty.alignOf (.ptr _) = 8`, `Ty.bitWidth .u8 = 8`,
   `Ty.bitWidth .u64 = 64`; D11 bundles these as `TargetFacts`.

3. Integer promotions and conversions. `uint8_t` promotes to `int` because
   every value fits; `uint64_t` keeps its rank. An `int` literal converts to
   `uint64_t` in mixed unsigned arithmetic, preserving non-negative values. A
   comparison of a promoted `uint8_t` with an `int` constant in `[0,255]`
   agrees with the model's `.u8` comparison (D8); `Val.compare` compares at the
   left operand's type (`Sealean/Core/Val.lean:153`). The
   `17179869184 = 2^34` literal does not fit `int`, fits `long`, and converts
   to `uint64_t` value-preservingly (D11).

4. Unsigned arithmetic and wrap. `Val.arith` at `.u64` normalizes modulo
   `2^64` (`Sealean/Core/Val.lean:45,100`). The packed record word
   `r % 16 + i*16 + (r/16)*2^34` stays below `2^64` on admitted inputs
   (`r < 2^34`, `i < 2^30`), so the modelled wrap is the mathematical value
   there (D9). Every divisor where the model divides is a literal (16, 4, 64),
   so no division-by-zero path is modelled by the lowering.

5. Evaluation order and short-circuit. `evalExpr` is pure and evaluates left
   to right; `.andThen`/`.orElse` short-circuit and yield 0/1
   (`Sealean/Semantics/Eval.lean:57-100`). C's `&&` and `||` sequence
   left-to-right with the same short-circuit; `&&` is normalised right and the
   two nestings agree in value and in faults (D7), while `||` stays left.
   Call arguments are pure and at most one reads memory, so the model's
   left-to-right order is a permitted C order with the same values and
   definedness (`Sealean/Semantics/Eval.lean:20,129`).

6. Ternary lowering. `lhs = c ? a : b;` lowers to
   `.ite (lowerCond c) (.assign lhs a) (.assign lhs b)`; the condition is pure
   and evaluated once, and exactly one arm stores (the shipped
   `tape[1] = s == 0 ? r / 16 : 0;`, `c/json_parser.c:211`; `Step.iteTrue` and
   `Step.iteFalse`, `Sealean/Semantics/Step.lean:128-132`).

7. Blocks and declarations. A function body is a right-nested `.seq` chain
   ending in its last statement; a nested compound statement of three or more
   statements is `List.foldr Stmt.seq .skip`, of two `Stmt.seq`, of one the
   statement itself. `Stmt.block` is not emitted; a declaration in a nested
   block is rejected by the front end, and the shipped translation unit has
   none, so erasing `Stmt.block` loses no binding.

8. Pointers, arrays, extents, alignment. `a[i]` addresses
   `base + i * Ty.sizeOf element` (`Sealean/Semantics/Eval.lean:189`):
   `data[i]` is the byte at offset `i`, `tape[k]` the word at `8*k` (D10). The
   tape base is 8-aligned and the region is `8*cap` bytes; the ABI
   preconditions are the consumer's premises, never used here for typing.

9. Static-call summarization. The front end lowers a call to one of the four
   summarised helpers to the corresponding verified kernel
   (`scan_token → scanTokenKernel`, `json_lex → jsonLexKernel`,
   `json_machine → jsonMachineKernel`, `grammar_step → grammarStepVerified`).
   The fidelity of a summary to its C body (progress, outcome, frame) is the
   obligation of the items that prove those kernels, not of this boundary; the
   equality here fixes the call term.

10. Trust boundary. The lexer, header expansion, parser, typing and lowering in
    `Sealean/C/Frontend.lean` are trusted; the kernel checks only the term
    equality. The `--negative` gate and the digest/line pins exercise that
    trust, which is what makes a changed branch or store observable. A general
    elaboration-preservation theorem is not claimed, and stock compilation of
    the C remains a separate trust assumption.

11. No axiom. Every assumption above is prose or a checked lemma (D7--D11);
    none is an `axiom` declaration, and no `sorry` ships. The `#print axioms`
    reports below name only `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

The reconstruction is independent. `docs/sealean-c-source-correctness-handoff-09494ff.md`
names commit `09494ff` on `review/c-source-proof` as carrying the front end and
the source checks; that commit is absent from this repository and from every
local object database. No bytes are taken from it and nothing here depends on
it: the front end reads only the C text and the proved models above.
-/

import Sealean.C.Frontend
import Sealean.Examples.ParserFull
import Sealean.Examples.Number
import Sealean.Core.Ty
import Sealean.Core.Stmt
import Sealean.Core.Mem
import Sealean.Semantics.Eval

namespace Sealean.C.SourceSemantics

c_source_gate (include_str "../../c/json_parser.c") (include_str "../../c/json_parser.h")

/-! ## D0: the elaboration certificate interface -/

/-- The five kernel equalities as one boundary for downstream consumers. -/
structure ElaborationCertificate : Prop where
  json_parse : sourceJsonParse = Sealean.Examples.jsonFullFunc
  json_lex : sourceJsonLex = Sealean.Examples.jsonLexFunc
  json_machine : sourceJsonMachine = Sealean.Examples.jsonMachineFunc
  grammar_step : sourceGrammarStep = Sealean.Examples.grammarStepFunc
  scan_number : sourceScanNumber = Sealean.Examples.numberFunc

/-- D6: the five equalities hold together at the checked C revision. -/
theorem elaboration_certificate : ElaborationCertificate :=
  ⟨source_json_parse_eq, source_json_lex_eq, source_json_machine_eq,
   source_grammar_step_eq, source_scan_number_eq⟩

/-- D0 witness: a downstream consumer projects the boundary. -/
example (h : ElaborationCertificate) : sourceJsonParse = Sealean.Examples.jsonFullFunc :=
  h.json_parse

/-! ## D7: `&&` re-association preserves value and faults -/

/-- D7: C's left-associative `a && b && c` and the model's right-nested form
have the same value and the same fault. -/
theorem eval_andThen_assoc (env : Env) (m : Mem) (a b c : Expr) :
    evalExpr env m (.andThen (.andThen a b) c) =
      evalExpr env m (.andThen a (.andThen b c)) := by
  simp only [evalExpr]
  cases ha : evalExpr env m a with
  | error f => simp only [] <;> rfl
  | ok va =>
      cases ht : Val.truthy va with
      | error f => simp only [ht] <;> rfl
      | ok ba =>
          cases ba
          · simp only [ht] <;> rfl
          · cases hb : evalExpr env m b with
            | error f => simp only [ht] <;> rfl
            | ok vb =>
                cases hu : Val.truthy vb with
                | error f => simp only [ht, hu] <;> rfl
                | ok bb =>
                    cases bb
                    · simp only [ht, hu] <;> rfl
                    · cases hc : evalExpr env m c with
                      | error f => simp only [ht, hu] <;> rfl
                      | ok vc =>
                          cases hv : Val.truthy vc with
                          | error f =>
                              simp only [ht, hu, hv] <;> rfl
                          | ok bc =>
                              cases bc <;> simp only [ht, hu, hv] <;> rfl

/-! ## D8: `uint8_t`/`int` comparison promotion -/

/-- `x` as an unsigned byte interpreted at `.u8` is `x` itself. -/
private theorem interpret_u8_of_range (x : Int) (h0 : 0 ≤ x) (h1 : x < 256) :
    Ty.interpret .u8 x = x := by
  simp [Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, Int.emod_eq_of_lt h0 h1]

/-- For a non-negative `x` below `2^31`, the signed `int` interpretation is
`x` itself. -/
private theorem interpret_i32_of_range (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    Ty.interpret .i32 x = x := by
  have h2 : (2 : Int) ^ 32 = 4294967296 := by decide
  have h2' : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
  have hmod : x % (2 : Int) ^ 32 = x := Int.emod_eq_of_lt h0 (by omega)
  show (let r := x % (2 : Int) ^ 32;
        if r < (2 : Int) ^ (32 - 1) then r else r - (2 : Int) ^ 32) = x
  dsimp only
  rw [hmod, h2', h2]
  exact ite_eq_left (by omega)

/-- A promoted `uint8_t` and the same value as `int` interpret identically on
the admitted range, so every comparison agrees. -/
private theorem compare_congr_interpret (op : Val.CmpOp) (x y : Int)
    (hx : Ty.interpret .u8 x = Ty.interpret .i32 x)
    (hy : Ty.interpret .u8 y = Ty.interpret .i32 y) :
    Val.compare .u8 op (.int x) (.int y) = Val.compare .i32 op (.int x) (.int y) := by
  cases op <;> simp [Val.compare, hx, hy]

/-- D8: a promoted byte compared with an `int` constant below 256 agrees with
the model's `.u8` comparison. -/
theorem u8_compare_promotion (op : Val.CmpOp) (c : UInt8) (k : Nat) (hk : k < 256) :
    Val.compare .u8 op (.int (c.toNat : Int)) (.int (k : Int)) =
      Val.compare .i32 op (.int (c.toNat : Int)) (.int (k : Int)) := by
  have hc0 : (0 : Int) ≤ (c.toNat : Int) := Int.natCast_nonneg _
  have hcn : c.toNat < 256 := by
    have h := c.toNat_lt
    omega
  have hc1 : (c.toNat : Int) < 256 := by omega
  have hk0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg _
  have hk1 : (k : Int) < 256 := by omega
  refine compare_congr_interpret op _ _ ?_ ?_
  · rw [interpret_u8_of_range _ hc0 hc1,
      interpret_i32_of_range _ hc0 (by omega)]
  · rw [interpret_u8_of_range _ hk0 hk1,
      interpret_i32_of_range _ hk0 (by omega)]

/-! ## D9: the packed record word stays below `2^64` -/

/-- D9: on admitted inputs the lexer's packed record word does not wrap at
`uint64_t`. -/
theorem packed_record_fits (r i : Nat) (hr : r < 2 ^ 34) (hi : i < 2 ^ 30) :
    r % 16 + i * 16 + (r / 16) * 2 ^ 34 < 2 ^ 64 := by
  have hdiv : r / 16 < 2 ^ 30 := by
    have h16 : 0 < 16 := by decide
    have hmul : r < 2 ^ 30 * 16 := by
      calc r < 2 ^ 34 := hr
        _ = 2 ^ 30 * 16 := by decide
    exact (Nat.div_lt_iff_lt_mul h16).2 hmul
  have hmod : r % 16 < 16 := Nat.mod_lt r (by decide)
  omega

/-! ## D10: array index scaling -/

/-- D10: `a[i]` addresses `base + i * sizeof element`; the tape word is at
`8*k`, the input byte at `k`. -/
theorem source_index_scale (o k : Nat) :
    o + k * Ty.sizeOf .u64 = o + 8 * k ∧ o + k * Ty.sizeOf .u8 = o + k := by
  constructor <;> simp only [Ty.sizeOf] <;> omega

/-! ## D11: target-model facts -/

/-- The LP64 target record the lowering assumes. -/
structure TargetFacts : Prop where
  uint64_size : Ty.sizeOf .u64 = 8
  uint8_size : Ty.sizeOf .u8 = 1
  uint64_align : Ty.alignOf .u64 = 8
  uint8_align : Ty.alignOf .u8 = 1
  uint64_width : Ty.bitWidth .u64 = 64
  uint8_width : Ty.bitWidth .u8 = 8
  pointer_size : Ty.sizeOf (.ptr .u8) = 8
  pointer_align : Ty.alignOf (.ptr .u64) = 8
  large_literal_fits_long : 2 ^ 31 ≤ 17179869184 ∧ 17179869184 < 2 ^ 63

/-- D11: the target facts hold. -/
theorem target_facts : TargetFacts :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-! ## Non-triviality witnesses

Each witness is a decidable census of the proved model that the corresponding
equality transfers to the elaborated term. A fragment with the marker removed
renders differently, so the census is not vacuous.
-/

/-- `lv` is `tape[k]`. -/
private def isTapeIndex (k : Nat) : LValue → Bool
  | .index (.var x (.ptr .u64)) (.const (.int j) .u64) .u64 =>
      (x == "tape") && (j == (k : Int))
  | _ => false

/-- `s` stores to `tape[k]`. -/
private def isTapeStore (k : Nat) : Stmt → Bool
  | .assign lv _ => isTapeIndex k lv
  | _ => false

/-- D1 witness: the entry writes header word 1 from a ternary. -/
def hasTernaryHeaderStore : Stmt → Bool
  | .seq a b => hasTernaryHeaderStore a || hasTernaryHeaderStore b
  | .ite _ t e =>
      (isTapeStore 1 t && isTapeStore 1 e) ||
        hasTernaryHeaderStore t || hasTernaryHeaderStore e
  | .while _ b => hasTernaryHeaderStore b
  | .block s => hasTernaryHeaderStore s
  | _ => false

/-- The entry model has the ternary header store. -/
theorem jsonFull_has_ternary :
    hasTernaryHeaderStore Sealean.Examples.jsonFullFunc.body = true := by decide

/-- The entry equality transfers the census to the elaborated term. -/
example : hasTernaryHeaderStore sourceJsonParse.body = true := by
  rw [source_json_parse_eq]
  exact jsonFull_has_ternary

/-- The store removed from the entry does not have it. -/
example :
    hasTernaryHeaderStore
      (.seq .skip (.assign (Sealean.Examples.parserTapeIdx 1) (.const (.int 0) .u64)))
      = false := by decide

/-- D2 witness: a body calls the named external kernel. -/
def hasExternName (nm : String) : Stmt → Bool
  | .seq a b => hasExternName nm a || hasExternName nm b
  | .ite _ t e => hasExternName nm t || hasExternName nm e
  | .while _ b => hasExternName nm b
  | .block s => hasExternName nm s
  | .extern kd _ _ => kd.kernel.name == nm
  | _ => false

/-- D2 witness: a body returns `k*16 + n`. -/
def hasRetStatus (n : Nat) : Stmt → Bool
  | .seq a b => hasRetStatus n a || hasRetStatus n b
  | .ite _ t e => hasRetStatus n t || hasRetStatus n e
  | .while _ b => hasRetStatus n b
  | .block s => hasRetStatus n s
  | .ret (some (.arith .add
      (.arith .mul (.var x .u64) (.const (.int 16) .u64) .u64)
      (.const (.int m) .u64) .u64)) => (x == "k") && (m == (n : Int))
  | _ => false

/-- `e` mentions the literal `n`. -/
private def exprHasConst (n : Nat) : Expr → Bool
  | .const (.int m) _ => m == (n : Int)
  | .const _ _ => false
  | .var _ _ => false
  | .deref p _ => exprHasConst n p
  | .addrOf _ => false
  | .unop _ e _ => exprHasConst n e
  | .arith _ a b _ => exprHasConst n a || exprHasConst n b
  | .cmp _ a b => exprHasConst n a || exprHasConst n b
  | .andThen a b => exprHasConst n a || exprHasConst n b
  | .orElse a b => exprHasConst n a || exprHasConst n b
  | .cast e _ => exprHasConst n e
  | .sizeof _ => false
  | .alignof _ => false

/-- D2 witness: a body stores a packed record word. -/
def hasPackedStore : Stmt → Bool
  | .seq a b => hasPackedStore a || hasPackedStore b
  | .assign (.index (.var x (.ptr .u64)) _ .u64) e =>
      (x == "tape") && exprHasConst 17179869184 e
  | .assign _ _ => false
  | .ite _ t e => hasPackedStore t || hasPackedStore e
  | .while _ b => hasPackedStore b
  | .block s => hasPackedStore s
  | _ => false

/-- D2 witness: the lexer's external call, capacity refusal and record store. -/
theorem jsonLex_census :
    hasExternName "scan_token" Sealean.Examples.jsonLexFunc.body = true ∧
      hasRetStatus 4 Sealean.Examples.jsonLexFunc.body = true ∧
        hasPackedStore Sealean.Examples.jsonLexFunc.body = true := by
  decide

/-- The lexer equality transfers the census to the elaborated term. -/
example : hasExternName "scan_token" sourceJsonLex.body = true := by
  rw [source_json_lex_eq]
  exact jsonLex_census.1

/-- The capacity refusal removed does not have it. -/
example : hasRetStatus 4 (.ret (some (.const (.int 0) .u64))) = false := by decide

/-- `c` is `w % 4 == n`. -/
private def isWMod4 (n : Nat) : Expr → Bool
  | .cmp .eq (.arith .mod (.var x .u64) (.const (.int 4) .u64) .u64)
      (.const (.int m) .u64) => (x == "w") && (m == (n : Int))
  | _ => false

/-- D3 witness: the two `w % 4` dispatch tests are nested. -/
def hasMod4Dispatch : Stmt → Bool
  | .seq a b => hasMod4Dispatch a || hasMod4Dispatch b
  | .ite c t e =>
      (isWMod4 1 c && (match e with | .ite c2 _ _ => isWMod4 2 c2 | _ => false)) ||
        hasMod4Dispatch t || hasMod4Dispatch e
  | .while _ b => hasMod4Dispatch b
  | .block s => hasMod4Dispatch s
  | _ => false

/-- The machine model dispatches on `w % 4 == 1` and `w % 4 == 2`. -/
theorem jsonMachine_has_mod4 :
    hasMod4Dispatch Sealean.Examples.jsonMachineFunc.body = true := by decide

/-- The machine equality transfers the dispatch census to the elaborated term. -/
example : hasMod4Dispatch sourceJsonMachine.body = true := by
  rw [source_json_machine_eq]
  exact jsonMachine_has_mod4

/-- With the `1` changed to `0` the dispatch census fails. -/
example :
    hasMod4Dispatch
      (.ite (.cmp .eq (.arith .mod (.var "w" .u64) (.const (.int 4) .u64) .u64)
          (.const (.int 0) .u64))
        .skip
        (.ite (.cmp .eq (.arith .mod (.var "w" .u64) (.const (.int 4) .u64) .u64)
            (.const (.int 2) .u64)) .skip .skip))
      = false := by decide

/-- `c` is `st == n`. -/
private def isStEq (n : Nat) : Expr → Bool
  | .cmp .eq (.var x .u64) (.const (.int m) .u64) => (x == "st") && (m == (n : Int))
  | _ => false

/-- `s` assigns `r = 3`. -/
private def containsR3 : Stmt → Bool
  | .seq a b => containsR3 a || containsR3 b
  | .assign (.local x) (.const (.int m) .u64) => (x == "r") && (m == 3)
  | .ite _ t e => containsR3 t || containsR3 e
  | .while _ b => containsR3 b
  | .block s => containsR3 s
  | _ => false

/-- D4 witness: state 2 has the `tag == 1` transition to state 3. -/
def hasGrammarEntry : Stmt → Bool
  | .seq a b => hasGrammarEntry a || hasGrammarEntry b
  | .ite c t e => (isStEq 2 c && containsR3 t) || hasGrammarEntry t || hasGrammarEntry e
  | .while _ b => hasGrammarEntry b
  | .block s => hasGrammarEntry s
  | _ => false

/-- The table model has the state-2 entry. -/
theorem grammarStep_census :
    hasGrammarEntry Sealean.Examples.grammarStepFunc.body = true := by decide

/-- The table equality transfers the entry census to the elaborated term. -/
example : hasGrammarEntry sourceGrammarStep.body = true := by
  rw [source_grammar_step_eq]
  exact grammarStep_census

/-- The entry with `r = 4` renders differently. -/
example :
    containsR3 (.assign (.local "r") (.const (.int 4) .u64)) = false := by decide

/-- `e` is the digit upper bound `_ <= 57` at `.u8`. -/
private def exprHasDigitUpper : Expr → Bool
  | .cmp .le _ (.const (.int 57) .u8) => true
  | .cmp _ a b => exprHasDigitUpper a || exprHasDigitUpper b
  | .arith _ a b _ => exprHasDigitUpper a || exprHasDigitUpper b
  | .andThen a b => exprHasDigitUpper a || exprHasDigitUpper b
  | .orElse a b => exprHasDigitUpper a || exprHasDigitUpper b
  | .unop _ e _ => exprHasDigitUpper e
  | .deref p _ => exprHasDigitUpper p
  | .cast e _ => exprHasDigitUpper e
  | _ => false

/-- D5 witness: the digit loop tests `data[i] <= 57`. -/
def hasDigitBound : Stmt → Bool
  | .seq a b => hasDigitBound a || hasDigitBound b
  | .ite c t e => exprHasDigitUpper c || hasDigitBound t || hasDigitBound e
  | .while c b => exprHasDigitUpper c || hasDigitBound b
  | .block s => hasDigitBound s
  | _ => false

/-- The scanner model has the digit upper bound. -/
theorem number_has_digit_bound :
    hasDigitBound Sealean.Examples.numberFunc.body = true := by decide

/-- The scanner equality transfers the bound census to the elaborated term. -/
example : hasDigitBound sourceScanNumber.body = true := by
  rw [source_scan_number_eq]
  exact number_has_digit_bound

/-- With `58` instead of `57` the bound census fails. -/
example :
    exprHasDigitUpper
      (.cmp .le (.var "i" .u64) (.const (.int 58) .u8)) = false := by decide

/-! ## Axiom census -/

#print axioms source_json_parse_eq
#print axioms source_json_lex_eq
#print axioms source_json_machine_eq
#print axioms source_grammar_step_eq
#print axioms source_scan_number_eq
#print axioms elaboration_certificate
#print axioms eval_andThen_assoc
#print axioms u8_compare_promotion
#print axioms packed_record_fits
#print axioms source_index_scale
#print axioms target_facts
#print axioms jsonFull_has_ternary
#print axioms jsonLex_census
#print axioms jsonMachine_has_mod4
#print axioms grammarStep_census
#print axioms number_has_digit_bound

end Sealean.C.SourceSemantics
