/-
Evidence for the newuidmap conversion helper.

`run.sh` elaborates this file after building `Sealean.Newuidmap.Conversion` and
requires exactly one axiom report per theorem, naming only the repository's
allowed axioms, with no `sorryAx`.

The `#guard` rows are evaluator-level fixtures for the executable reference.
`#guard` elaborates its term at type `Bool` and evaluates it with the
elaborator's evaluator, so these rows are executed checks rather than kernel
evidence; the kernel-checked non-triviality witnesses live in the module. Every
input is a `List Char` literal, so the rows never depend on `String.toList`.
-/
import Sealean.Newuidmap.Conversion

open Sealean.Newuidmap

/-! ## Axiom census -/

#print axioms Sealean.Newuidmap.scanBody_denotes_body
#print axioms Sealean.Newuidmap.scanBody_of_denotes_body
#print axioms Sealean.Newuidmap.scan_some_denotes
#print axioms Sealean.Newuidmap.parseRef_sound
#print axioms Sealean.Newuidmap.parseRef_complete
#print axioms Sealean.Newuidmap.parseRef_ok_iff
#print axioms Sealean.Newuidmap.parseRef_range_of_negative
#print axioms Sealean.Newuidmap.parseRef_range_of_overflow
#print axioms Sealean.Newuidmap.parseRef_range_of_lt_lo
#print axioms Sealean.Newuidmap.parseRef_range_of_gt_hi
#print axioms Sealean.Newuidmap.parseRef_canceled_iff
#print axioms Sealean.Newuidmap.parseRef_notsup_iff
#print axioms Sealean.Newuidmap.a2iRef_eq_zero_iff
#print axioms Sealean.Newuidmap.a2iRef_eq_neg_one_iff
#print axioms Sealean.Newuidmap.a2iErrno_eq_range_iff
#print axioms Sealean.Newuidmap.okValue_eq_some
#print axioms Sealean.Newuidmap.parseRow_spec
#print axioms Sealean.Newuidmap.parseRow_sound
#print axioms Sealean.Newuidmap.parseRow_complete
#print axioms Sealean.Newuidmap.parseRow_none_of_upper
#print axioms Sealean.Newuidmap.parseRow_none_of_lower
#print axioms Sealean.Newuidmap.parseRow_none_of_count
#print axioms Sealean.Newuidmap.parseRows_spec
#print axioms Sealean.Newuidmap.parseRows_sound
#print axioms Sealean.Newuidmap.parseRows_complete

/-! ## Fixtures: accepted numerals, signs and whitespace -/

#guard decide ((parseRef ['0','x','1','0'] 0 convU64Max).status = ConvStatus.ok ∧
  (parseRef ['0','x','1','0'] 0 convU64Max).value = 16)
#guard decide ((parseRef ['0','X','1','F'] 0 convU64Max).status = ConvStatus.ok ∧
  (parseRef ['0','X','1','F'] 0 convU64Max).value = 31)
#guard decide ((parseRef ['0','1','0'] 0 convU64Max).status = ConvStatus.ok ∧
  (parseRef ['0','1','0'] 0 convU64Max).value = 8)
#guard decide ((parseRef ['0'] 0 0).status = ConvStatus.ok ∧
  (parseRef ['0'] 0 0).value = 0)
#guard decide ((parseRef ['+','0'] 0 convU64Max).status = ConvStatus.ok ∧
  (parseRef ['+','0'] 0 convU64Max).value = 0)
#guard decide ((parseRef ['-','0'] 0 convU64Max).status = ConvStatus.ok ∧
  (parseRef ['-','0'] 0 convU64Max).value = 0)
#guard decide ((parseRef ['-','0','x','0'] 0 convU64Max).status = ConvStatus.ok ∧
  (parseRef ['-','0','x','0'] 0 convU64Max).value = 0)
#guard decide ((parseRef ['4','2'] 0 convU64Max).status = ConvStatus.ok ∧
  (parseRef ['4','2'] 0 convU64Max).value = 42)
#guard decide ((parseRef ['\t','4','2'] 0 convU64Max).status = ConvStatus.ok ∧
  (parseRef ['\t','4','2'] 0 convU64Max).value = 42)
#guard decide ((parseRef ['\x0b','4','2'] 0 convU64Max).status = ConvStatus.ok ∧
  (parseRef ['\x0b','4','2'] 0 convU64Max).value = 42)
#guard decide ((parseRef ['\x0c','4','2'] 0 convU64Max).status = ConvStatus.ok ∧
  (parseRef ['\x0c','4','2'] 0 convU64Max).value = 42)
#guard decide ((parseRef ['\r','\n','4','2'] 0 convU64Max).status = ConvStatus.ok ∧
  (parseRef ['\r','\n','4','2'] 0 convU64Max).value = 42)
#guard decide ((parseRef ['4','2','9','4','9','6','7','2','9','4'] 0 (convU32Max - 1)).status =
    ConvStatus.ok ∧
  (parseRef ['4','2','9','4','9','6','7','2','9','4'] 0 (convU32Max - 1)).value = 4294967294)

/-! ## Fixtures: trailing text and prefixes without a numeral body -/

#guard decide ((parseRef [' ',' ','+','4','2',' '] 0 convU64Max).status = ConvStatus.notsup ∧
  (parseRef [' ',' ','+','4','2',' '] 0 convU64Max).value = 42)
#guard decide ((parseRef ['0','8'] 0 convU64Max).status = ConvStatus.notsup ∧
  (parseRef ['0','8'] 0 convU64Max).value = 0)
#guard decide ((parseRef ['0','7','8'] 0 convU64Max).status = ConvStatus.notsup ∧
  (parseRef ['0','7','8'] 0 convU64Max).value = 7)
#guard decide ((parseRef ['0','x'] 0 convU64Max).status = ConvStatus.notsup ∧
  (parseRef ['0','x'] 0 convU64Max).value = 0)
#guard decide ((parseRef ['0','b','1','0','1'] 0 convU64Max).status = ConvStatus.notsup ∧
  (parseRef ['0','b','1','0','1'] 0 convU64Max).value = 0)
#guard decide ((parseRef ['1','x'] 0 convU64Max).status = ConvStatus.notsup ∧
  (parseRef ['1','x'] 0 convU64Max).value = 1)

/-! ## Fixtures: negative numerals and the early return -/

#guard decide ((parseRef ['-','1'] 0 convU64Max).status = ConvStatus.range ∧
  (parseRef ['-','1'] 0 convU64Max).value = 0)
#guard decide ((parseRef ['-','5','x'] 0 convU64Max).status = ConvStatus.range ∧
  (parseRef ['-','5','x'] 0 convU64Max).value = 0)
#guard decide
  ((parseRef ['-','9','2','2','3','3','7','2','0','3','6','8','5','4','7','7','5','8','0','8']
      0 convU64Max).status = ConvStatus.range ∧
  (parseRef ['-','9','2','2','3','3','7','2','0','3','6','8','5','4','7','7','5','8','0','8']
      0 convU64Max).value = 0)
#guard decide
  ((parseRef ['-','1','8','4','4','6','7','4','4','0','7','3','7','0','9','5','5','1','6','1','6']
      0 convU64Max).status = ConvStatus.range ∧
  (parseRef ['-','1','8','4','4','6','7','4','4','0','7','3','7','0','9','5','5','1','6','1','6']
      0 convU64Max).value = 0)

/-! ## Fixtures: inputs with no numeral -/

#guard decide ((parseRef [] 0 convU64Max).status = ConvStatus.canceled ∧
  (parseRef [] 0 convU64Max).value = 0)
#guard decide ((parseRef [' ',' ',' '] 0 convU64Max).status = ConvStatus.canceled ∧
  (parseRef [' ',' ',' '] 0 convU64Max).value = 0)
#guard decide ((parseRef ['-'] 0 convU64Max).status = ConvStatus.canceled ∧
  (parseRef ['-'] 0 convU64Max).value = 0)

/-! ## Fixtures: bounds and overflow -/

#guard decide ((parseRef ['4','2','9','4','9','6','7','2','9','5'] 0 (convU32Max - 1)).status =
    ConvStatus.range ∧
  (parseRef ['4','2','9','4','9','6','7','2','9','5'] 0 (convU32Max - 1)).value = 4294967294)
#guard decide ((parseRef ['0'] 1 convU32Max).status = ConvStatus.range ∧
  (parseRef ['0'] 1 convU32Max).value = 1)
#guard decide ((parseRef ['1'] 0 0).status = ConvStatus.range ∧
  (parseRef ['1'] 0 0).value = 0)
#guard decide
  ((parseRef ['1','8','4','4','6','7','4','4','0','7','3','7','0','9','5','5','1','6','1','5']
      0 convU64Max).status = ConvStatus.ok ∧
  (parseRef ['1','8','4','4','6','7','4','4','0','7','3','7','0','9','5','5','1','6','1','5']
      0 convU64Max).value = 18446744073709551615)
#guard decide
  ((parseRef ['1','8','4','4','6','7','4','4','0','7','3','7','0','9','5','5','1','6','1','6']
      0 convU64Max).status = ConvStatus.range ∧
  (parseRef ['1','8','4','4','6','7','4','4','0','7','3','7','0','9','5','5','1','6','1','6']
      0 convU64Max).value = 18446744073709551615)
#guard decide
  ((parseRef ['1','8','4','4','6','7','4','4','0','7','3','7','0','9','5','5','1','6','1','5']
      0 (convU64Max - 1)).status = ConvStatus.range ∧
  (parseRef ['1','8','4','4','6','7','4','4','0','7','3','7','0','9','5','5','1','6','1','5']
      0 (convU64Max - 1)).value = 18446744073709551614)

/-! ## Fixtures: the parser's three calls -/

#guard decide (parseRow ⟨['1','0','0','0'], ['2','0','0','0'], ['5']⟩ =
  some ⟨1000, 2000, 5⟩)
#guard decide (parseRow ⟨['1','0','0','0'], ['2','0','0','0'], ['0']⟩ = none)
#guard decide (parseRows [⟨['1','0','0','0'], ['2','0','0','0'], ['5']⟩,
    ⟨['4','2','9','4','9','6','7','2','9','4'], ['0'], ['1']⟩] =
  some [⟨1000, 2000, 5⟩, ⟨4294967294, 0, 1⟩])
#guard decide (parseRow
  ⟨['4','2','9','4','9','6','7','2','9','4'], ['4','2','9','4','9','6','7','2','9','4'], ['1']⟩ =
  some ⟨4294967294, 4294967294, 1⟩)
#guard decide (parseRow
  ⟨['4','2','9','4','9','6','7','2','9','4'], ['4','2','9','4','9','6','7','2','9','4'], ['2']⟩ =
  none)
