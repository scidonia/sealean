/-
Evaluator-level contract fixtures for the byte-level base-0 conversion layer.

These eight `#guard` rows are diagnostics, not kernel evidence: the kernel
theorems in `Sealean.Newuidmap.Bridge.Conversion` are the evidence, and
`Check.lean` is the axiom census. The rows cover the canonical byte-to-char
map, the hex/octal/decimal accepted grammar, the negative and overflow
statuses, the saturation values, and one byte-level row parse.
-/
import Sealean.Newuidmap.Bridge.Conversion

open Sealean.Newuidmap.Bridge

#guard bytesToChars [48, 120, 49, 48] = ['0', 'x', '1', '0']
#guard decide ((Sealean.Newuidmap.parseRef (bytesToChars [48, 120, 49, 48]) 0 99).status = .ok ∧ (Sealean.Newuidmap.parseRef (bytesToChars [48, 120, 49, 48]) 0 99).value = 16)
#guard (Sealean.Newuidmap.parseRef (bytesToChars [48, 49, 48]) 0 99).value = 8
#guard (Sealean.Newuidmap.parseRef (bytesToChars [49, 48, 48, 48]) 0 Sealean.Newuidmap.convU64Max).value = 1000
#guard decide ((Sealean.Newuidmap.parseRef (bytesToChars [45, 49]) 0 99).status = .range ∧ (Sealean.Newuidmap.parseRef (bytesToChars (List.replicate 20 57)) 0 99).status = .range)
#guard strtoumaxBase0Value .minus 1 = ((Sealean.Newuidmap.convU64Max : Int), false)
#guard strtoumaxBase0Value .none (2 ^ 64) = ((Sealean.Newuidmap.convU64Max : Int), true)
#guard decide (parseRowsBytes [⟨[49, 48, 48, 48], [49, 48, 48, 48, 48, 48], [49]⟩] = some [⟨1000, 100000, 1⟩] ∧ strtoimaxBase0Value .minus (2 ^ 63) = (-((2 ^ 63 : Nat) : Int), false))
