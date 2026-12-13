/-
The kernel census and the checked witnesses of the per-unit refinements.

`tests/newuidmap/refinement/units/run.sh` requires exactly one `#print axioms`
report per name below, each naming only `propext`, `Classical.choice`,
`Quot.sound` or no axiom at all, and no `sorryAx` anywhere. The `#guard` rows
inhabit the statements' success, failure, rejection and overflow branches; the
`example`s apply the theorems at the model's checked fixtures. This file
defines nothing; it is elaborated with `lake env lean`.
-/
import Sealean.Newuidmap.Refinement

namespace Sealean.Newuidmap

/-! ## The census -/

#print axioms a2i_refines
#print axioms a2iRef_refines
#print axioms getMapRanges_refines
#print axioms getMapRanges_none_iff
#print axioms getMapRanges_argc_reject
#print axioms getMapRanges_negative
#print axioms getMapRanges_allocFailure
#print axioms verifyRange_refines
#print axioms verifyRange_refines_authorized
#print axioms verifyRanges_refines
#print axioms verifyRanges_rejected
#print axioms cPrintU_refines
#print axioms encode_refines
#print axioms loopEncode_refines
#print axioms writeMapping_refines
#print axioms loopEncode_some_lt
#print axioms loopEncode_overflow
#print axioms cBufsize_eq_bufSize
#print axioms bufsize_allocFailure
#print axioms writeFull_refines
#print axioms cWriteFull_full
#print axioms writeFull_kernel_post
#print axioms writeFull_pilot_compatible

/-! ## F1: the `a2i` chain's branches -/

#guard decide (cA2i ['1','0','0','0'] 0 rowUpperMax = ⟨.ok, 1000⟩)
#guard decide (cA2i ['-','5'] 0 rowUpperMax = ⟨.range, 0⟩)
#guard decide (cA2i ['0','x','1','0'] 0 rowUpperMax = ⟨.ok, 16⟩)
#guard decide (cA2i ['1','2','x'] 0 rowUpperMax = ⟨.notsup, 12⟩)
#guard decide (cA2i [] 0 rowUpperMax = ⟨.canceled, 0⟩)

/-! ## F2: `get_map_ranges`' rows and refusals -/

#guard decide (cGetMapRanges 2 6 [row100, row102] true =
  some (RowsToC [parsedRow100, parsedRow102]))
#guard decide (cGetMapRanges 2 5 [row100] true = none)
#guard decide (cGetMapRanges 2 6 [row100] false = none)
#guard decide (cGetMapRanges (-1) 6 [] true = none)
#guard decide (cGetMapRanges 0 0 [] true = some [])
#guard decide (cGetMapRanges 1 3
  [⟨['4','2','9','4','9','6','7','2','9','5'], ['0'], ['1']⟩] true = none)

/-! ## F3: one row's authorization branches -/

#guard decide (cVerifyRange twoRowVerifier ⟨0,0,0⟩ = false)
#guard decide (cVerifyRange emptyVerifier ⟨1000,1000,1⟩ = true)
#guard decide (cVerifyRange twoRowVerifier ⟨1000,100,2⟩ = true)

example : Authorized emptyVerifier.rows emptyVerifier.snap
    (MapRange.ofC ⟨1000,1000,1⟩) :=
  verifyRange_refines_authorized (by decide)

/-! ## F4: the traversal -/

#guard decide (cVerifyRanges twoRowVerifier (RowsToC [parsedRow100, parsedRow102]) = true)
#guard decide (cVerifyRanges twoRowVerifier [] = true)

/-! ## F5: the rejection path -/

example : newuidmapWrite twoRowVerifier [row105] Mem.empty = .rejected := by
  have hnone : verifyInputs twoRowVerifier [row105] = none := by decide
  exact newuidmapWrite_rejected hnone Mem.empty

/-! ## F6: `%lu` -/

#guard decide (cPrintU 0 = [48])
#guard decide (cPrintU 10 = [49,48])
#guard decide (cPrintU 1000 = [49,48,48,48])

/-! ## F7: the row and the whole text -/

#guard decide (cEncode [⟨1000,100,2⟩] = encodeRow ⟨1000,100,2⟩)
#guard decide (cEncode [] = [])

/-! ## F8: the `seprintf` loop and the request bytes -/

#guard decide (cLoopEncode 0 (bufsize 2) (RowsToC [parsedRow100, parsedRow102]) =
  some ((requestBytes [parsedRow100, parsedRow102]).length,
    requestBytes [parsedRow100, parsedRow102]))
#guard decide (cLoopEncode 0 1 [⟨0,0,0⟩] = none)
#guard decide (cLoopEncode 0 133 (RowsToC [parsedRow100, parsedRow102]) =
  loopEncode 0 133 (RowsToC [parsedRow100, parsedRow102]))

/-! ## F9: `bufsize` and the allocation failure -/

#guard decide (cBufsize 2 = 133)

example : XmallocExit [.int ((bufSize 2 : Nat) : Int)] occupiedHeap := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  have hnone : writeMapping occupiedHeap [parsedRow100, parsedRow102] = none :=
    (writeMapping_none_iff (rowsBounded_toC_of_parseRows hparsed)).mpr (by decide)
  exact xmallocExit_of_writeMapping_none (rowsBounded_toC_of_parseRows hparsed) hnone

example : newuidmapWrite twoRowVerifier [row100, row102] occupiedHeap = .allocFailure := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  have hv : verifyInputs twoRowVerifier [row100, row102]
      = some [parsedRow100, parsedRow102] := by decide
  have hm : Mem.nextFresh occupiedHeap = false := by decide
  exact newuidmapWrite_allocFailure hv (rowsBounded_toC_of_parseRows hparsed) hm

/-! ## F10: `write_full`'s loop -/

#guard decide (cWriteFull 6 [.wrote 6] = (0, 6))
#guard decide (cWriteFull 6 [.wrote 2, .failed] = (-1, 2))
#guard decide (cWriteFull 6 [.eintr, .wrote 6] = (0, 6))
#guard decide (cWriteFull 6 [] = (-1, 0))

/-! ## F11: compatibility with `writeRequest_step`/`pilot_compose` -/

example {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} {m₀ m : Mem} {buf : Block}
    (h : newuidmapWrite v is m₀ = .request rows buf m)
    {fd : Nat} (env : Env) (dest : Option VarName) (k : Cont) :
    cWriteFull (requestBytes rows).length [.wrote (requestBytes rows).length] =
        (0, (requestBytes rows).length) ∧
      Step ⟨env, m,
          .extern (writeFullVerified buf 0 (requestBytes rows).length 0 (Or.inl rfl))
            [.const (.int (fd : Int)) .i32, .const (.ptr buf 0) (.ptr .void),
              .const (.int ((requestBytes rows).length : Int)) .u64] dest, k⟩
        (finish (bindDest env dest (.int 0)) m k) :=
  writeFull_pilot_compatible h env dest k

end Sealean.Newuidmap
