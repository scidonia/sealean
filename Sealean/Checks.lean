/-
Executable checks of the value, chunk and memory semantics, plus the axiom
report for the contract layer. `lake build` compiles this module; the recorded
axiom report is read from that build.

The `#guard`s are decidable facts about closed terms: they pin the arithmetic,
conversion, encoding and fault behaviour the prose in `docs/c-semantics.md`
describes. They are not a proof of the semantics; the kernel-checked theorems
in `Sealean.Core.Mem` and `Sealean.Examples.StoreByte` are.
-/

import Sealean
import Sealean.C.Source.Public
import Sealean.C.Source.PackNonzero
import Sealean.Pillow.Jpeg.GuardProof
import Sealean.Pillow.Jpeg.Safety
import Sealean.Sqlite.Wal.Checksum
import Sealean.Sqlite.Wal.DecoderProof
import Sealean.Sqlite.Wal.Prefix
import Sealean.Contracts.Safety
import Sealean.Sqlite.Btree.SafetyProof

namespace Sealean.Checks

open Sealean
open Sealean.Contracts
open Sealean.Examples

/-- Observers over `Except` results, since the core library does not give
`Except` a `BEq`/`DecidableEq` instance. -/
def okIs (r : Except Fault Val) (v : Val) : Bool :=
  match r with
  | .ok w => w == v
  | .error _ => false

def errIs (r : Except Fault Val) (f : Fault) : Bool :=
  match r with
  | .ok _ => false
  | .error g => g == f

def okBool (r : Except Fault Bool) (b : Bool) : Bool :=
  match r with
  | .ok w => w == b
  | .error _ => false

/-! ## Arithmetic -/

#guard Val.normalize 8 300 == 44
#guard Val.signedValue 8 255 == -1
#guard okIs (Val.arith .u8 .add (.int 250) (.int 10)) (.int 4)
#guard errIs (Val.arith .i8 .add (.int 127) (.int 1)) .signedOverflow
#guard errIs (Val.arith .i8 .sub (.int (-128)) (.int 1)) .signedOverflow
#guard errIs (Val.arith .u8 .div (.int 1) (.int 0)) .divisionByZero
#guard errIs (Val.arith .u8 .shl (.int 1) (.int 8)) .invalidShift
#guard okIs (Val.compare .u8 .lt (.int 3) (.int 4)) (.int 1)
#guard okIs (Val.compare .i8 .lt (.int 255) (.int 0)) (.int 1)
#guard okIs (Val.cast .i8 .u8 (.int 255)) (.int 255)

/-! ## Chunks, encoding and decoding -/

#guard Chunk.size .u32 == 4
#guard Chunk.align .u64 == 8
#guard Chunk.decode .u8 [MemVal.byte 42] == .int 42
#guard Chunk.decode .i8 [MemVal.byte 255] == .int (-1)
#guard Chunk.decode .ptr
  ((List.range 8).map (fun i => MemVal.frag (.ptr 3 5) 8 i)) == .ptr 3 5
#guard Chunk.decode .ptr [MemVal.byte 1] == .undef

/-! ## Memory -/

#guard (Mem.alloc Mem.empty 4).2 == 1
#guard ((Mem.alloc Mem.empty 4).1.block? 1).isSome
#guard (Mem.load Mem.empty .u8 1 0).isOk == false
#guard (Mem.store Mem.empty .u8 1 0 (.int 1)).isOk == false

/-! ## Pointer ordering -/

/-- Two live four-byte blocks, identities 1 and 2; block 0 (null) and block 3
are dead. -/
def pointerOrderMem : Mem :=
  { blocks := fun b =>
      if b = 1 then some (Alloc.fresh 4)
      else if b = 2 then some (Alloc.fresh 4)
      else none
    next := 3 }

/-- `aData` at block 1 offset 0 and `aEnd` at its one-past offset 4. -/
def pointerOrderEnv : Env := fun x =>
  if x = "aData" then some (.ptr 1 0)
  else if x = "aEnd" then some (.ptr 1 4)
  else none

-- a live, in-extent same-block pair orders (offset 4 is the one-past end)
#guard okIs (Sealean.C.Source.pointerOrder pointerOrderMem .lt (.ptr 1 0) (.ptr 1 4))
  (.int 1)
-- a dead block faults
#guard errIs (Sealean.C.Source.pointerOrder pointerOrderMem .lt (.ptr 3 0) (.ptr 3 1))
  .undefinedValue
-- an offset beyond the allocation faults
#guard errIs (Sealean.C.Source.pointerOrder pointerOrderMem .lt (.ptr 1 0) (.ptr 1 5))
  .undefinedValue
-- a cross-block pair faults
#guard errIs (Sealean.C.Source.pointerOrder pointerOrderMem .lt (.ptr 1 0) (.ptr 2 0))
  .undefinedValue

/-- The source evaluator threads the memory into the comparison: the live pair
evaluates to `true`, so `evalExpr`'s `.ptrCmp` reaches the new rule. This also
witnesses the adapted `evalCond_ptrCmp_lt` at a concrete instance. -/
example :
    Sealean.C.Source.evalCond pointerOrderEnv pointerOrderMem
      (.ptrCmp .lt (.var "aData" (.ptr .u32)) (.var "aEnd" (.ptr .u32)))
      = .ok true := by
  rw [Sealean.Sqlite.Wal.evalCond_ptrCmp_lt (aBlock := 1) (blk := Alloc.fresh 4)
    (o1 := 0) (o2 := 4)
    (by simp [pointerOrderEnv]) (by simp [pointerOrderEnv])
    (by simp [pointerOrderMem]) (by decide) (by decide)]
  rfl

/-! ## Expression evaluation -/

def checkEnv : Env := fun x => if x = "x" then some (.int 7) else none

#guard okIs (evalExpr checkEnv Mem.empty
    (.arith .add (.var "x" .u32) (.const (.int 1) .u32) .u32)) (.int 8)
#guard errIs (evalExpr checkEnv Mem.empty (.var "missing" .u32)) .unboundVariable
#guard okBool (evalCond checkEnv Mem.empty (.cmp .lt (.var "x" .u32) (.const (.int 9) .u32)))
    true

/-! ## The computable interpreter -/

/-! ## The computable interpreter -/

#guard (match run 40 (initState Examples.skipFunc [.int 3, .int 7] Mem.empty) with
  | some (.ret (.int 7) _) => true
  | _ => false)

#guard (match run 8 (initState Examples.skipFunc [.int 5, .int 5] Mem.empty) with
  | some (.ret (.int 5) _) => true
  | _ => false)

/-! ## Axiom report -/

#print axioms Mem.store_eq_stored
#print axioms Mem.stored_load
#print axioms Mem.stored_cell_other
#print axioms Mem.stored_cell_same_out
#print axioms Contracts.Footprint.range_closed
#print axioms Contracts.Assertion.star_comm
#print axioms Examples.storeByte_totalCorrect
#print axioms Json.correct_of_agrees
#print axioms Json.complete_of_agrees
#print axioms Json.specCorrect_of_agrees
#print axioms Json.toyReference_correct
#print axioms Step_stepFun
#print axioms run_sound
#print axioms Examples.skip_totalCorrect
#print axioms Examples.skipWs_totalCorrect
#print axioms Examples.number_totalCorrect
#print axioms Examples.number_value_bound
#print axioms Examples.number_maximal
#print axioms extern_step_contract
#print axioms stage1Compose_totalCorrect
#print axioms Json.Stage1.masksKernel_satisfies
#print axioms Json.Stage1.entryKernel_satisfies
#print axioms Json.Stage1.escapeKernel_satisfies
#print axioms Json.Stage1.utf8Kernel_satisfies
#print axioms Json.Abi.wordOf_wordBytes
#print axioms Json.Abi.statusOfCode?_statusCode
#print axioms Json.Abi.decodeHeader_statusWord
#print axioms Json.Abi.decodeRecord_encodeRecord_token
#print axioms Json.Abi.decodeTokens_recordWords_recordBytes
#print axioms Json.Abi.encodeTape_length
#print axioms Json.Abi.encodeTape_count
#print axioms Json.Abi.decodeTape_encodeTape
#print axioms Json.Abi.decodeTape_projections
#print axioms allocKernel_satisfies
#print axioms freeKernel_satisfies
#print axioms allocPost_fresh
#print axioms allocPost_extent
#print axioms freePost_release
#print axioms alloc_step
#print axioms free_step
#print axioms allocFree_run
#print axioms Examples.literal_totalCorrect
#print axioms Examples.emitRecord_totalCorrect
#print axioms Examples.scanString_totalCorrect

#print axioms Examples.stateOfCode?_stateCode
#print axioms Examples.stepTag_stateCode
#print axioms Examples.packTriple_range
#print axioms Examples.packTrans_unpack
#print axioms Examples.grammarStepKernel_satisfies
#print axioms Examples.drive_append
#print axioms Examples.drive_stack_bound
#print axioms Examples.drive_depth_lt_cap
#print axioms Examples.drive_accept_iff
#print axioms Examples.grammar_inv_init
#print axioms Examples.grammar_pass
#print axioms Examples.grammar_exit
#print axioms Examples.grammar_faultless
#print axioms Examples.grammar_totalCorrect
#print axioms Examples.grammar_agreement
#print axioms Examples.tape_decode_unique

#print axioms Examples.JV_iff_V
#print axioms Examples.drive_accept_iff_full
#print axioms Examples.tokenCount_eq
#print axioms Examples.depth_eq
#print axioms Examples.observe_ok_iff
#print axioms Examples.observe_invalid_no_value
#print axioms Examples.observe_inputTooLong_iff
#print axioms Examples.observe_outOfCapacity_iff
#print axioms Examples.observe_depthExceeded_JV
#print axioms Examples.observe_offset_bounds
#print axioms Examples.observe_offset_limit_positions
#print axioms Examples.observe_offset_first_failure
#print axioms Examples.observe_correct_complete

#print axioms Json.Walk.tokenize_sound
#print axioms Json.Walk.tokenize_canonical
#print axioms Json.Walk.walk_simulation
#print axioms Json.Walk.walk_header_wellFormed
#print axioms Json.Walk.walk_tokens_wellFormed
#print axioms Json.Walk.walk_record_agreement
#print axioms Json.Walk.walk_totalCorrect
#print axioms Json.Walk.walk_totalCorrect_at_walk
#print axioms Json.Walk.walk_outcome
#print axioms Json.Walk.walk_worked_example

#print axioms Json.cProducer_agrees
#print axioms Json.cProducer_agrees_of_premise
#print axioms Json.cProducer_agrees_accept
#print axioms Json.cProducer_agrees_refuse
#print axioms Json.walkReference_premise
#print axioms Json.walkReference_agrees
#print axioms Json.cProducer_abi_decode
#print axioms Json.walkParse_sound
#print axioms Json.walkParse_complete
#print axioms Json.walkParse_invalid
#print axioms Json.walkParse_ok_witness
#print axioms Json.observe_refusal_some
#print axioms Json.walkParse
#print axioms Json.walkReference

#print axioms Json.specCorrect_of_premise
#print axioms Json.specCorrect_leanllvm
#print axioms Json.specCorrect_walkReference

#print axioms Json.benchmarkLimits_maxInput_lt_two_pow_30
#print axioms Json.withinLimits_length_lt_two_pow_30
#print axioms Json.benchmarkLimits_capacity
#print axioms Json.statusCode_ok
#print axioms Json.benchmark_specCorrect

#print axioms Step_iff_stepFun
#print axioms run_deterministic
#print axioms HaltsTo.exists_run
#print axioms HaltsTo_deterministic
#print axioms Contracts.satisfiesTotal_verified
#print axioms Examples.skip_verified
#print axioms Examples.skip_faultFree
#print axioms Examples.skip_zero_one_no_addressOfLocal

#print axioms Examples.jsonParse_totalCorrect
#print axioms Examples.jsonParse_verified
#print axioms Examples.jsonParse_faultFree
#print axioms Examples.jsonParse_null_slice
#print axioms Examples.jsonParse_invalid_return
#print axioms Examples.jsonParse_limit_return

#print axioms Examples.extern_step_ofContract
#print axioms Examples.input_bytes_of_readable
#print axioms Examples.bytes_unique
#print axioms Examples.rfcEnd_sound
#print axioms Examples.rfcEnd_complete
#print axioms Examples.rfcEnd_eq_scalarEnd_iff
#print axioms Examples.rfcEnd_le_scalarEnd
#print axioms Examples.stringKernel_pre
#print axioms Examples.numberKernel_pre
#print axioms Examples.literalKernel_pre
#print axioms Examples.rfcNumber_totalCorrect
#print axioms Examples.rfcNumber_accepts
#print axioms Examples.rfcNumber_refuses
#print axioms Examples.rfcNumberKernel_pre
#print axioms Examples.jsonScalars_entry_steps
#print axioms Examples.jsonScalars_totalCorrect
#print axioms Examples.jsonScalars_verified
#print axioms Examples.jsonScalars_string_slice
#print axioms Examples.jsonScalars_number_slice
#print axioms Examples.jsonScalars_true_slice
#print axioms Examples.jsonScalars_false_slice
#print axioms Examples.jsonScalars_tokenAt_accept
#print axioms Examples.jsonScalars_frame_of_post
#print axioms Examples.jsonScalars_header_of_post
#print axioms Examples.jsonScalars_record_of_post
#print axioms Examples.scalarsBodyLines_nonempty
#print axioms Examples.jsonScalarsWitness_string_escape
#print axioms Examples.jsonScalarsWitness_string_utf8
#print axioms Examples.jsonScalarsWitness_number

#print axioms Examples.refLex_eq_of_tokenize
#print axioms Examples.refLex_length_le
#print axioms Examples.refLexCount_le_length
#print axioms Examples.refLexCount_eq_length
#print axioms Examples.refLexCount_eq_maxTokens
#print axioms Examples.depth_le_length
#print axioms Examples.machineStatus_ok_iff
#print axioms Examples.machineStatus_invalid_iff
#print axioms Examples.machineStatus_depthExceeded_iff
#print axioms Examples.refStatus_refObservation
#print axioms Examples.refStatus_refObservation_general
#print axioms Examples.refStatus_ne_depthExceeded_of_short
#print axioms Examples.refStatus_depthExceeded_no_document
#print axioms Examples.scanToken_totalCorrect
#print axioms Examples.scanTokenKernel_pre
#print axioms Examples.grammarStep_totalCorrect
#print axioms Examples.grammarStepKernel_exec
#print axioms Examples.jsonLex_totalCorrect
#print axioms Examples.jsonLexKernel_pre
#print axioms Examples.jsonMachine_totalCorrect
#print axioms Examples.jsonMachineKernel_pre
#print axioms Examples.jsonFull_totalCorrect
#print axioms Examples.jsonFull_verified
#print axioms Examples.jsonFull_faultFree
#print axioms Examples.fullBodyLines_nonempty
#print axioms Examples.fullWitnessPre
#print axioms Examples.jsonFullWitness_null
#print axioms Examples.jsonFullWitness_array
#print axioms Examples.jsonFullWitness_trailing
#print axioms Examples.jsonFullWitness_capacity
#print axioms Examples.jsonFullWitness_array_nine
#print axioms Examples.jsonFullWitness_longNumber
#print axioms Examples.jsonFullWitness_tooDeep

#print axioms Examples.refLex_longNumber
#print axioms Examples.refStatus_spaced_two
#print axioms Examples.refStatus_array_capacity
#print axioms Examples.refStatus_tooDeep
#print axioms Examples.refStatus_longNumber

#print axioms Json.cEntryObservation
#print axioms Json.cEntryProducer
#print axioms Json.CReferencePremise
#print axioms Json.refStatus_ok_witness
#print axioms Json.refStatus_ok_of_valid
#print axioms Json.refStatus_invalid_no_document
#print axioms Json.cReferenceParse
#print axioms Json.cReferenceParse_sound
#print axioms Json.cReferenceParse_complete
#print axioms Json.cReferenceParse_invalid
#print axioms Json.cReferenceParse_error_not_ok
#print axioms Json.cReference
#print axioms Json.cReference_parse_refuses
#print axioms Json.cReference_premise
#print axioms Json.cEntry_agrees
#print axioms Json.cEntry_specCorrect
#print axioms Json.cReference_specCorrect
#print axioms Json.cEntryObservation_null
#print axioms Json.heapRecordWords
#print axioms Json.decodeHeapWords
#print axioms Json.jsonParseCall
#print axioms Json.headerWellFormed_refusal
#print axioms Json.heapRecordWords_recordBytes
#print axioms Json.jsonFullFunc_name
#print axioms Json.fullWitnessMem_bytes
#print axioms Json.decodeHeapWords_eq
#print axioms Json.jsonParse_entry
#print axioms Json.jsonParse_entry_correct
#print axioms Json.fullWitnessCall
#print axioms Json.jsonParse_entry_correct_cReference
#print axioms Json.jsonParse_entry_policy_run
#print axioms Json.jsonParse_entry_invalid
#print axioms Json.jsonParse_entry_capacity
#print axioms Json.jsonParse_entry_depth
#print axioms Json.jsonParse_entry_longNumber

#print axioms Examples.tapeWords
#print axioms Examples.tapeCountWord
#print axioms Json.publicCount
#print axioms Json.publicHeader
#print axioms Json.publicWords
#print axioms Json.heapRecordWordsOpt
#print axioms Json.decodePublicHeader
#print axioms Json.decodePublicResult
#print axioms Json.fullDisjointInputTape
#print axioms Json.sourceAdmittedCall
#print axioms Json.sourceAdmittedCall_cap_two
#print axioms Json.decodeHeader_ok_any
#print axioms Json.heapRecordWordsOpt_eq_recordWords
#print axioms Json.heapRecordWordsOpt_congr
#print axioms Json.heapRecordWordsOpt_eq_none_of_load_fail
#print axioms Json.refLexStatus_ok_of_refStatus_ok
#print axioms Json.publicCount_eq_tokens_length
#print axioms Json.publicHeader_wellFormed
#print axioms Json.statusWord_zeroPayload
#print axioms Json.statusWord_publicHeader
#print axioms Json.decodeHeader_publicHeader
#print axioms Json.publicHeader_observation
#print axioms Json.decodePublicHeader_congr
#print axioms Json.decodePublicResult_public_ok
#print axioms Json.decodePublicResult_public_refusal
#print axioms Json.decodePublicResult_public
#print axioms Json.decodePublicResult_congr
#print axioms Json.decodePublicResult_none_of_missing_prefix
#print axioms Json.sourceAdmittedCall_jsonFullPre
#print axioms Json.fullDisjoint_header_safe
#print axioms Json.fullDisjoint_input_header_ne
#print axioms Json.fullWitnessSourceCall
#print axioms Json.jsonParse_source_entry
#print axioms Json.oldDisjoint_admits_overlap
#print axioms Json.publicCount_nullBytes
#print axioms Json.oldStatusStoreMem
#print axioms Json.decodePublicHeader_oldStatusStore
#print axioms Json.decodePublicResult_zeroCount
#print axioms Json.oldStatusStore_regression
#print axioms Json.decodePublicResult_null_run

#print axioms Json.statusCode_lt_sixteen
#print axioms Json.lexCode_div16
#print axioms Json.jsonLexKernel_exec_source
#print axioms Json.jsonMachineKernel_exec_source
#print axioms Json.sourceJsonLex_totalCorrect
#print axioms Json.sourceJsonMachine_totalCorrect
#print axioms Json.sourceJsonParse_totalCorrect
#print axioms Json.sourceSummarySteps
#print axioms Json.sourceSummarySteps_holds
#print axioms Json.jsonFrame_input_preserved
#print axioms Json.jsonFrame_other_cells
#print axioms Json.frame_length_le_cap
#print axioms Json.json_parse_c_total_correct
#print axioms Json.refStatus_null_two
#print axioms Json.boundaryWitnessMem
#print axioms Json.json_parse_c_invalid
#print axioms Json.json_parse_c_capacity
#print axioms Json.json_parse_c_depth
#print axioms Json.json_parse_c_boundary_offset
#print axioms Json.json_parse_c_null_decodes
#print axioms Json.sourceReachableSteps

#print axioms Sealean.C.SourceSemantics.source_json_parse_eq
#print axioms Sealean.C.SourceSemantics.source_json_lex_eq
#print axioms Sealean.C.SourceSemantics.source_json_machine_eq
#print axioms Sealean.C.SourceSemantics.source_grammar_step_eq
#print axioms Sealean.C.SourceSemantics.source_scan_number_eq
#print axioms Sealean.C.SourceSemantics.elaboration_certificate
#print axioms Sealean.C.SourceSemantics.eval_andThen_assoc
#print axioms Sealean.C.SourceSemantics.u8_compare_promotion
#print axioms Sealean.C.SourceSemantics.packed_record_fits
#print axioms Sealean.C.SourceSemantics.source_index_scale
#print axioms Sealean.C.SourceSemantics.target_facts
#print axioms Sealean.C.SourceSemantics.jsonFull_has_ternary
#print axioms Sealean.C.SourceSemantics.jsonLex_census
#print axioms Sealean.C.SourceSemantics.jsonMachine_has_mod4
#print axioms Sealean.C.SourceSemantics.grammarStep_census
#print axioms Sealean.C.SourceSemantics.number_has_digit_bound
#print axioms Sealean.C.Digit.number_totalCorrect_wide
#print axioms Sealean.C.Digit.sourceScanNumber_body
#print axioms Sealean.C.Digit.numberKernel_exec
#print axioms Sealean.C.Digit.scan_number_boundary_witness
#print axioms Sealean.C.GrammarTable.sourceGrammarStep_body
#print axioms Sealean.C.GrammarTable.grammarStep_kernel_exec
#print axioms Sealean.C.GrammarTable.grammarStep_boundary_witness
#print axioms Sealean.C.String.eval_orElse_assoc
#print axioms Sealean.C.String.eval_orRightChain_orElse
#print axioms Sealean.C.String.eval_orLeftChain_eq_orRightChain
#print axioms Sealean.C.String.haltsTo_step
#print axioms Sealean.C.String.haltsTo_fault_iff
#print axioms Sealean.C.String.haltsTo_skip_seq
#print axioms Sealean.C.String.haltsTo_ret_seq
#print axioms Sealean.C.String.haltsTo_ite_congr
#print axioms Sealean.C.String.haltsTo_final_if_fold
#print axioms Sealean.C.String.EvalEq_normExpr
#print axioms Sealean.C.String.StEq.symm
#print axioms Sealean.C.String.CtxRel.symm
#print axioms Sealean.C.String.resume_transport
#print axioms Sealean.C.String.resumeRet_transport
#print axioms Sealean.C.String.resumeBreak_transport
#print axioms Sealean.C.String.resumeContinue_transport
#print axioms Sealean.C.String.step_OEq
#print axioms Sealean.C.String.haltsTo_StEq
#print axioms Sealean.C.String.haltsTo_StEq_iff
#print axioms Sealean.C.String.haltsTo_assignLocal_seq
#print axioms Sealean.C.String.StEq_emitBody
#print axioms Sealean.C.String.StEq_emitWhile
#print axioms Sealean.C.String.sourceScanString_census
#print axioms Sealean.C.String.sourceScanString_body_eq
#print axioms Sealean.C.String.sourceScanString_totalCorrect
#print axioms Sealean.C.String.sourceScanString_accept_witness
#print axioms Sealean.C.String.sourceScanString_escape_refuse_witness
#print axioms Sealean.C.String.sourceScanString_unterminated_witness
#print axioms Sealean.C.Literal.sourceLiteral_body_eq
#print axioms Sealean.C.Literal.sourceLiteral_totalCorrect
#print axioms Sealean.C.Literal.sourceLiteral_census
#print axioms Sealean.C.Literal.sourceLiteral_null_witness
#print axioms Sealean.C.Literal.sourceLiteral_true_witness
#print axioms Sealean.C.Literal.sourceLiteral_false_witness
#print axioms Sealean.C.Literal.sourceLiteral_refuse_witness
#print axioms Sealean.C.Lex.sourceRfcNumber_params
#print axioms Sealean.C.Lex.sourceRfcNumber_body_shape
#print axioms Sealean.C.Lex.sourceRfcNumber_body_eq
#print axioms Sealean.C.Lex.sourceRfcNumber_halts
#print axioms Sealean.C.Lex.sourceRfcNumber_totalCorrect
#print axioms Sealean.C.Lex.sourceScanToken_params
#print axioms Sealean.C.Lex.sourceScanToken_body_shape
#print axioms Sealean.C.Lex.sourceScanToken_body_eq
#print axioms Sealean.C.Lex.sourceScanToken_halts
#print axioms Sealean.C.Lex.sourceScanToken_totalCorrect
#print axioms Sealean.C.Lex.evalCond_logicalNot_eq
#print axioms Sealean.C.Lex.haltsTo_ite_logicalNot_swap
#print axioms Sealean.C.Lex.haltsTo_ite_congr_stmt
#print axioms Sealean.C.Lex.haltsTo_seq_skip
#print axioms Sealean.C.Lex.resume_finish
#print axioms Sealean.C.Lex.EvalEq_andThen_true_cmp
#print axioms Sealean.C.Lex.EvalEq_orElse_false_cmp
#print axioms Sealean.C.Lex.EvalEq_andRightChain_true_cmp
#print axioms Sealean.C.Lex.EvalEq_orRightChain_false_cmp
#print axioms Sealean.C.Lex.ofContract_exec_eq
#print axioms Sealean.C.Lex.stringKernel_exec_source
#print axioms Sealean.C.Lex.literalKernel_exec_source
#print axioms Sealean.C.Lex.numberKernel_exec_source
#print axioms Sealean.C.Lex.rfcNumberKernel_exec_source
#print axioms Sealean.C.Lex.scanTokenKernel_exec_source
#print axioms Sealean.C.Lex.sourceJsonLex_scanToken_agree
#print axioms Sealean.C.Lex.rfcNumber_malformed_witness
#print axioms Sealean.C.Lex.scanToken_invalid_string_witness
#print axioms Sealean.C.Lex.scanToken_end_of_input_witness
#print axioms Sealean.C.Lex.scanToken_tag_witness
#print axioms Sealean.C.Lex.sourceRfcNumber_body_census
#print axioms Sealean.C.Lex.sourceScanToken_boundary_census
#print axioms Sealean.C.Source.shipped_json_parse_c_correct
#print axioms Sealean.C.Source.shipped_json_parse_c_public_decode
#print axioms Sealean.C.Source.shipped_json_parse_c_reference_agreement
#print axioms Sealean.C.Source.shipped_json_parse_c_witness
#print axioms Sealean.C.Source.checkExpr_sound
#print axioms Sealean.C.Source.initTypingB_sound
#print axioms Sealean.C.Source.checkStmt_sound
#print axioms Sealean.C.Source.offsetofCheck_sound
#print axioms Sealean.C.Source.constEval_sound

/-! ## SQLite WAL checksum support (P1) -/

#print axioms Sealean.Sqlite.Wal.walChecksumBody_eq_prefix
#print axioms Sealean.Sqlite.Wal.walChecksumMutantBody_ne_prefix
#print axioms Sealean.Sqlite.Wal.walChecksumProg_lookup
#print axioms Sealean.Sqlite.Wal.walChecksumEmittedFunc_shape
#print axioms Sealean.Sqlite.Wal.walChecksumProgWithTail_eq
#print axioms Sealean.Sqlite.Wal.SRun.zero
#print axioms Sealean.Sqlite.Wal.SRun.step
#print axioms Sealean.Sqlite.Wal.SRun.ret
#print axioms Sealean.Sqlite.Wal.SRunN_append_gen
#print axioms Sealean.Sqlite.Wal.SRunN_append
#print axioms Sealean.Sqlite.Wal.bytesAlloc_cell_zero
#print axioms Sealean.Sqlite.Wal.retTail_retNone
#print axioms Sealean.Sqlite.Wal.retTail_seq_retNone
#print axioms Sealean.Sqlite.Wal.walChecksumAdmitted_null
#print axioms Sealean.Sqlite.Wal.walChecksumAdmitted_swap
#print axioms Sealean.Sqlite.Wal.walChecksumAdmitted_seed
#print axioms Sealean.Sqlite.Wal.walChecksumAdmitted_alias
#print axioms Sealean.Sqlite.Wal.walChecksumAdmitted_unrolled
#print axioms Sealean.Sqlite.Wal.extend_pair_little
#print axioms Sealean.Sqlite.Wal.extend_pair_big
#print axioms Sealean.Sqlite.Wal.u32_decode_bytes
#print axioms Sealean.Sqlite.Wal.load_u32_eq_leWord
#print axioms Sealean.Sqlite.Wal.castVal_u32_self
#print axioms Sealean.Sqlite.Wal.castVal_u32_mod
#print axioms Sealean.Sqlite.Wal.val_arith_band_u32
#print axioms Sealean.Sqlite.Wal.val_arith_add_u32
#print axioms Sealean.Sqlite.Wal.val_arith_shl_u32
#print axioms Sealean.Sqlite.Wal.val_arith_shr_u32
#print axioms Sealean.Sqlite.Wal.val_arith_shl_u32'
#print axioms Sealean.Sqlite.Wal.val_arith_shr_u32'
#print axioms Sealean.Sqlite.Wal.int_of_nat_lt_pow
#print axioms Sealean.Sqlite.Wal.natCast_ediv256
#print axioms Sealean.Sqlite.Wal.natCast_ediv16777216
#print axioms Sealean.Sqlite.Wal.walLandShiftMask
#print axioms Sealean.Sqlite.Wal.walBswapNat_eq_bytes
#print axioms Sealean.Sqlite.Wal.walExtract0
#print axioms Sealean.Sqlite.Wal.walExtract1
#print axioms Sealean.Sqlite.Wal.walExtract2
#print axioms Sealean.Sqlite.Wal.walExtract3
#print axioms Sealean.Sqlite.Wal.walBswapBytes_leWord
#print axioms Sealean.Sqlite.Wal.walBswapNat_leWord
#print axioms Sealean.Sqlite.Wal.walBswapInt
#print axioms Sealean.Sqlite.Wal.byteswap32_eval
#print axioms Sealean.Sqlite.Wal.evalCond_ptrCmp_lt
#print axioms Sealean.Sqlite.Wal.extend_take_step
#print axioms Sealean.Sqlite.Wal.byteAt_getD
#print axioms Sealean.Sqlite.Wal.walByteAt_getD
#print axioms Sealean.Sqlite.Wal.byteAt_lt_256
#print axioms Sealean.Sqlite.Wal.walByteAt_take
#print axioms Sealean.Sqlite.Wal.byteAt_drop_one
#print axioms Sealean.Sqlite.Wal.walByteAt_drop
#print axioms Sealean.Sqlite.Wal.byteAt_take8_drop
#print axioms Sealean.Sqlite.Wal.leWord_take8_drop
#print axioms Sealean.Sqlite.Wal.beWord_take8_drop
#print axioms Sealean.Sqlite.Wal.byteAt_drop4_take8_drop
#print axioms Sealean.Sqlite.Wal.leWord_drop4_take8_drop
#print axioms Sealean.Sqlite.Wal.beWord_drop4_take8_drop
#print axioms Sealean.Sqlite.Wal.leWord_lt
#print axioms Sealean.Sqlite.Wal.beWord_lt
#print axioms Sealean.Sqlite.Wal.walBswapNat_take8
#print axioms Sealean.Sqlite.Wal.walBswapNat_drop4
#print axioms Sealean.Sqlite.Wal.plainLoads
#print axioms Sealean.Sqlite.Wal.int_add_emod_mod
#print axioms Sealean.Sqlite.Wal.env_update_same
#print axioms Sealean.Sqlite.Wal.env_update_ne
#print axioms Sealean.Sqlite.Wal.plainEnvAfter_s1
#print axioms Sealean.Sqlite.Wal.plainEnvAfter_s2
#print axioms Sealean.Sqlite.Wal.plainEnvAfter_aData
#print axioms Sealean.Sqlite.Wal.plainEnvAfter_tmp
#print axioms Sealean.Sqlite.Wal.plainEnvAfter_other
#print axioms Sealean.Sqlite.Wal.ptrAdd_zero
#print axioms Sealean.Sqlite.Wal.ptrAdd_nat
#print axioms Sealean.Sqlite.Wal.pairLoad0Eval
#print axioms Sealean.Sqlite.Wal.pairLoad1Eval
#print axioms Sealean.Sqlite.Wal.pairIncEval
#print axioms Sealean.Sqlite.Wal.swapIncEval
#print axioms Sealean.Sqlite.Wal.evalExpr_s1_add
#print axioms Sealean.Sqlite.Wal.evalExpr_s2_add
#print axioms Sealean.Sqlite.Wal.bswapWordEval
#print axioms Sealean.Sqlite.Wal.plainStep
#print axioms Sealean.Sqlite.Wal.swapEnvAfter_s1
#print axioms Sealean.Sqlite.Wal.swapEnvAfter_s2
#print axioms Sealean.Sqlite.Wal.swapEnvAfter_aData
#print axioms Sealean.Sqlite.Wal.swapEnvAfter_other
#print axioms Sealean.Sqlite.Wal.swapStep
#print axioms Sealean.Sqlite.Wal.plainStep_pair_little
#print axioms Sealean.Sqlite.Wal.swapStep_pair_big
#print axioms Sealean.Sqlite.Wal.SRun.trans
#print axioms Sealean.Sqlite.Wal.SRun.stepAny
#print axioms Sealean.Sqlite.Wal.doWhileChain
#print axioms Sealean.Sqlite.Wal.extend_a_lt
#print axioms Sealean.Sqlite.Wal.extend_b_lt
#print axioms Sealean.Sqlite.Wal.extend_group
#print axioms Sealean.Sqlite.Wal.ite_zero_val
#print axioms Sealean.Sqlite.Wal.walLoopEnv_aData
#print axioms Sealean.Sqlite.Wal.walLoopEnv_s1
#print axioms Sealean.Sqlite.Wal.walLoopEnv_s2
#print axioms Sealean.Sqlite.Wal.walLoopEnv_tmp
#print axioms Sealean.Sqlite.Wal.walLoopEnv_other
#print axioms Sealean.Sqlite.Wal.walSwapEnv_aData
#print axioms Sealean.Sqlite.Wal.walSwapEnv_s1
#print axioms Sealean.Sqlite.Wal.walSwapEnv_s2
#print axioms Sealean.Sqlite.Wal.walSwapEnv_other
#print axioms Sealean.Sqlite.Wal.walUnrolledEnv_aData
#print axioms Sealean.Sqlite.Wal.walUnrolledEnv_s1
#print axioms Sealean.Sqlite.Wal.walUnrolledEnv_s2
#print axioms Sealean.Sqlite.Wal.walUnrolledEnv_other
#print axioms Sealean.Sqlite.Wal.natCast_mod_two_pow
#print axioms Sealean.Sqlite.Wal.natCast_add3
#print axioms Sealean.Sqlite.Wal.step_a_int
#print axioms Sealean.Sqlite.Wal.step_b_int
#print axioms Sealean.Sqlite.Wal.plainEnvAfter_walLoopEnv
#print axioms Sealean.Sqlite.Wal.swapEnvAfter_walSwapEnv
#print axioms Sealean.Sqlite.Wal.pairPrefixStep
#print axioms Sealean.Sqlite.Wal.plainStepAt
#print axioms Sealean.Sqlite.Wal.swapStepAt
#print axioms Sealean.Sqlite.Wal.walLoopEnv_aEnd
#print axioms Sealean.Sqlite.Wal.walSwapEnv_aEnd
#print axioms Sealean.Sqlite.Wal.walUnrolledEnv_aEnd
#print axioms Sealean.Sqlite.Wal.pairPrefixStepAt
#print axioms Sealean.Sqlite.Wal.unrolledRest_zero
#print axioms Sealean.Sqlite.Wal.unrolledRest_succ
#print axioms Sealean.Sqlite.Wal.unrolledRest_eight
#print axioms Sealean.Sqlite.Wal.unrolledRest_run
#print axioms Sealean.Sqlite.Wal.plainLoop_halts
#print axioms Sealean.Sqlite.Wal.swapLoop_halts
#print axioms Sealean.Sqlite.Wal.unrolledLoop_halts
#print axioms Sealean.Sqlite.Wal.extend_64_little
#print axioms Sealean.Sqlite.Wal.plainLoop_pair
#print axioms Sealean.Sqlite.Wal.swapLoop_pair
#print axioms Sealean.Sqlite.Wal.unrolledLoop_64

#print axioms Sealean.Sqlite.Wal.bindParams_walChecksum
#print axioms Sealean.Sqlite.Wal.truthy_ptr_null
#print axioms Sealean.Sqlite.Wal.truthy_ptr_live
#print axioms Sealean.Sqlite.Wal.truthy_int_zero
#print axioms Sealean.Sqlite.Wal.truthy_int_ne
#print axioms Sealean.Sqlite.Wal.castVal_u8_u32_ptr
#print axioms Sealean.Sqlite.Wal.evalCond_seedCond
#print axioms Sealean.Sqlite.Wal.evalCond_swapCond

#print axioms Sealean.Sqlite.Wal.walChecksumEmittedFunc_name
#print axioms Sealean.Sqlite.Wal.walChecksumProgWithTail_lookup
#print axioms Sealean.Sqlite.Wal.walCastPtrPtr
#print axioms Sealean.Sqlite.Wal.walEvalCastPtrPtr
#print axioms Sealean.Sqlite.Wal.walEvalVar
#print axioms Sealean.Sqlite.Wal.walDeclEnv_aData
#print axioms Sealean.Sqlite.Wal.walDeclEnv_aEnd
#print axioms Sealean.Sqlite.Wal.walDeclEnv_tmp
#print axioms Sealean.Sqlite.Wal.walDeclEnv_other
#print axioms Sealean.Sqlite.Wal.wal_inBounds
#print axioms Sealean.Sqlite.Wal.wal_writable
#print axioms Sealean.Sqlite.Wal.wal_canWrite_iff
#print axioms Sealean.Sqlite.Wal.wal_canWrite_mono
#print axioms Sealean.Sqlite.Wal.wal_canWrite_offset
#print axioms Sealean.Sqlite.Wal.wal_load_blocks
#print axioms Sealean.Sqlite.Wal.wal_store_u32
#print axioms Sealean.Sqlite.Wal.wal_load_stored
#print axioms Sealean.Sqlite.Wal.wal_load_stored_out
#print axioms Sealean.Sqlite.Wal.wal_byte_val
#print axioms Sealean.Sqlite.Wal.wal_dec_enc
#print axioms Sealean.Sqlite.Wal.wal_dec_enc_u32
#print axioms Sealean.Sqlite.Wal.wal_evalAddr_out0
#print axioms Sealean.Sqlite.Wal.wal_evalAddr_out1
#print axioms Sealean.Sqlite.Wal.wal_outFrame
#print axioms Sealean.Sqlite.Wal.walSeedCond_true
#print axioms Sealean.Sqlite.Wal.walSeedCond_false
#print axioms Sealean.Sqlite.Wal.walSeedIndex0
#print axioms Sealean.Sqlite.Wal.walSeedIndex1
#print axioms Sealean.Sqlite.Wal.walSeedRunTrue
#print axioms Sealean.Sqlite.Wal.walSeedRunFalse
#print axioms Sealean.Sqlite.Wal.walSeedEnvNull_s1
#print axioms Sealean.Sqlite.Wal.walSeedEnvNull_s2
#print axioms Sealean.Sqlite.Wal.walSeedEnvNull_other
#print axioms Sealean.Sqlite.Wal.walSeedEnvLive_s1
#print axioms Sealean.Sqlite.Wal.walSeedEnvLive_s2
#print axioms Sealean.Sqlite.Wal.walSeedEnvLive_other

#print axioms Sealean.Sqlite.Wal.encodeInt_u32
#print axioms Sealean.Sqlite.Wal.decodeBytes_byte4
#print axioms Sealean.Sqlite.Wal.decodeBytes_encodeInt_u32

#print axioms Sealean.Sqlite.Wal.evalExpr_addrOfIndex_var
#print axioms Sealean.Sqlite.Wal.wal_eval_aEnd
#print axioms Sealean.Sqlite.Wal.load_u32_bounds
#print axioms Sealean.Sqlite.Wal.walLoopEnv_zero
#print axioms Sealean.Sqlite.Wal.walSwapEnv_zero
#print axioms Sealean.Sqlite.Wal.castVal_int_self
#print axioms Sealean.Sqlite.Wal.val_arith_mod64
#print axioms Sealean.Sqlite.Wal.evalExpr_arith_mod64
#print axioms Sealean.Sqlite.Wal.evalCond_unrollCond
#print axioms Sealean.Sqlite.Wal.walSeedRunNull
#print axioms Sealean.Sqlite.Wal.walSeedRunLive
#print axioms Sealean.Sqlite.Wal.walSeedStageNull
#print axioms Sealean.Sqlite.Wal.walSeedStageLive
#print axioms Sealean.Sqlite.Wal.walDeclRun
#print axioms Sealean.Sqlite.Wal.walOrderRun
#print axioms Sealean.Sqlite.Wal.wal_outRun
#print axioms Sealean.Sqlite.Wal.walRetTailCompose
#print axioms Sealean.Sqlite.Wal.walSRun_trans
#print axioms Sealean.Sqlite.Wal.walBodyTail_eq
#print axioms Sealean.Sqlite.Wal.walChecksum_correct_of_tail
#print axioms Sealean.Sqlite.Wal.walChecksum_correct

/-! ## SQLite WAL decoder (P2) -/

#print axioms Sealean.Sqlite.Wal.walDecoderBody_eq_canon
#print axioms Sealean.Sqlite.Wal.walDecoderProg_lookup
#print axioms Sealean.Sqlite.Wal.walDecoderEmittedFunc_shape
#print axioms Sealean.Sqlite.Wal.bindParams_walDecoder
#print axioms Sealean.Sqlite.Wal.walDecoderAdmitted_witness
#print axioms Sealean.Sqlite.Wal.SResume_prog_irrel
#print axioms Sealean.Sqlite.Wal.SResumeRet_prog_irrel
#print axioms Sealean.Sqlite.Wal.SStep_prog_irrel
#print axioms Sealean.Sqlite.Wal.SStep_callFree_step
#print axioms Sealean.Sqlite.Wal.SRunN_prog_irrel
#print axioms Sealean.Sqlite.Wal.SRunN_split_last
#print axioms Sealean.Sqlite.Wal.SRunN_plug_step_retNone
#print axioms Sealean.Sqlite.Wal.sStep_call_retNone
#print axioms Sealean.Sqlite.Wal.walCopyBytes4
#print axioms Sealean.Sqlite.Wal.walCopyBlock_size
#print axioms Sealean.Sqlite.Wal.walCopyBlock_data
#print axioms Sealean.Sqlite.Wal.bswap32Word_leWord4
#print axioms Sealean.Sqlite.Wal.beWord_eq_take4
#print axioms Sealean.Sqlite.Wal.leWord_leBytes4
#print axioms Sealean.Sqlite.Wal.walLoadBytes_cells
#print axioms Sealean.Sqlite.Wal.walBytesEqual_of_cells
#print axioms Sealean.Sqlite.Wal.walBytesEqual_eq_false_of_ne
#print axioms Sealean.Sqlite.Wal.walEval_decay
#print axioms Sealean.Sqlite.Wal.walEval_addrOfField
#print axioms Sealean.Sqlite.Wal.walEval_fieldLoad
#print axioms Sealean.Sqlite.Wal.walEval_memcmp
#print axioms Sealean.Sqlite.Wal.walEval_addrOfIndex
#print axioms Sealean.Sqlite.Wal.walGet4byte_body_run
#print axioms Sealean.Sqlite.Wal.walGet4byte_call
#print axioms Sealean.Sqlite.Wal.walChecksumDecoder_call
#print axioms Sealean.Sqlite.Wal.walDec_cksumPair
#print axioms Sealean.Sqlite.Wal.walDec_declRun
#print axioms Sealean.Sqlite.Wal.walDec_saltRun_continue
#print axioms Sealean.Sqlite.Wal.walDec_saltRun_reject
#print axioms Sealean.Sqlite.Wal.walDec_pgnoRun
#print axioms Sealean.Sqlite.Wal.walDec_pgnoTest_zero
#print axioms Sealean.Sqlite.Wal.walDec_pgnoTest_nonzero
#print axioms Sealean.Sqlite.Wal.walDec_pageSizeTest_zero
#print axioms Sealean.Sqlite.Wal.walDec_pageSizeTest_nonzero
#print axioms Sealean.Sqlite.Wal.walDec_nativeRun
#print axioms Sealean.Sqlite.Wal.walDec_mismatchRunA
#print axioms Sealean.Sqlite.Wal.walDec_mismatchRunB
#print axioms Sealean.Sqlite.Wal.walDec_mismatchRunOk
#print axioms Sealean.Sqlite.Wal.walDec_acceptRun
#print axioms Sealean.Sqlite.Wal.walDecodeFrame_early_salt
#print axioms Sealean.Sqlite.Wal.walDecodeFrame_early_pageZero
#print axioms Sealean.Sqlite.Wal.walDecodeFrame_early_pageSizeZero
#print axioms Sealean.Sqlite.Wal.walDecodeFrame_mismatchA
#print axioms Sealean.Sqlite.Wal.walDecodeFrame_mismatchB
#print axioms Sealean.Sqlite.Wal.walDecodeFrame_accept
#print axioms Sealean.Sqlite.Wal.walDecoderFrame_one
#print axioms Sealean.Sqlite.Wal.walAllMaximal_of_halts
#print axioms Sealean.Sqlite.Wal.walDecodeFrame_correct
#print axioms Sealean.Sqlite.Wal.walDecodeFrame_witness_accept
#print axioms Sealean.Sqlite.Wal.walDecodeFrame_witness_acceptBig
#print axioms Sealean.Sqlite.Wal.walDecodeFrame_witness_earlySalt
#print axioms Sealean.Sqlite.Wal.walDecodeFrame_witness_pageZero
#print axioms Sealean.Sqlite.Wal.walDecodeFrame_witness_pageSizeZero
#print axioms Sealean.Sqlite.Wal.walDecodeFrame_witness_mismatchA
#print axioms Sealean.Sqlite.Wal.walDecodeFrame_witness_mismatchB
#print axioms Sealean.Sqlite.Wal.walWitnessMemFor_witness
#print axioms Sealean.Sqlite.Wal.walDecoderAdmitted_witnessFor
#print axioms Sealean.Sqlite.Wal.walDecoderAdmitted_witnessFrame
#print axioms Sealean.Sqlite.Wal.walDecoderAdmitted_witnessFrameBig
#print axioms Sealean.Sqlite.Wal.walDecoderAdmitted_witnessBadSalt
#print axioms Sealean.Sqlite.Wal.walDecoderAdmitted_witnessPageZero
#print axioms Sealean.Sqlite.Wal.walDecoderAdmitted_witnessNoPageSize
#print axioms Sealean.Sqlite.Wal.walDecoderAdmitted_witnessBadA
#print axioms Sealean.Sqlite.Wal.walDecoderAdmitted_witnessBadB
#print axioms Sealean.Sqlite.Wal.checksum_ext
#print axioms Sealean.Sqlite.Wal.storeArrayInits_oldMeta
#print axioms Sealean.Sqlite.Wal.zeroFillArray_oldMeta
#print axioms Sealean.Sqlite.Wal.declArrayExec_oldMeta
#print axioms Sealean.Sqlite.Wal.checksum_beq_eq_true
#print axioms Sealean.Sqlite.Wal.checksum_eq_of_beq
#print axioms Sealean.Sqlite.Wal.accepts_eq_acceptedBy_of_magic
#print axioms Sealean.Sqlite.Wal.guardsHold_eq_false_of_salt
#print axioms Sealean.Sqlite.Wal.guardsHold_eq_false_of_pageNo
#print axioms Sealean.Sqlite.Wal.guardsHold_eq_false_of_pageSize
#print axioms Sealean.Sqlite.Wal.guardsHold_eq_true_of_parts
#print axioms Sealean.Sqlite.Wal.acceptedBy_eq_true
#print axioms Sealean.Sqlite.Wal.acceptedBy_eq_false_of_guard
#print axioms Sealean.Sqlite.Wal.acceptedBy_eq_false_of_ne

/-! ## P3: the accepted-prefix scan -/

#print axioms Sealean.Sqlite.Wal.scan_nil
#print axioms Sealean.Sqlite.Wal.scan_cons_true
#print axioms Sealean.Sqlite.Wal.scan_cons_false
#print axioms Sealean.Sqlite.Wal.scan_frames_prefix
#print axioms Sealean.Sqlite.Wal.scan_take_frames
#print axioms Sealean.Sqlite.Wal.scan_stop
#print axioms Sealean.Sqlite.Wal.scan_append
#print axioms Sealean.Sqlite.Wal.scan_checksum_fold
#print axioms Sealean.Sqlite.Wal.scan_header_fold
#print axioms Sealean.Sqlite.Wal.scan_observe_accepted
#print axioms Sealean.Sqlite.Wal.pages_append
#print axioms Sealean.Sqlite.Wal.scan_pages_prefix
#print axioms Sealean.Sqlite.Wal.isCommitFrame_true_iff_dbSize
#print axioms Sealean.Sqlite.Wal.committedFrames_suffix_noncommit
#print axioms Sealean.Sqlite.Wal.committedFrames_last_commit
#print axioms Sealean.Sqlite.Wal.committedFrames_snoc_noncommit
#print axioms Sealean.Sqlite.Wal.committedFrames_snoc_commit
#print axioms Sealean.Sqlite.Wal.committed_pages_decomposition
#print axioms Sealean.Sqlite.Wal.acceptedBy_false_cases
#print axioms Sealean.Sqlite.Wal.scan_accept_row
#print axioms Sealean.Sqlite.Wal.scan_reject_row
#print axioms Sealean.Sqlite.Wal.scan_recovery_layout_witness
#print axioms Sealean.Sqlite.Wal.scan_multi_frame_late_reject_witness
#print axioms Sealean.Sqlite.Wal.committed_pages_of_last_commit

/-! ## Pillow JPEG geometry guard (P2) -/

#print axioms Sealean.Pillow.Jpeg.jpegPatched_typed_check
#print axioms Sealean.Pillow.Jpeg.jpegPatched_typed
#print axioms Sealean.Pillow.Jpeg.jpegPatched_body_eq
#print axioms Sealean.Pillow.Jpeg.jpegPatched_lookup
#print axioms Sealean.Pillow.Jpeg.jpegVulnerable_typed_check
#print axioms Sealean.Pillow.Jpeg.jpegVulnerable_typed
#print axioms Sealean.Pillow.Jpeg.jpegVulnerable_body_eq
#print axioms Sealean.Pillow.Jpeg.jpegVulnerable_no_guard
#print axioms Sealean.Pillow.Jpeg.jpegTyped_not_check
#print axioms Sealean.Pillow.Jpeg.jpegPatched_mutation_sensitive
#print axioms Sealean.Pillow.Jpeg.jpegVulnerable_mutation_sensitive
#print axioms Sealean.Pillow.Jpeg.jpegStructRegistry
#print axioms Sealean.Pillow.Jpeg.jpegDestroyCall_typed
#print axioms Sealean.Pillow.Jpeg.jpegGuardCond_eval
#print axioms Sealean.Pillow.Jpeg.jpegErrorValue_signed
#print axioms Sealean.Pillow.Jpeg.jpegPatched_guard_fires_returns_error
#print axioms Sealean.Pillow.Jpeg.sof3_patched_returns_error
#print axioms Sealean.Pillow.Jpeg.jpegPatched_guard_passes_reaches_read
#print axioms Sealean.Pillow.Jpeg.pass_patched_reaches_read
#print axioms Sealean.Pillow.Jpeg.sof3_vulnerable_overrun

/-! ## Safety laws -/

#guard Contracts.writeAdmitted 1 4 == true
#guard Contracts.writeAdmitted 1200 600 == false
#guard Contracts.sizeTMulChecked 1200 1 == some 1200
#guard Contracts.byteLength 8 600 == 600

#print axioms Contracts.WriteExtent.frame
#print axioms Contracts.guardedWrite_admits
#print axioms Contracts.guardedWrite_refuses
#print axioms Contracts.guardedWrite_refuses_not_ok
#print axioms Contracts.guardedWrite_within
#print axioms Contracts.exactExtent_capacity
#print axioms Contracts.range_succ_same
#print axioms Contracts.writes_within_capacity
#print axioms Contracts.writes_within_capacity_witness
#print axioms Contracts.agreesOutside_union
#print axioms Contracts.copyBytes_frame
#print axioms Contracts.copyBytes_within_capacity
#print axioms Contracts.Framed.preserved
#print axioms Contracts.Framed.mono
#print axioms Contracts.framed_and
#print axioms Contracts.framed_and_witness
#print axioms Contracts.frame_cells_preserved
#print axioms Contracts.byteLength_le_iff
#print axioms Contracts.mul_le_of_le_div
#print axioms Contracts.u64_mul_le_of_le_div
#print axioms Contracts.sizeT_mul_toNat
#print axioms Contracts.sizeTMulChecked_sound
#print axioms Contracts.alloc_extent_le
#print axioms Contracts.satisfiesTotal_faultFree
#print axioms Contracts.verified_safety
#print axioms Contracts.stage1Compose_safety
#print axioms Sealean.Pillow.Jpeg.scanline_guard_admits
#print axioms Sealean.Pillow.Jpeg.scanline_guarded_no_write_outside
#print axioms Sealean.Pillow.Jpeg.scanline_pass_witness
#print axioms Sealean.Pillow.Jpeg.sof3_scanline_rejected
#print axioms Contracts.externExec_memcpy_frame
#print axioms Contracts.memcpy_within_capacity
#print axioms Contracts.memcpy_guarded_no_write_outside
#print axioms Contracts.safety_store_within
#print axioms Contracts.copyBytes_frame_witness
#print axioms Contracts.memcpy_example
#print axioms Contracts.safety_guard_rejects
#print axioms Contracts.safety_guard_rejects_no_ok
#print axioms Contracts.sizeT_overflow_rejected

/-! ## Btree safety -/

#guard Sealean.Sqlite.Btree.maxLeafOf 512 == 477
#guard Sealean.Sqlite.Btree.minLeafOf 512 == 39
#guard Sealean.Sqlite.Btree.maxLocalOf 512 == 102
#guard Sealean.Sqlite.Btree.minLocalOf 512 == 39

#print axioms Sealean.Sqlite.Btree.decode_cells_fit
#print axioms Sealean.Sqlite.Btree.decode_nCell_le_mxCell
#print axioms Sealean.Sqlite.Btree.decode_extents_fit
#print axioms Sealean.Sqlite.Btree.admissionSafe
#print axioms Sealean.Sqlite.Btree.decode_readSafe
#print axioms Sealean.Sqlite.Btree.decodeSafetyClaim
#print axioms Sealean.Sqlite.Btree.decodeSafetyClaim_goodPage
#print axioms Sealean.Sqlite.Btree.getVarint_page8100_page8001
#print axioms Sealean.Sqlite.Btree.page8100_oversize
#print axioms Sealean.Sqlite.Btree.page8001_admitted
#print axioms Sealean.Sqlite.Btree.floorPage_admitted
#print axioms Sealean.Sqlite.Btree.nineBytePage_admitted
#print axioms Sealean.Sqlite.Btree.pagerLookahead_rejected
#print axioms Sealean.Sqlite.Btree.lookaheadPage_rejected
#print axioms Sealean.Sqlite.Btree.interiorCell_nSize_ge_five
#print axioms Sealean.Sqlite.Btree.interiorPage_admitted

/-! ## Source-pinned pack kernel -/

#print axioms Sealean.C.Source.cPackProgram_check
#print axioms Sealean.C.Source.cPackProgram_typed
#print axioms Sealean.C.Source.cPack_satisfies
#print axioms Sealean.C.Source.cPack_result
#print axioms Sealean.C.Source.sRunN_append
#print axioms Sealean.C.Source.plugK
#print axioms Sealean.C.Source.SResume_not_ret
#print axioms Sealean.C.Source.SResume_plug_step
#print axioms Sealean.C.Source.SResumeRet_plug_step
#print axioms Sealean.C.Source.SStep_plug_step
#print axioms Sealean.C.Source.SRunN_plug_step
#print axioms Sealean.C.Source.sStep_seq
#print axioms Sealean.C.Source.sStep_block
#print axioms Sealean.C.Source.sStep_ite_true
#print axioms Sealean.C.Source.sStep_ite_false
#print axioms Sealean.C.Source.sStep_decl_seq
#print axioms Sealean.C.Source.sStep_assignLocal_seq
#print axioms Sealean.C.Source.sStep_assignHeap_seq
#print axioms Sealean.C.Source.sStep_retSome_stop
#print axioms Sealean.C.Source.sStep_loop_true
#print axioms Sealean.C.Source.sStep_loop_false
#print axioms Sealean.C.Source.sRunN_loop_iterations_from
#print axioms Sealean.C.Source.sRunN_loop_counted
#print axioms Sealean.C.Source.sRunN_loop_exit

end Sealean.Checks
