/-
Coverage of the included C source subset for the shared compiler differential
harness: the corpus row vocabulary, a total coverage map over every included
source-syntax constructor and every `Fault` constructor, and the closed list of
excluded C forms with the obligation each extension would have to discharge.
-/
import Sealean.C.Source.Syntax
import Sealean.Core.Basic

set_option maxRecDepth 4000

namespace Compare

open Sealean Sealean.C.Source

/-- The 31 shared-corpus row ids, in manifest order. -/
def allCorpusRowIds : List String :=
  [ "ret-add", "mem-store", "arith-ops", "arith-shift", "cmp-ops",
    "logic-ops", "cond-expr", "un-ops", "cast-expr", "hex-expr",
    "long-arith", "addr-index", "array-partial", "stmt-if", "stmt-loop",
    "stmt-skip", "call-helper", "call-memcpy", "struct-tag-param",
    "expr-sizeof", "fault-undefined-value", "fault-ptr-cmp",
    "fault-uninit-read", "fault-null-deref", "fault-readonly",
    "fault-divzero", "fault-signedoverflow", "fault-invalidshift",
    "fault-misaligned", "fault-oob", "fault-felloff" ]

/-- One syntax or fault constructor's disposition: the constructor spelling,
the corpus rows that exercise it, and an extension obligation when no shared
corpus row reaches it. -/
structure CoverageEntry where
  form : String
  rows : List String
  obligation : String
deriving Repr, DecidableEq, BEq

/-- A coverage entry is valid when it is either covered by at least one corpus
row (with no obligation) or uncovered with a concrete obligation (and no rows),
and every row it names belongs to the corpus vocabulary. -/
def CoverageEntry.Valid (e : CoverageEntry) (rowIds : List String) : Bool :=
  (!e.rows.isEmpty && e.obligation == "-" &&
    e.rows.all (fun row => rowIds.contains row)) ||
  (e.rows.isEmpty && !e.obligation.isEmpty && e.obligation != "-")

private def covered (form : String) (rows : List String) : CoverageEntry :=
  ⟨form, rows, "-"⟩

private def uncovered (form : String) (obligation : String) : CoverageEntry :=
  ⟨form, [], obligation⟩

/-! ## Fault names and coverage -/

/-- Constructor spellings for `Fault` observations. -/
def faultName : Fault → String
  | .undefinedValue => "Fault.undefinedValue"
  | .invalidPointer => "Fault.invalidPointer"
  | .outOfBounds => "Fault.outOfBounds"
  | .misaligned => "Fault.misaligned"
  | .uninitializedRead => "Fault.uninitializedRead"
  | .readOnly => "Fault.readOnly"
  | .divisionByZero => "Fault.divisionByZero"
  | .signedOverflow => "Fault.signedOverflow"
  | .invalidShift => "Fault.invalidShift"
  | .invalidCast => "Fault.invalidCast"
  | .unboundVariable => "Fault.unboundVariable"
  | .fellOffEnd => "Fault.fellOffEnd"
  | .breakOutsideLoop => "Fault.breakOutsideLoop"
  | .continueOutsideLoop => "Fault.continueOutsideLoop"
  | .addressOfLocal => "Fault.addressOfLocal"
  | .badChunk => "Fault.badChunk"

/-- Every `Fault` constructor, in declaration order. -/
def allFaults : List Fault :=
  [ .undefinedValue, .invalidPointer, .outOfBounds, .misaligned,
    .uninitializedRead, .readOnly, .divisionByZero, .signedOverflow,
    .invalidShift, .invalidCast, .unboundVariable, .fellOffEnd,
    .breakOutsideLoop, .continueOutsideLoop, .addressOfLocal, .badChunk ]

theorem allFaults_complete : ∀ f : Fault, f ∈ allFaults := by
  intro f; cases f <;> simp [allFaults]

theorem allFaults_length : allFaults.length = 16 := by decide

theorem faultNames_nodup : (allFaults.map faultName).Nodup := by decide

/-- Fault coverage: the ten faults reachable from well-typed included C source
link the corpus rows that trigger them; the six unreachable faults record the
equivalent-exposure check and the extension obligation. -/
def faultCoverage : Fault → CoverageEntry
  | .undefinedValue =>
    covered "Fault.undefinedValue" ["fault-undefined-value", "fault-ptr-cmp"]
  | .invalidPointer =>
    covered "Fault.invalidPointer" ["fault-null-deref"]
  | .outOfBounds =>
    covered "Fault.outOfBounds" ["fault-oob"]
  | .misaligned =>
    covered "Fault.misaligned" ["fault-misaligned"]
  | .uninitializedRead =>
    covered "Fault.uninitializedRead" ["fault-uninit-read"]
  | .readOnly =>
    covered "Fault.readOnly" ["fault-readonly"]
  | .divisionByZero =>
    covered "Fault.divisionByZero" ["fault-divzero"]
  | .signedOverflow =>
    covered "Fault.signedOverflow" ["fault-signedoverflow"]
  | .invalidShift =>
    covered "Fault.invalidShift" ["fault-invalidshift"]
  | .invalidCast =>
    uncovered "Fault.invalidCast"
      ("equivalent-exposure check: every castVal and Val.cast caller and every Castable rule supports only integral-to-integral, identical or object-pointer and syntactic null-pointer-constant casts, so no included form builds a nonzero integer-to-pointer conversion; extension: support a checked nonzero integer-to-pointer conversion rule with a compiler observation mapping and a corpus row")
  | .unboundVariable =>
    uncovered "Fault.unboundVariable"
      ("equivalent-exposure check: checkProgram requires visible locals and defined callees and candidateProgram pins the entry signature, so no included source path leaves a name unbound; extension: support an unresolved-call or partial-bind form and a corpus row")
  | .fellOffEnd =>
    covered "Fault.fellOffEnd" ["fault-felloff"]
  | .breakOutsideLoop =>
    uncovered "Fault.breakOutsideLoop"
      ("equivalent-exposure check: SStmt has no break constructor, the adapter refuses CabsSbreak and no forLoop or doWhile lowering encodes an early exit; extension: add a break statement constructor, adapter lowering, typing and execution rules and corpus rows")
  | .continueOutsideLoop =>
    uncovered "Fault.continueOutsideLoop"
      ("equivalent-exposure check: SStmt has no continue constructor, the adapter refuses CabsScontinue and no forLoop or doWhile lowering encodes an early exit; extension: add a continue statement constructor, adapter lowering, typing and execution rules and corpus rows")
  | .addressOfLocal =>
    uncovered "Fault.addressOfLocal"
      ("equivalent-exposure check: evalAddr var faults only when a scalar local is addressed, the adapter never emits declCell and addrOfIndex addresses array blocks rather than scalar locals; extension: support a scalar address-of lowering such as declCell promotion with a corpus row")
  | .badChunk =>
    uncovered "Fault.badChunk"
      ("equivalent-exposure check: void pointer indexing is typed by checkExpr but rejected by gcc and clang so it is not a shared compilable row, and aggregate loads and stores are refused by typing; extension: support a shared-compilable chunkless access with a source and compiler observation mapping and a corpus row")

theorem faultCoverage_valid (f : Fault) :
    (faultCoverage f).Valid allCorpusRowIds = true := by cases f <;> decide

/-! ## Type and operator coverage -/

/-- Coverage of the included C type constructors. -/
def styCoverage : STy → CoverageEntry
  | .void => covered "STy.void" ["cast-expr"]
  | .u8 => covered "STy.u8" ["cast-expr"]
  | .u32 => covered "STy.u32" ["ret-add"]
  | .u64 => covered "STy.u64" ["cast-expr"]
  | .int => covered "STy.int" ["fault-signedoverflow"]
  | .long => covered "STy.long" ["long-arith"]
  | .ptr _ => covered "STy.ptr" ["ret-add"]
  | .array _ _ => covered "STy.array" ["addr-index", "array-partial"]
  | .struct _ _ _ => covered "STy.struct" ["struct-tag-param"]

theorem styCoverage_valid (t : STy) :
    (styCoverage t).Valid allCorpusRowIds = true := by cases t <;> rfl

/-- Coverage of the included unary operators. -/
def sUnOpCoverage : SUnOp → CoverageEntry
  | .not => covered "SUnOp.not" ["un-ops"]
  | .neg => covered "SUnOp.neg" ["un-ops"]

theorem sUnOpCoverage_valid (u : SUnOp) :
    (sUnOpCoverage u).Valid allCorpusRowIds = true := by cases u <;> decide

/-- Coverage of the included arithmetic operators. -/
def sArithOpCoverage : SArithOp → CoverageEntry
  | .add => covered "SArithOp.add" ["arith-ops"]
  | .sub => covered "SArithOp.sub" ["arith-ops"]
  | .mul => covered "SArithOp.mul" ["arith-ops"]
  | .div => covered "SArithOp.div" ["arith-ops"]
  | .mod => covered "SArithOp.mod" ["arith-ops"]
  | .band => covered "SArithOp.band" ["arith-ops"]
  | .bor => covered "SArithOp.bor" ["arith-ops"]
  | .bxor => covered "SArithOp.bxor" ["arith-ops"]

theorem sArithOpCoverage_valid (o : SArithOp) :
    (sArithOpCoverage o).Valid allCorpusRowIds = true := by cases o <;> decide

/-- Coverage of the included shift operators. -/
def sShiftOpCoverage : SShiftOp → CoverageEntry
  | .shl => covered "SShiftOp.shl" ["arith-shift"]
  | .shr => covered "SShiftOp.shr" ["arith-shift", "hex-expr"]

theorem sShiftOpCoverage_valid (o : SShiftOp) :
    (sShiftOpCoverage o).Valid allCorpusRowIds = true := by cases o <;> decide

/-- Coverage of the included comparison operators. -/
def sCmpOpCoverage : SCmpOp → CoverageEntry
  | .eq => covered "SCmpOp.eq" ["cmp-ops"]
  | .ne => covered "SCmpOp.ne" ["cmp-ops"]
  | .lt => covered "SCmpOp.lt" ["cmp-ops"]
  | .le => covered "SCmpOp.le" ["cmp-ops"]
  | .gt => covered "SCmpOp.gt" ["cmp-ops"]
  | .ge => covered "SCmpOp.ge" ["cmp-ops"]

theorem sCmpOpCoverage_valid (o : SCmpOp) :
    (sCmpOpCoverage o).Valid allCorpusRowIds = true := by cases o <;> decide

/-! ## Expression, lvalue and statement coverage -/

private def fieldAccessObligation : String :=
  "shared layout-registry or prelude convention so gcc and clang see the complete struct definition while the adapter consumes the registry (the adapter refuses TSpec_struct field definitions and compilers need complete types), plus a corpus row"

/-- Coverage of the included source expressions. -/
def sExprCoverage : SExpr → CoverageEntry
  | .num _ _ => covered "SExpr.num" ["ret-add"]
  | .hexNum _ _ => covered "SExpr.hexNum" ["hex-expr"]
  | .var _ _ => covered "SExpr.var" ["ret-add"]
  | .index _ _ _ => covered "SExpr.index" ["ret-add", "mem-store"]
  | .un _ _ _ => covered "SExpr.un" ["un-ops"]
  | .arith _ _ _ _ => covered "SExpr.arith" ["arith-ops"]
  | .cmp _ _ _ => covered "SExpr.cmp" ["cmp-ops"]
  | .ptrCmp _ _ _ => covered "SExpr.ptrCmp" ["fault-ptr-cmp"]
  | .land _ _ => covered "SExpr.land" ["logic-ops"]
  | .lor _ _ => covered "SExpr.lor" ["logic-ops"]
  | .cond _ _ _ _ => covered "SExpr.cond" ["cond-expr"]
  | .shift _ _ _ _ => covered "SExpr.shift" ["arith-shift"]
  | .cast _ _ => covered "SExpr.cast" ["cast-expr", "fault-null-deref"]
  | .addrOfIndex _ _ _ => covered "SExpr.addrOfIndex" ["addr-index"]
  | .fieldLoad _ _ _ _ => uncovered "SExpr.fieldLoad" fieldAccessObligation
  | .addrOfField _ _ _ _ => uncovered "SExpr.addrOfField" fieldAccessObligation
  | .decay _ _ _ _ => uncovered "SExpr.decay" fieldAccessObligation
  | .memcmp _ _ _ =>
    uncovered "SExpr.memcmp"
      ("adapter lowering and shared prototype handling for the library byte comparison with a corpus row; the adapter never emits memcmp")
  | .bswap32 _ =>
    uncovered "SExpr.bswap32"
      ("adapter lowering and shared builtin handling for __builtin_bswap32 with a corpus row; the adapter never emits bswap32")
  | .sizeofType _ => covered "SExpr.sizeofType" ["expr-sizeof"]
  | .sizeofExpr _ => covered "SExpr.sizeofExpr" ["expr-sizeof"]
  | .alignofType _ => covered "SExpr.alignofType" ["expr-sizeof"]
  | .offsetofField _ _ _ => uncovered "SExpr.offsetofField" fieldAccessObligation
  | .undef _ => covered "SExpr.undef" ["fault-undefined-value"]

theorem sExprCoverage_valid (e : SExpr) :
    (sExprCoverage e).Valid allCorpusRowIds = true := by cases e <;> rfl

/-- Coverage of the included assignment targets. -/
def sLValueCoverage : SLValue → CoverageEntry
  | .var _ _ => covered "SLValue.var" ["stmt-if", "stmt-loop"]
  | .index _ _ _ => covered "SLValue.index" ["mem-store"]

theorem sLValueCoverage_valid (l : SLValue) :
    (sLValueCoverage l).Valid allCorpusRowIds = true := by cases l <;> rfl

/-- Coverage of the included source statements. -/
def sStmtCoverage : SStmt → CoverageEntry
  | .skip => covered "SStmt.skip" ["stmt-skip"]
  | .seq _ _ => covered "SStmt.seq" ["stmt-loop", "stmt-skip"]
  | .decl _ _ _ => covered "SStmt.decl" ["stmt-if", "struct-tag-param"]
  | .declCell _ _ =>
    uncovered "SStmt.declCell"
      ("adapter lowering for scalar address-of promotion to a heap cell with a corpus row; the adapter never emits declCell")
  | .declArray _ _ _ _ =>
    covered "SStmt.declArray" ["addr-index", "array-partial", "fault-uninit-read"]
  | .block _ => covered "SStmt.block" ["stmt-if"]
  | .assign _ _ => covered "SStmt.assign" ["mem-store", "stmt-if", "stmt-loop"]
  | .ite _ _ _ => covered "SStmt.ite" ["stmt-if"]
  | .loop _ _ => covered "SStmt.loop" ["stmt-loop"]
  | .ret _ => covered "SStmt.ret" ["ret-add"]
  | .call _ _ _ => covered "SStmt.call" ["call-helper"]
  | .externCall _ _ _ => covered "SStmt.externCall" ["call-memcpy"]

theorem sStmtCoverage_valid (s : SStmt) :
    (sStmtCoverage s).Valid allCorpusRowIds = true := by cases s <;> rfl

/-! ## Excluded C forms -/

/-- The C forms the included source subset refuses: the 29 forms named by the
included-subset boundary page and the storage-class refusals enforced by the
frontend adapter. -/
inductive ExcludedForm where
  | breakLoop | continueLoop | switchStmt | gotoStmt | stringExpr
  | designatorInit | nestedInit | arrayParameter | structDefinition
  | fileScopeObject | dotMemberAccess | pointerDepthTwo | atomicQualifier
  | preIncrement | preDecrement | postIncrementExcludedContext
  | postDecrement | forClauseForm | callExprPosition | declNotDirectCompound
  | preprocessorDirective | storageClass | unknownStructTag
  | byValueStructObject | nonIntegralArrayElement | excessInitializer
  | indirectCall | prototypeCallee | attributes
deriving Repr, DecidableEq, BEq, Inhabited

/-- The documented form name. -/
def excludedFormName : ExcludedForm → String
  | .breakLoop => "breakLoop"
  | .continueLoop => "continueLoop"
  | .switchStmt => "switchStmt"
  | .gotoStmt => "gotoStmt"
  | .stringExpr => "stringExpr"
  | .designatorInit => "designatorInit"
  | .nestedInit => "nestedInit"
  | .arrayParameter => "arrayParameter"
  | .structDefinition => "structDefinition"
  | .fileScopeObject => "fileScopeObject"
  | .dotMemberAccess => "dotMemberAccess"
  | .pointerDepthTwo => "pointerDepthTwo"
  | .atomicQualifier => "atomicQualifier"
  | .preIncrement => "preIncrement"
  | .preDecrement => "preDecrement"
  | .postIncrementExcludedContext => "postIncrementExcludedContext"
  | .postDecrement => "postDecrement"
  | .forClauseForm => "forClauseForm"
  | .callExprPosition => "callExprPosition"
  | .declNotDirectCompound => "declNotDirectCompound"
  | .preprocessorDirective => "preprocessorDirective"
  | .storageClass => "storageClass"
  | .unknownStructTag => "unknownStructTag"
  | .byValueStructObject => "byValueStructObject"
  | .nonIntegralArrayElement => "nonIntegralArrayElement"
  | .excessInitializer => "excessInitializer"
  | .indirectCall => "indirectCall"
  | .prototypeCallee => "prototypeCallee"
  | .attributes => "attributes"

/-- The exact frontend refusal construct spelling for the form, including the
parameterized `#<word>` preprocessor-directive spelling and `SC_<class>`
storage-class spelling. Distinct C forms can share one spelling because the
refusal vocabulary is coarser. -/
def excludedFormConstruct : ExcludedForm → String
  | .breakLoop => "CabsSbreak"
  | .continueLoop => "CabsScontinue"
  | .switchStmt => "CabsSswitch"
  | .gotoStmt => "CabsSgoto"
  | .stringExpr => "CabsEstring"
  | .designatorInit => "Init_list"
  | .nestedInit => "Init_list"
  | .arrayParameter => "DDecl_array"
  | .structDefinition => "TSpec_struct"
  | .fileScopeObject => "Declaration_base"
  | .dotMemberAccess => "CabsEmemberof"
  | .pointerDepthTwo => "PDecl"
  | .atomicQualifier => "Q_Atomic"
  | .preIncrement => "CabsEpreincr"
  | .preDecrement => "CabsEpredecr"
  | .postIncrementExcludedContext => "CabsEpostincr"
  | .postDecrement => "CabsEpostdecr"
  | .forClauseForm => "CabsSfor"
  | .callExprPosition => "CabsEcall"
  | .declNotDirectCompound => "CabsSdecl"
  | .preprocessorDirective => "#<word>"
  | .storageClass => "SC_<class>"
  | .unknownStructTag => "TSpec_struct"
  | .byValueStructObject => "Declaration_base"
  | .nonIntegralArrayElement => "Init_list"
  | .excessInitializer => "Init_list"
  | .indirectCall => "CabsEcall"
  | .prototypeCallee => "CabsEcall"
  | .attributes => "Attrs"

/-- The extension obligation: the source, typing, execution, adapter and
compiler-observation work and corpus row that would support and cover the form. -/
def excludedFormObligation : ExcludedForm → String
  | .breakLoop =>
    "support break as an SStmt constructor with loop-exit lowering, typing and execution rules, adapter lowering of CabsSbreak, and a corpus row"
  | .continueLoop =>
    "support continue as an SStmt constructor with loop-continue lowering, typing and execution rules, adapter lowering of CabsScontinue, and a corpus row"
  | .switchStmt =>
    "support switch with case labels and fallthrough semantics, statement constructor, typing and execution rules, adapter lowering of CabsSswitch, and corpus rows"
  | .gotoStmt =>
    "support goto and label statements with control-flow typing and execution rules, adapter lowering of CabsSgoto, and corpus rows"
  | .stringExpr =>
    "support string-typed source expressions and general expression-position string lowering beyond call arguments, with typing and execution rules, adapter lowering of CabsEstring, and a corpus row"
  | .designatorInit =>
    "support designator initializers in declArray, with adapter lowering of Init_list designators, typing and designated-store execution, and a corpus row"
  | .nestedInit =>
    "support nested aggregate initializers, with adapter lowering of Init_list nested lists, aggregate typing and execution rules, and a corpus row"
  | .arrayParameter =>
    "support array parameter declarators with pointer-parameter lowering in the adapter, source typing and execution support, and a corpus row"
  | .structDefinition =>
    "support named and anonymous struct definitions with a shared layout definition visible to both the adapter and the compilers, struct typing and field execution rules, and corpus rows"
  | .fileScopeObject =>
    "support file-scope objects with static storage typing and execution, adapter lowering of Declaration_base, and a corpus row"
  | .dotMemberAccess =>
    "support dot member access with adapter lowering of CabsEmemberof to the field forms and a corpus row"
  | .pointerDepthTwo =>
    "support pointer depth two or more with source type, typing and execution support, adapter lowering of PDecl, and corpus rows"
  | .atomicQualifier =>
    "model atomic qualifiers and operations (Q_Atomic qualifier and TSpec_Atomic type specifier spellings) with source typing and execution rules, adapter lowering of Q_Atomic or TSpec_Atomic, and a corpus row"
  | .preIncrement =>
    "support pre-increment with value and statement lowering, source typing and execution rules, adapter lowering of CabsEpreincr, and a corpus row"
  | .preDecrement =>
    "support pre-decrement with value and statement lowering, source typing and execution rules, adapter lowering of CabsEpredecr, and a corpus row"
  | .postIncrementExcludedContext =>
    "support post-increment in excluded contexts (loop condition, short-circuit right operand, conditional arm, sizeof operand, nested lvalue, static assertion condition and array size) with evaluation-order semantics, adapter lowering of CabsEpostincr, and corpus rows"
  | .postDecrement =>
    "support value-position and for-clause post-decrement with evaluation-order semantics, source typing and execution rules, adapter lowering of CabsEpostdecr, and corpus rows"
  | .forClauseForm =>
    "support general for-clause initializers, conditions and updates including compound assignments and declarations with exact lowering, adapter support for CabsSfor clause forms, and corpus rows"
  | .callExprPosition =>
    "support call expressions in arbitrary expression positions (including nested call arguments) with source typing and execution rules, adapter lowering of CabsEcall, and corpus rows"
  | .declNotDirectCompound =>
    "support declarations in non-compound nested statement positions with scoping and typing rules, adapter lowering of CabsSdecl, and a corpus row"
  | .preprocessorDirective =>
    "support preprocessing directives other than inert #pragma and line markers (macro expansion, #include resolution, conditional compilation, continuation splicing and the standard directive set) in a preprocessing or lexer stage with source typing and compiler parity, and corpus rows"
  | .storageClass =>
    "support storage-class specifiers in block declarations, function definitions beyond static/extern, and typedefs beyond typedef (SC_typedef, SC_extern, SC_static, SC_Thread_local, SC_auto, SC_register) with storage-duration and linkage typing and execution, adapter lowering, and corpus rows"
  | .unknownStructTag =>
    "resolve struct tag references beyond the shipped layout registry with a shared size, alignment and accessed-field registry or source-visible layout definition agreeing with the compilers, covering unknown tags and registry layout inconsistencies, and a corpus row"
  | .byValueStructObject =>
    "support by-value struct object declarations with layout and copy typing and execution rules, adapter lowering of Declaration_base, and a corpus row"
  | .nonIntegralArrayElement =>
    "support non-integral array element types in declArray initializers with aggregate typing and execution rules, adapter lowering of Init_list, and corpus rows"
  | .excessInitializer =>
    "support or diagnose excess array initializers with a source/compiler admission decision, typing and execution rules, adapter lowering of Init_list, and a corpus row"
  | .indirectCall =>
    "support non-identifier (function-pointer or field) callees with function-pointer typing and execution rules, adapter lowering of CabsEcall, and corpus rows"
  | .prototypeCallee =>
    "support prototype-only (declared without definition) callees through signature resolution and the extern route with adapter lowering of CabsEcall and a corpus row; an undefined callee remains a type error"
  | .attributes =>
    "support non-empty attributes on calls, declarations, declarators, parameters and type names (or a documented shared elision convention) with source typing and execution rules, adapter lowering of Attrs, and corpus rows"

/-- Every excluded form, in constructor order. -/
def excludedForms : List ExcludedForm :=
  [ .breakLoop, .continueLoop, .switchStmt, .gotoStmt, .stringExpr,
    .designatorInit, .nestedInit, .arrayParameter, .structDefinition,
    .fileScopeObject, .dotMemberAccess, .pointerDepthTwo, .atomicQualifier,
    .preIncrement, .preDecrement, .postIncrementExcludedContext,
    .postDecrement, .forClauseForm, .callExprPosition, .declNotDirectCompound,
    .preprocessorDirective, .storageClass, .unknownStructTag,
    .byValueStructObject, .nonIntegralArrayElement, .excessInitializer,
    .indirectCall, .prototypeCallee, .attributes ]

theorem excludedForms_complete : ∀ f : ExcludedForm, f ∈ excludedForms := by
  intro f; cases f <;> simp [excludedForms]

theorem excludedFormNames_nodup : (excludedForms.map excludedFormName).Nodup := by
  decide

theorem excludedFormConstructs_nonempty :
    excludedForms.all (fun f => !(excludedFormConstruct f).isEmpty) = true := by
  decide

theorem excludedFormObligations_nonempty :
    excludedForms.all (fun f => !(excludedFormObligation f).isEmpty) = true := by
  decide

/-! ## Corpus row vocabulary and coverage row-link completeness -/

private def allStySamples : List STy :=
  [.void, .u8, .u32, .u64, .int, .long, .ptr .u32, .array .u8 0, .struct "" 0 0]

private def allUnOpSamples : List SUnOp := [.not, .neg]

private def allArithOpSamples : List SArithOp :=
  [.add, .sub, .mul, .div, .mod, .band, .bor, .bxor]

private def allShiftOpSamples : List SShiftOp := [.shl, .shr]

private def allCmpOpSamples : List SCmpOp := [.eq, .ne, .lt, .le, .gt, .ge]

private def allExprSamples : List SExpr :=
  [ .num 0 .u32,
    .hexNum 0 .u32,
    .var "" .u32,
    .index (.var "" (.ptr .u32)) (.num 0 .u32) .u32,
    .un .not (.num 0 .u32) .u32,
    .arith .add (.num 0 .u32) (.num 0 .u32) .u32,
    .cmp .eq (.num 0 .u32) (.num 0 .u32),
    .ptrCmp .eq (.var "" (.ptr .u32)) (.var "" (.ptr .u32)),
    .land (.num 0 .u32) (.num 0 .u32),
    .lor (.num 0 .u32) (.num 0 .u32),
    .cond (.num 0 .u32) (.num 0 .u32) (.num 0 .u32) .u32,
    .shift .shl (.num 0 .u32) (.num 0 .u32) .u32,
    .cast (.num 0 .u32) .u64,
    .addrOfIndex (.var "" (.ptr .u32)) (.num 0 .u32) (.ptr .u32),
    .fieldLoad (.var "" (.ptr (.struct "" 0 0))) "f" 0 .u32,
    .addrOfField (.var "" (.ptr (.struct "" 0 0))) "f" 0 (.ptr .u32),
    .decay (.var "" (.ptr (.struct "" 0 0))) "f" 0 (.ptr .u8),
    .memcmp (.var "" (.ptr .u8)) (.var "" (.ptr .u8)) 0,
    .bswap32 (.num 0 .u32),
    .sizeofType .u32,
    .sizeofExpr (.num 0 .u32),
    .alignofType .u32,
    .offsetofField (.struct "" 0 0) "f" 0,
    .undef .u32 ]

private def allLValueSamples : List SLValue :=
  [ .var "" .u32,
    .index (.var "" (.ptr .u32)) (.num 0 .u32) .u32 ]

private def allStmtSamples : List SStmt :=
  [ .skip,
    .seq .skip .skip,
    .decl "" .u32 (.num 0 .u32),
    .declCell "" .u32,
    .declArray "" .u8 0 none,
    .block .skip,
    .assign (.var "" .u32) (.num 0 .u32),
    .ite (.num 0 .u32) .skip .skip,
    .loop (.num 0 .u32) .skip,
    .ret (some (.num 0 .u32)),
    .call "" [] none,
    .externCall "" [] none ]

/-- Every syntax and fault coverage entry, one per constructor sample. -/
def allCoverageEntries : List CoverageEntry :=
  (allStySamples.map styCoverage) ++
  (allUnOpSamples.map sUnOpCoverage) ++
  (allArithOpSamples.map sArithOpCoverage) ++
  (allShiftOpSamples.map sShiftOpCoverage) ++
  (allCmpOpSamples.map sCmpOpCoverage) ++
  (allExprSamples.map sExprCoverage) ++
  (allLValueSamples.map sLValueCoverage) ++
  (allStmtSamples.map sStmtCoverage) ++
  (allFaults.map faultCoverage)

theorem allCorpusRowIds_nodup : allCorpusRowIds.Nodup := by decide

theorem allCoverageEntries_valid :
    allCoverageEntries.all (fun e => e.Valid allCorpusRowIds) = true := by
  decide

theorem allCorpusRowIds_covered :
    allCorpusRowIds.all (fun id =>
      allCoverageEntries.any (fun e => e.rows.contains id)) = true := by
  decide

end Compare
