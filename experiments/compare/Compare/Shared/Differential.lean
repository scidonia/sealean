/-
The shared compiler differential vocabulary, classifier and corpus row table
over the included C source subset: closed observation and divergence
vocabularies with their tokens, the classifier relating a Lean source-evaluator
observation to a compiler observation, the manifest-shaped row table matching
`Compare.allCorpusRowIds`, and one kernel-checked candidate program per corpus
row.
-/
import Compare.Shared.Coverage
import Sealean.C.Source.Candidate
import Sealean.Core.Basic

set_option maxRecDepth 4000

open Sealean Sealean.C.Source

namespace Compare

/-! ## Closed divergence vocabulary -/

/-- The trapped signal classes a compiler observation distinguishes. -/
inductive SignalKind where
  | segvNull
  | segvOther
  | sigfpe

/-- The token for a trapped signal class. -/
def SignalKind.token : SignalKind → String
  | .segvNull => "segv-null"
  | .segvOther => "segv-other"
  | .sigfpe => "sigfpe"

theorem signalKind_cases (s : SignalKind) :
    s = .segvNull ∨ s = .segvOther ∨ s = .sigfpe := by cases s <;> simp

theorem signalKind_token_nodup :
    ([.segvNull, .segvOther, .sigfpe].map SignalKind.token).Nodup := by decide

/-- One observed compiler execution: a returned value and canonical memory
bytes, a trapped signal, or no usable observation. -/
inductive CompilerObservation where
  | returned (value : Nat) (mem : String)
  | trapped (signal : SignalKind)
  | unclassified

/-- The token for a compiler observation. -/
def CompilerObservation.token : CompilerObservation → String
  | .returned value mem => s!"ret:{value}:{mem}"
  | .trapped signal => s!"trapped:{signal.token}"
  | .unclassified => "unclassified"

theorem compilerObservation_cases (o : CompilerObservation) :
    (∃ v m, o = .returned v m) ∨ (∃ s, o = .trapped s) ∨ o = .unclassified := by
  cases o with
  | returned v m => exact Or.inl ⟨v, m, rfl⟩
  | trapped s => exact Or.inr (Or.inl ⟨s, rfl⟩)
  | unclassified => exact Or.inr (Or.inr rfl)

/-- One observed Lean source-evaluator execution: a returned value and
canonical memory bytes, a fault, or no terminal observation. -/
inductive LeanObservation where
  | returned (value : Nat) (mem : String)
  | faulted (fault : Fault)
  | unclassified

/-- The token for a Lean observation. -/
def LeanObservation.token : LeanObservation → String
  | .returned value mem => s!"ret:{value}:{mem}"
  | .faulted fault => s!"fault:{faultName fault}"
  | .unclassified => "unclassified"

theorem leanObservation_cases (o : LeanObservation) :
    (∃ v m, o = .returned v m) ∨ (∃ f, o = .faulted f) ∨ o = .unclassified := by
  cases o with
  | returned v m => exact Or.inl ⟨v, m, rfl⟩
  | faulted f => exact Or.inr (Or.inl ⟨f, rfl⟩)
  | unclassified => exact Or.inr (Or.inr rfl)

/-- The closed divergence vocabulary between a Lean observation and a
compiler observation. -/
inductive DivergenceKind where
  | none | returnValueMismatch | memoryMismatch | faultClassMismatch
  | leanFaultCompilerReturn | leanReturnCompilerTrap | compilerObservationUnclassified

/-- The token for a divergence kind. -/
def DivergenceKind.token : DivergenceKind → String
  | .none => "agree"
  | .returnValueMismatch => "return-value-mismatch"
  | .memoryMismatch => "memory-mismatch"
  | .faultClassMismatch => "fault-class-mismatch"
  | .leanFaultCompilerReturn => "lean-fault-compiler-return"
  | .leanReturnCompilerTrap => "lean-return-compiler-trap"
  | .compilerObservationUnclassified => "compiler-observation-unclassified"

/-- Every divergence token, in constructor order. -/
def allDivergenceTokens : List String :=
  [ "agree", "return-value-mismatch", "memory-mismatch",
    "fault-class-mismatch", "lean-fault-compiler-return",
    "lean-return-compiler-trap", "compiler-observation-unclassified" ]

theorem divergenceKind_cases (k : DivergenceKind) :
    k = .none ∨ k = .returnValueMismatch ∨ k = .memoryMismatch ∨
    k = .faultClassMismatch ∨ k = .leanFaultCompilerReturn ∨
    k = .leanReturnCompilerTrap ∨ k = .compilerObservationUnclassified := by
  cases k <;> simp

theorem divergenceKind_token_nodup : allDivergenceTokens.Nodup := by decide

/-! ## Classifier -/

/-- The Lean fault class a trapped compiler signal corresponds to. -/
def trappedFault : SignalKind → Fault
  | .segvNull => .invalidPointer
  | .segvOther => .readOnly
  | .sigfpe => .divisionByZero

/-- Classify a Lean observation against a compiler observation. A return
comparison distinguishes value from owned-memory effects; a fault matches only
its trapped fault class; a compiler return alongside a Lean fault or a compiler
trap alongside a Lean return is a divergence; either side unclassified is an
unclassified observation. -/
def classify : LeanObservation → CompilerObservation → DivergenceKind
  | .unclassified, _ => .compilerObservationUnclassified
  | _, .unclassified => .compilerObservationUnclassified
  | .returned lv lm, .returned cv cm =>
      if lv ≠ cv then .returnValueMismatch
      else if lm ≠ cm then .memoryMismatch
      else .none
  | .returned _ _, .trapped _ => .leanReturnCompilerTrap
  | .faulted _, .returned _ _ => .leanFaultCompilerReturn
  | .faulted lf, .trapped signal =>
      if lf = trappedFault signal then .none else .faultClassMismatch

theorem classify_total (l : LeanObservation) (c : CompilerObservation) :
    ∃ k : DivergenceKind, classify l c = k := ⟨classify l c, rfl⟩

example : classify (.returned 7 "") (.returned 7 "") = .none := by rfl
example : classify (.returned 7 "") (.returned 8 "") = .returnValueMismatch := by rfl
example : classify (.returned 7 "b1=03000000") (.returned 7 "b1=04000000") =
    .memoryMismatch := by rfl
example : classify (.faulted .divisionByZero) (.trapped .sigfpe) = .none := by rfl
example : classify (.faulted .invalidPointer) (.trapped .segvNull) = .none := by rfl
example : classify (.faulted .readOnly) (.trapped .segvOther) = .none := by rfl
example : classify (.faulted .signedOverflow) (.returned 2147483647 "") =
    .leanFaultCompilerReturn := by rfl
example : classify (.returned 1 "") (.trapped .sigfpe) = .leanReturnCompilerTrap := by rfl
example : classify (.unclassified) (.returned 1 "") =
    .compilerObservationUnclassified := by rfl

/-! ## Corpus rows -/

/-- One manifest block: its identity, size, write permission and initial byte
string (uppercase hexadecimal, two characters per byte). -/
structure BlockSpec where
  id : Nat
  size : Nat
  writable : Bool
  hex : String
deriving Repr, DecidableEq, BEq

/-- One corpus row as the manifest records it: row id, case file, blocks,
argument `n`, and the expected divergence token for each compiler. -/
structure RowSpec where
  id : String
  file : String
  blocks : List BlockSpec
  n : Nat
  expectGcc : String
  expectClang : String
deriving Repr, DecidableEq, BEq

/-- The 31 corpus rows in manifest order. -/
def rows : List RowSpec :=
  [ { id := "ret-add", file := "ret_add.c",
      blocks := [ { id := 1, size := 4, writable := true, hex := "03000000" },
                  { id := 2, size := 4, writable := true, hex := "05000000" } ],
      n := 4, expectGcc := "agree", expectClang := "agree" },
    { id := "mem-store", file := "mem_store.c",
      blocks := [ { id := 1, size := 4, writable := true, hex := "0A000000" },
                  { id := 2, size := 4, writable := true, hex := "05000000" } ],
      n := 5, expectGcc := "agree", expectClang := "agree" },
    { id := "arith-ops", file := "arith_ops.c",
      blocks := [ { id := 1, size := 4, writable := true, hex := "0A000000" },
                  { id := 2, size := 4, writable := true, hex := "04000000" } ],
      n := 2, expectGcc := "agree", expectClang := "agree" },
    { id := "arith-shift", file := "arith_shift.c",
      blocks := [], n := 2, expectGcc := "agree", expectClang := "agree" },
    { id := "cmp-ops", file := "cmp_ops.c",
      blocks := [ { id := 1, size := 4, writable := true, hex := "04000000" } ],
      n := 4, expectGcc := "agree", expectClang := "agree" },
    { id := "logic-ops", file := "logic_ops.c",
      blocks := [ { id := 1, size := 4, writable := true, hex := "05000000" } ],
      n := 2, expectGcc := "agree", expectClang := "agree" },
    { id := "cond-expr", file := "cond_expr.c",
      blocks := [ { id := 1, size := 4, writable := true, hex := "07000000" },
                  { id := 2, size := 4, writable := true, hex := "09000000" } ],
      n := 2, expectGcc := "agree", expectClang := "agree" },
    { id := "un-ops", file := "un_ops.c",
      blocks := [ { id := 1, size := 4, writable := true, hex := "05000000" } ],
      n := 0, expectGcc := "agree", expectClang := "agree" },
    { id := "cast-expr", file := "cast_expr.c",
      blocks := [ { id := 1, size := 4, writable := true, hex := "05000000" } ],
      n := 300, expectGcc := "agree", expectClang := "agree" },
    { id := "hex-expr", file := "hex_expr.c",
      blocks := [], n := 0, expectGcc := "agree", expectClang := "agree" },
    { id := "long-arith", file := "long_arith.c",
      blocks := [], n := 7, expectGcc := "agree", expectClang := "agree" },
    { id := "addr-index", file := "addr_index.c",
      blocks := [], n := 0, expectGcc := "agree", expectClang := "agree" },
    { id := "array-partial", file := "array_partial.c",
      blocks := [], n := 0, expectGcc := "agree", expectClang := "agree" },
    { id := "stmt-if", file := "stmt_if.c",
      blocks := [], n := 2, expectGcc := "agree", expectClang := "agree" },
    { id := "stmt-loop", file := "stmt_loop.c",
      blocks := [ { id := 1, size := 4, writable := true, hex := "02000000" } ],
      n := 3, expectGcc := "agree", expectClang := "agree" },
    { id := "stmt-skip", file := "stmt_skip.c",
      blocks := [], n := 0, expectGcc := "agree", expectClang := "agree" },
    { id := "call-helper", file := "call_helper.c",
      blocks := [], n := 5, expectGcc := "agree", expectClang := "agree" },
    { id := "call-memcpy", file := "call_memcpy.c",
      blocks := [ { id := 1, size := 4, writable := true, hex := "01000000" },
                  { id := 2, size := 4, writable := true, hex := "09000000" } ],
      n := 4, expectGcc := "agree", expectClang := "agree" },
    { id := "struct-tag-param", file := "struct_tag_param.c",
      blocks := [], n := 13, expectGcc := "agree", expectClang := "agree" },
    { id := "expr-sizeof", file := "expr_sizeof.c",
      blocks := [], n := 0, expectGcc := "agree", expectClang := "agree" },
    { id := "fault-undefined-value", file := "fault_undefined_value.c",
      blocks := [], n := 0, expectGcc := "lean-fault-compiler-return",
      expectClang := "lean-fault-compiler-return" },
    { id := "fault-ptr-cmp", file := "fault_ptr_cmp.c",
      blocks := [ { id := 1, size := 4, writable := true, hex := "01000000" },
                  { id := 2, size := 4, writable := true, hex := "02000000" } ],
      n := 0, expectGcc := "lean-fault-compiler-return",
      expectClang := "lean-fault-compiler-return" },
    { id := "fault-uninit-read", file := "fault_uninit_read.c",
      blocks := [], n := 0, expectGcc := "lean-fault-compiler-return",
      expectClang := "lean-fault-compiler-return" },
    { id := "fault-null-deref", file := "fault_null_deref.c",
      blocks := [], n := 0, expectGcc := "agree", expectClang := "agree" },
    { id := "fault-readonly", file := "fault_readonly.c",
      blocks := [ { id := 1, size := 4, writable := false, hex := "07000000" } ],
      n := 7, expectGcc := "agree", expectClang := "agree" },
    { id := "fault-divzero", file := "fault_divzero.c",
      blocks := [], n := 3, expectGcc := "agree", expectClang := "agree" },
    { id := "fault-signedoverflow", file := "fault_signedoverflow.c",
      blocks := [], n := 0, expectGcc := "lean-fault-compiler-return",
      expectClang := "lean-fault-compiler-return" },
    { id := "fault-invalidshift", file := "fault_invalidshift.c",
      blocks := [], n := 32, expectGcc := "lean-fault-compiler-return",
      expectClang := "lean-fault-compiler-return" },
    { id := "fault-misaligned", file := "fault_misaligned.c",
      blocks := [ { id := 1, size := 8, writable := true, hex := "0102030405060708" } ],
      n := 0, expectGcc := "lean-fault-compiler-return",
      expectClang := "lean-fault-compiler-return" },
    { id := "fault-oob", file := "fault_oob.c",
      blocks := [ { id := 1, size := 4, writable := true, hex := "01000000" } ],
      n := 0, expectGcc := "lean-fault-compiler-return",
      expectClang := "lean-fault-compiler-return" },
    { id := "fault-felloff", file := "fault_felloff.c",
      blocks := [], n := 0, expectGcc := "lean-fault-compiler-return",
      expectClang := "lean-fault-compiler-return" } ]

theorem rows_match_coverage_row_ids : rows.map (·.id) = allCorpusRowIds := by decide

theorem rows_ids_nodup : (rows.map (·.id)).Nodup := by decide

theorem rows_expect_tokens_valid :
    rows.all (fun r => [r.expectGcc, r.expectClang].all
      (fun t => allDivergenceTokens.contains t)) = true := by decide

private def declaredRowIds : List String :=
  [ "ret-add", "mem-store", "arith-ops", "arith-shift", "cmp-ops",
    "logic-ops", "cond-expr", "un-ops", "cast-expr", "hex-expr",
    "long-arith", "addr-index", "array-partial", "stmt-if", "stmt-loop",
    "stmt-skip", "call-helper", "call-memcpy", "struct-tag-param",
    "expr-sizeof", "fault-undefined-value", "fault-ptr-cmp",
    "fault-uninit-read", "fault-null-deref", "fault-readonly",
    "fault-divzero", "fault-signedoverflow", "fault-invalidshift",
    "fault-misaligned", "fault-oob", "fault-felloff" ]

/-- Whether the corpus declares a candidate program for the row id. -/
def rowHasDeclaration (id : String) : Bool :=
  declaredRowIds.contains id

theorem rows_all_declared : rows.all (fun r => rowHasDeclaration r.id) = true := by decide

/-! ## Candidate program admissions -/

-- `ret-add`: `return a[0] + n;`
candidateProgram RetAdd
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/ret_add.c")

-- `mem-store`: indexed lvalue store and return.
candidateProgram MemStore
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/mem_store.c")

-- `arith-ops`: the eight arithmetic and bitwise operators.
candidateProgram ArithOps
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/arith_ops.c")

-- `arith-shift`: left and right shifts.
candidateProgram ArithShift
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/arith_shift.c")

-- `cmp-ops`: the six comparison operators.
candidateProgram CmpOps
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/cmp_ops.c")

-- `logic-ops`: short-circuit conjunction and disjunction.
candidateProgram LogicOps
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/logic_ops.c")

-- `cond-expr`: the conditional expression.
candidateProgram CondExpr
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/cond_expr.c")

-- `un-ops`: logical not and negation.
candidateProgram UnOps
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/un_ops.c")

-- `cast-expr`: integral and object-pointer casts.
candidateProgram CastExpr
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/cast_expr.c")

-- `hex-expr`: hexadecimal literal and shift.
candidateProgram HexExpr
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/hex_expr.c")

-- `long-arith`: `long` arithmetic and casts.
candidateProgram LongArith
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/long_arith.c")

-- `addr-index`: local array, address of index and pointer load.
candidateProgram AddrIndex
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/addr_index.c")

-- `array-partial`: partial array initializer and zero fill.
candidateProgram ArrayPartial
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/array_partial.c")

-- `stmt-if`: conditional with a block-scoped declaration.
candidateProgram StmtIf
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/stmt_if.c")

-- `stmt-loop`: while loop with a memory load in the body.
candidateProgram StmtLoop
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/stmt_loop.c")

-- `stmt-skip`: explicit empty statement in a sequence.
candidateProgram StmtSkip
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/stmt_skip.c")

-- `call-helper`: program call to a defined helper.
candidateProgram CallHelper
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/call_helper.c")

-- `call-memcpy`: library call with a compatible prototype.
candidateProgram CallMemcpy
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/call_memcpy.c")

-- `struct-tag-param`: incomplete registered struct tag pointer.
candidateProgram StructTagParam
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/struct_tag_param.c")

-- `expr-sizeof`: sizeof, sizeof expression and alignof.
candidateProgram ExprSizeof
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/expr_sizeof.c")

-- `fault-undefined-value`: uninitialised scalar used in arithmetic.
candidateProgram FaultUndefinedValue
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/fault_undefined_value.c")

-- `fault-ptr-cmp`: pointer ordering across disjoint blocks.
candidateProgram FaultPtrCmp
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/fault_ptr_cmp.c")

-- `fault-uninit-read`: uninitialised array element read.
candidateProgram FaultUninitRead
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/fault_uninit_read.c")

-- `fault-null-deref`: null pointer load.
candidateProgram FaultNullDeref
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/fault_null_deref.c")

-- `fault-readonly`: store into the read-only block.
candidateProgram FaultReadonly
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/fault_readonly.c")

-- `fault-divzero`: runtime zero divisor.
candidateProgram FaultDivzero
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/fault_divzero.c")

-- `fault-signedoverflow`: signed `int` overflow.
candidateProgram FaultSignedoverflow
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/fault_signedoverflow.c")

-- `fault-invalidshift`: runtime shift count out of range.
candidateProgram FaultInvalidshift
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/fault_invalidshift.c")

-- `fault-misaligned`: misaligned load through a pointer cast.
candidateProgram FaultMisaligned
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/fault_misaligned.c")

-- `fault-oob`: indexed read past the block extent.
candidateProgram FaultOob
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/fault_oob.c")

-- `fault-felloff`: non-void body falling off its end.
candidateProgram FaultFelloff
  (entry := "run")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/differential/cases/fault_felloff.c")

end Compare
