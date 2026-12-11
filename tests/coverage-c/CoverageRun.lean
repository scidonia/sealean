/-
The coverage driver for the admitted C subset. It exercises the source
semantics' expression layer and, as later groups are added, the adapter
mapping, the Cabs differential, the mutation controls and the boundary page.

Each row prints `PASS <row>` or `FAIL <row>: <detail>`; the run ends with
`N passed, M failed`. The exit status is 0 when every selected row passed, 1
on a row failure and 2 on a usage or setup error. No external system is
consulted: every row is a computed fact about a closed term.
-/

import Sealean.C.Source.Exec
import Sealean.C.Source.Compose
import Sealean.C.Source.Program
import Sealean.C.Frontend.Parser
import Sealean.C.Frontend.Translate

namespace CoverageRun

open Sealean.C.Source
open Sealean.C.Frontend.Parser
open Sealean.C.Frontend.Translate

/-! ## Command line -/

private inductive Mode where
  | source
  | admit
  | cabs
  | controls
  | docs

private inductive Request where
  | run (modes : List Mode)
  | help

private def usage : String :=
  "usage: CoverageRun.lean [--source | --admit | --cabs | --controls | --docs | --help]\n" ++
  "  --source    typing and execution of the source expression layer\n" ++
  "  --admit     translate focused C units and compare the whole Program\n" ++
  "  --cabs      decode the Cabs fixtures and pin their construct counts\n" ++
  "  --controls  mutation controls that fail when a rule is removed or inverted\n" ++
  "  --docs      require the boundary page to state the recorded tokens\n" ++
  "  (no args)   run every group\n" ++
  "  --help      show this message"

private def parseArgs : List String → Except String Request
  | [] => .ok (.run [.source, .admit, .cabs, .controls, .docs])
  | ["--source"] => .ok (.run [.source])
  | ["--admit"] => .ok (.run [.admit])
  | ["--cabs"] => .ok (.run [.cabs])
  | ["--controls"] => .ok (.run [.controls])
  | ["--docs"] => .ok (.run [.docs])
  | ["--help"] => .ok .help
  | _ => .error usage

/-! ## Rows -/

private structure Tally where
  passed : Nat := 0
  failed : Nat := 0

private def passRow (t : Tally) (row : String) : IO Tally := do
  IO.println s!"PASS {row}"
  pure { t with passed := t.passed + 1 }

private def failRow (t : Tally) (row : String) (detail : String) : IO Tally := do
  IO.println s!"FAIL {row}: {detail}"
  pure { t with failed := t.failed + 1 }

private def pureRow (t : Tally) (row : String) (r : Except String Unit) : IO Tally :=
  match r with
  | .ok () => passRow t row
  | .error detail => failRow t row detail

private def expect (ok : Bool) (msg : String) : Except String Unit :=
  if ok then .ok () else .error msg

/-! ## Observers -/

/-- Evaluation in the empty environment and memory reaches the integer `n`. -/
private def evalInt (e : SExpr) (n : Int) : Bool :=
  match evalExpr (fun _ => none) Sealean.Mem.empty e with
  | .ok (.int m) => m = n
  | _ => false

/-- The checker accepts the expression in the empty type environment. -/
private def typed (e : SExpr) : Bool := checkExpr [] e

/-- The annotation algorithm refuses the untyped expression. -/
private def inferFails (e : UExpr) : Bool :=
  match inferExpr [] e with
  | .error _ => true
  | .ok _ => false

/-- The constant evaluator and the runtime agree on this expression's value. -/
private def agrees (e : SExpr) (n : Int) : Bool :=
  constEval e = some n && evalInt e n

/-- The `Wal` struct type as the layout registry records it. -/
private def walTy : STy := .struct "Wal" 144 8

/-- A type environment with a local `u32[4]` array. -/
private def localΓ : EnvT := [("a", .array .u32 4)]

/-- The single-function program of a runner witness. -/
private def oneFunc (f : SFunc) : Program := { funcs := [f] }

/-- Fuel for the statement-level runners: every witness terminates well inside
it. -/
private def runFuel : Nat := 400

/-- Run a single-function program to an outcome through the computable step
function, from the function's parameter environment and the empty heap. -/
private def runFunc (f : SFunc) (fuel : Nat) : Option SOutcome :=
  sRunFun fuel (initState f (oneFunc f) [] Sealean.Mem.empty)

/-- Some fuel reaches a return of the integer `n`. The runner reports a
terminal outcome only at the fuel it takes to reach it, so the observer
searches the bounded fuel range. -/
private def returnsInt (f : SFunc) (n : Int) : Bool :=
  (List.range runFuel).any fun k =>
    match runFunc f (k + 1) with
    | some (.ret (.int m) _) => m = n
    | _ => false

/-- Some fuel reaches the given fault. -/
private def faults (f : SFunc) (flt : Sealean.Fault) : Bool :=
  (List.range runFuel).any fun k =>
    match runFunc f (k + 1) with
    | some (.fault g) => g = flt
    | _ => false

/-- The checker accepts the single-function program. -/
private def programOK (f : SFunc) : Bool := checkProgram (oneFunc f)

/-- `x = x + 1` at type `t`, the for-loop update of the witnesses. -/
private def incr (x : String) (t : STy) : SStmt :=
  .assign (.var x t) (.arith .add (.var x t) (.num 1 .int) t)

/-! ## Source rows: the expression layer -/

/-- The four size/offset forms are typed and evaluate to the LP64 layout and
registry values; `sizeof` of a local array is its array size. -/
private def sizeofValuesRow : Except String Unit := do
  expect (typed (.sizeofType .u32)) "sizeof(u32) is not typed"
  expect (typed (.sizeofType .u64)) "sizeof(u64) is not typed"
  expect (checkExpr localΓ (.sizeofExpr (.var "a" (.array .u32 4))))
    "sizeof of a local array expression is not typed"
  expect (typed (.alignofType walTy)) "alignof(Wal) is not typed"
  expect (typed (.offsetofField walTy "hdr" 72)) "offsetof(Wal, hdr) is not typed"
  expect (evalInt (.sizeofType .u32) 4) "sizeof(u32) is not 4"
  expect (evalInt (.sizeofType .u64) 8) "sizeof(u64) is not 8"
  expect (evalInt (.sizeofType (.array .u32 4)) 16)
    "sizeof(u32[4]) is not 16"
  expect (evalInt (.sizeofExpr (.var "a" (.array .u32 4))) 16)
    "sizeof of a local u32[4] is not its array size"
  expect (evalInt (.alignofType walTy) 8) "alignof(Wal) is not 8"
  expect (evalInt (.offsetofField walTy "hdr" 72) 72)
    "offsetof(Wal, hdr) is not 72"

/-- `sizeof` and `_Alignof` of `void` are refused, at the checker and at the
annotation algorithm. -/
private def sizeofVoidRejectRow : Except String Unit := do
  expect (!typed (.sizeofType .void)) "checker accepted sizeof(void)"
  expect (!typed (.alignofType .void)) "checker accepted _Alignof(void)"
  expect (!typed (.sizeofExpr (.undef .void))) "checker accepted sizeof of a void expression"
  expect (inferFails (.sizeofType .void)) "inference accepted sizeof(void)"
  expect (inferFails (.alignofType .void)) "inference accepted _Alignof(void)"

/-- A `void` operand is the only size rejection here; the non-void forms remain
acceptable, so the reject row is not vacuous. -/
private def sizeofAcceptControl : Except String Unit := do
  expect (typed (.sizeofType .u8)) "checker rejected sizeof(u8)"
  expect (typed (.alignofType .u8)) "checker rejected _Alignof(u8)"

/-- A wrong `offsetof` offset, an unregistered field, a size-mismatched base
and a non-struct base are refused; the registry entry is accepted. -/
private def offsetofWrongRejectRow : Except String Unit := do
  expect (typed (.offsetofField walTy "hdr" 72))
    "checker rejected the registered offsetof(Wal, hdr)"
  expect (!typed (.offsetofField walTy "hdr" 71))
    "checker accepted offsetof(Wal, hdr) at 71"
  expect (!typed (.offsetofField walTy "missing" 0))
    "checker accepted an unregistered field"
  expect (!typed (.offsetofField (.struct "Wal" 143 8) "hdr" 72))
    "checker accepted a struct type whose size disagrees with the registry"
  expect (!typed (.offsetofField .u32 "hdr" 72))
    "checker accepted offsetof on a non-struct base"
  expect (inferFails (.offsetofField walTy "hdr" 71))
    "inference accepted a wrong offsetof offset"

/-- The constant evaluator agrees with the runtime on the constant operators
and refuses the variable fragment. -/
private def constEvalAgreementRow : Except String Unit := do
  expect (agrees (.arith .add (.num 2 .int) (.num 3 .int) .int) 5)
    "2 + 3 disagrees"
  expect (agrees (.cmp .eq (.sizeofType .u32) (.num 4 .int)) 1)
    "sizeof(u32) == 4 disagrees"
  expect (agrees (.un .not (.cmp .eq (.num 1 .int) (.num 1 .int)) .int) 0)
    "!(1 == 1) disagrees"
  expect (agrees (.shift .shl (.num 1 .u32) (.num 3 .int) .u32) 8)
    "1u << 3 disagrees"
  expect (agrees (.cast (.num 300 .int) .u8) 44)
    "(uint8_t)300 disagrees"
  expect (agrees (.land (.cmp .ne (.num 1 .int) (.num 0 .int)) (.num 7 .int)) 1)
    "1 != 0 && 7 disagrees"
  expect (agrees (.lor (.cmp .eq (.num 1 .int) (.num 0 .int)) (.num 7 .int)) 1)
    "1 == 0 || 7 disagrees"
  expect (constEval (.var "x" .int) = none) "constEval accepted a variable"
  expect (constEval (.sizeofType .u64) = some 8) "constEval sizeof(u64) is not 8"
  expect (constEval (.sizeofExpr (.var "a" (.array .u32 4))) = some 16)
    "constEval sizeof of a local u32[4] is not 16"
  expect (constEval (.alignofType walTy) = some 8) "constEval alignof(Wal) is not 8"
  expect (constEval (.offsetofField walTy "hdr" 72) = some 72)
    "constEval offsetof(Wal, hdr) is not 72"

/-- A true static assertion is accepted: the condition is constant and
nonzero, and the runtime computes the same nonzero value. -/
private def staticAcceptRow : Except String Unit := do
  let cond : SExpr := .cmp .eq (.sizeofType .u32) (.num 4 .int)
  expect (constTrue cond) "a true constant assertion is not accepted"
  expect (constEval cond = some 1) "the accepted condition does not evaluate to 1"
  expect (evalInt cond 1) "the runtime does not compute the accepted condition"

/-- A false constant assertion is refused, and its constant value is zero. -/
private def staticFalseRejectRow : Except String Unit := do
  let cond : SExpr := .cmp .eq (.sizeofType .u32) (.num 5 .int)
  expect (constEval cond = some 0) "the false condition does not evaluate to 0"
  expect (!constTrue cond) "a false constant assertion is accepted"

/-- A non-constant assertion is refused rather than guessed. -/
private def staticNonconstRejectRow : Except String Unit := do
  expect (constEval (.var "x" .int) = none)
    "constEval accepted a variable"
  expect (!constTrue (.var "x" .int)) "a non-constant assertion is accepted"

/-- A character constant's translated form is an `int` value: `'A'` is 65 and
`'\n'` is 10. -/
private def charValueRow : Except String Unit := do
  expect (typed (.num 65 .int)) "'A' is not typed int"
  expect (typed (.num 10 .int)) "'\\n' is not typed int"
  expect (evalInt (.num 65 .int) 65) "'A' is not 65"
  expect (evalInt (.num 10 .int) 10) "'\\n' is not 10"
  expect (constEval (.num 65 .int) = some 65) "constEval 'A' is not 65"
  expect (constEval (.num 10 .int) = some 10) "constEval '\\n' is not 10"

/-! ## Source rows: statement layer, blocks and local arrays -/

/-- `for (i = 0; i < 3; i++) s = s + i;`: the expression-initializer lowering
accumulates 0+1+2. -/
private def forExprFunc : SFunc :=
  { name := "forExpr", ret := .u64, params := [], body :=
      .seq (.decl "s" .u64 (.num 0 .int))
        (.seq (.decl "i" .u64 (.num 0 .int))
          (.seq
            (SStmt.forLoop (some (.assign (.var "i" .u64) (.num 0 .int)))
              (.cmp .lt (.var "i" .u64) (.num 3 .int))
              (some (incr "i" .u64))
              (.assign (.var "s" .u64)
                (.arith .add (.var "s" .u64) (.var "i" .u64) .u64)))
            (.ret (some (.var "s" .u64))))) }

/-- `for (uint64_t i = 0; i < 3; i++) s = s + i;`: the declaration
initializer is scoped to the loop. -/
private def forDeclFunc : SFunc :=
  { name := "forDecl", ret := .u64, params := [], body :=
      .seq (.decl "s" .u64 (.num 0 .int))
        (.seq
          (SStmt.forLoop (some (.decl "i" .u64 (.num 0 .int)))
            (.cmp .lt (.var "i" .u64) (.num 3 .int))
            (some (incr "i" .u64))
            (.assign (.var "s" .u64)
              (.arith .add (.var "s" .u64) (.var "i" .u64) .u64)))
          (.ret (some (.var "s" .u64)))) }

/-- The same loop, returning the declaration-initialized name after it: the
name is not visible outside the loop's block. -/
private def forDeclAfterFunc : SFunc :=
  { name := "forDeclAfter", ret := .u64, params := [], body :=
      .seq
        (SStmt.forLoop (some (.decl "i" .u64 (.num 0 .int)))
          (.cmp .lt (.var "i" .u64) (.num 3 .int))
          (some (incr "i" .u64))
          (.skip))
        (.ret (some (.var "i" .u64))) }

/-- A block declaration used inside the block: `y` is set from the block-local
`x` and read after the block. -/
private def blockInsideFunc : SFunc :=
  { name := "blockInside", ret := .u64, params := [], body :=
      .seq (.decl "y" .u64 (.num 0 .int))
        (.seq
          (.block (.seq (.decl "x" .u64 (.num 5 .int))
                        (.assign (.var "y" .u64) (.var "x" .u64))))
          (.ret (some (.var "y" .u64)))) }

/-- The block-local name read after the block: refused. -/
private def blockAfterFunc : SFunc :=
  { name := "blockAfter", ret := .u64, params := [], body :=
      .seq (.block (.decl "x" .u64 (.num 5 .int)))
        (.ret (some (.var "x" .u64))) }

/-- A block declaration shadowing a visible local: refused. -/
private def blockShadowFunc : SFunc :=
  { name := "blockShadow", ret := .u64, params := [], body :=
      .seq (.decl "x" .u64 (.num 1 .int))
        (.seq (.block (.decl "x" .u64 (.num 2 .int)))
          (.ret (some (.var "x" .u64)))) }

/-- `uint8_t a[4] = {1,2,3,4}; return a[2];`. -/
private def arrayFullFunc : SFunc :=
  { name := "arrayFull", ret := .u64, params := [], body :=
      .seq (.declArray "a" .u8 4
              (some [.num 1 .int, .num 2 .int, .num 3 .int, .num 4 .int]))
        (.ret (some (.index (.var "a" (.array .u8 4)) (.num 2 .int) .u8))) }

/-- `uint8_t a[4] = {1}; return a[0] + a[2] + a[3];`: the unnamed elements are
zero-filled, so the value is 1. -/
private def arrayPartialFunc : SFunc :=
  { name := "arrayPartial", ret := .u64, params := [], body :=
      .seq (.declArray "a" .u8 4 (some [.num 1 .int]))
        (.ret (some
          (.arith .add
            (.arith .add
              (.index (.var "a" (.array .u8 4)) (.num 0 .int) .u8)
              (.index (.var "a" (.array .u8 4)) (.num 2 .int) .u8) .int)
            (.index (.var "a" (.array .u8 4)) (.num 3 .int) .u8) .int))) }

/-- `uint8_t a[2]; return a[0];`: an uninitialized element read faults. -/
private def arrayUninitFunc : SFunc :=
  { name := "arrayUninit", ret := .u64, params := [], body :=
      .seq (.declArray "a" .u8 2 none)
        (.ret (some (.index (.var "a" (.array .u8 2)) (.num 0 .int) .u8))) }

/-- `uint8_t a[2]={7,8}; uint8_t b[2]={0,0}; memcpy(b, a, 2);
uint8_t *p = a; return p[1];`: a local array decays into a library argument and
into a pointer local. -/
private def arrayDecayFunc : SFunc :=
  { name := "arrayDecay", ret := .u64, params := [], body :=
      .seq (.declArray "a" .u8 2 (some [.num 7 .int, .num 8 .int]))
        (.seq (.declArray "b" .u8 2 (some [.num 0 .int, .num 0 .int]))
          (.seq
            (.externCall "memcpy"
              [.var "b" (.array .u8 2), .var "a" (.array .u8 2), .num 2 .int]
              none)
            (.seq (.decl "p" (.ptr .u8) (.var "a" (.array .u8 2)))
              (.ret (some
                (.index (.var "p" (.ptr .u8)) (.num 1 .int) .u8)))))) }

/-- An array initializer whose element is a pointer: refused. -/
private def arrayBadInitFunc : SFunc :=
  { name := "arrayBadInit", ret := .u64, params := [("p", .ptr .u8)], body :=
      .seq (.declArray "a" .u8 2 (some [.var "p" (.ptr .u8)]))
        (.ret (some (.index (.var "a" (.array .u8 2)) (.num 0 .int) .u8))) }

/-- An array lvalue assignment: refused. -/
private def arrayAssignFunc : SFunc :=
  { name := "arrayAssign", ret := .u64, params := [], body :=
      .seq (.declArray "a" .u8 2 none)
        (.seq (.assign (.var "a" (.array .u8 2)) (.num 1 .int))
          (.ret (some (.num 0 .int)))) }

/-- The `for` mutant: `i = i + 2` reaches `s = 2`, not 3. -/
private def forMutantFunc : SFunc :=
  { name := "forMutant", ret := .u64, params := [], body :=
      .seq (.decl "s" .u64 (.num 0 .int))
        (.seq (.decl "i" .u64 (.num 0 .int))
          (.seq
            (SStmt.forLoop (some (.assign (.var "i" .u64) (.num 0 .int)))
              (.cmp .lt (.var "i" .u64) (.num 3 .int))
              (some (.assign (.var "i" .u64)
                (.arith .add (.var "i" .u64) (.num 2 .int) .u64)))
              (.assign (.var "s" .u64)
                (.arith .add (.var "s" .u64) (.var "i" .u64) .u64)))
            (.ret (some (.var "s" .u64))))) }

/-- The for-loop lowerings are accepted and run to their sums. -/
private def forExprRunRow : Except String Unit := do
  expect (programOK forExprFunc) "the expression-initializer for loop is refused"
  expect (returnsInt forExprFunc 3) "the expression-initializer for loop does not sum 3"

/-- A declaration-initialized for loop runs, and its name is not visible after
the loop. -/
private def forDeclRunRow : Except String Unit := do
  expect (programOK forDeclFunc) "the declaration-initializer for loop is refused"
  expect (returnsInt forDeclFunc 3) "the declaration-initializer for loop does not sum 3"
  expect (!programOK forDeclAfterFunc)
    "a for declaration is visible after the loop"

/-- A block declaration is usable inside, refused after the block, and a
shadowing block declaration is refused. -/
private def blockScopeRow : Except String Unit := do
  expect (programOK blockInsideFunc) "a block-local declaration is refused inside"
  expect (returnsInt blockInsideFunc 5) "the block-local value is not 5"
  expect (!programOK blockAfterFunc) "a block-local name is visible after the block"
  expect (!programOK blockShadowFunc) "a shadowing block declaration is accepted"

/-- A fully initialized local array reads its element type's value. -/
private def arrayFullRow : Except String Unit := do
  expect (programOK arrayFullFunc) "the fully initialized array is refused"
  expect (returnsInt arrayFullFunc 3) "a[2] is not 3"

/-- A partial initializer zero-fills the remaining elements. -/
private def arrayPartialRow : Except String Unit := do
  expect (programOK arrayPartialFunc) "the partially initialized array is refused"
  expect (returnsInt arrayPartialFunc 1) "the zero-filled elements are not 0"

/-- Reading an element of an uninitialized array faults. -/
private def arrayUninitRow : Except String Unit := do
  expect (programOK arrayUninitFunc) "the uninitialized array is refused"
  expect (faults arrayUninitFunc .uninitializedRead)
    "the uninitialized element read does not fault"

/-- An array decays to a `memcpy` argument and to a pointer local. -/
private def arrayDecayRow : Except String Unit := do
  expect (programOK arrayDecayFunc) "the decaying array program is refused"
  expect (returnsInt arrayDecayFunc 8) "the decayed pointer read is not 8"

/-- A pointer initializer for an integral element and an array lvalue
assignment are refused, while the matching integral forms are accepted. -/
private def arrayElementRejectRow : Except String Unit := do
  expect (!programOK arrayBadInitFunc)
    "a pointer initializer for an integral element is accepted"
  expect (!programOK arrayAssignFunc) "an array lvalue assignment is accepted"
  expect (programOK arrayFullFunc) "the matching integral initializer is refused"

private def runSource (t0 : Tally) : IO (Except UInt32 Tally) := do
  let mut t := t0
  t ← pureRow t "source-sizeof-values" sizeofValuesRow
  t ← pureRow t "source-sizeof-void-reject" sizeofVoidRejectRow
  t ← pureRow t "source-sizeof-accept-control" sizeofAcceptControl
  t ← pureRow t "source-offsetof-wrong-reject" offsetofWrongRejectRow
  t ← pureRow t "source-constEval-agreement" constEvalAgreementRow
  t ← pureRow t "source-static-accept" staticAcceptRow
  t ← pureRow t "source-static-false-reject" staticFalseRejectRow
  t ← pureRow t "source-static-nonconst-reject" staticNonconstRejectRow
  t ← pureRow t "source-char-value" charValueRow
  t ← pureRow t "source-for-expr-run" forExprRunRow
  t ← pureRow t "source-for-decl-run" forDeclRunRow
  t ← pureRow t "source-block-scope" blockScopeRow
  t ← pureRow t "source-array-full-run" arrayFullRow
  t ← pureRow t "source-array-partial-run" arrayPartialRow
  t ← pureRow t "source-array-uninit-fault" arrayUninitRow
  t ← pureRow t "source-array-decay" arrayDecayRow
  t ← pureRow t "source-array-element-reject" arrayElementRejectRow
  pure (.ok t)

/-! ## Controls: the rows fail when a rule is removed or inverted -/

/-- Both size forms type their non-void operand and refuse `void`; removing
the rule drops the accept arm and inverting the `void` premise flips one. -/
private def controlSizeofTyping : Except String Unit := do
  expect (typed (.sizeofType .u32)) "sizeof(u32) is not accepted"
  expect (!typed (.sizeofType .void)) "sizeof(void) is accepted"
  expect (typed (.sizeofExpr (.undef .u32))) "sizeof of a typed operand is not accepted"
  expect (!typed (.sizeofExpr (.undef .void))) "sizeof of a void operand is accepted"

/-- `_Alignof` types its non-void operand and refuses `void`. -/
private def controlAlignofTyping : Except String Unit := do
  expect (typed (.alignofType .u32)) "alignof(u32) is not accepted"
  expect (!typed (.alignofType .void)) "alignof(void) is accepted"

/-- `offsetof` accepts exactly the registry entry: the same field at another
offset or a field outside the registry is refused. -/
private def controlOffsetofAnnotation : Except String Unit := do
  expect (typed (.offsetofField walTy "hdr" 72)) "the registry entry is refused"
  expect (!typed (.offsetofField walTy "hdr" 73)) "an offset of 73 is accepted"
  expect (!typed (.offsetofField walTy "szPage" 0))
    "the wrong offset of a registered field is accepted"
  expect (typed (.offsetofField walTy "szPage" 56))
    "the registered szPage offset is refused"

/-- The execution rules carry the layout values: a `sizeOf + 1` or a
registry-offset mutation changes one of these. -/
private def controlSizeofExec : Except String Unit := do
  expect (evalInt (.sizeofType .u32) 4) "sizeof(u32) is not 4"
  expect (evalInt (.sizeofExpr (.var "a" (.array .u32 4))) 16)
    "sizeof of a u32[4] is not 16"
  expect (evalInt (.alignofType walTy) 8) "alignof(Wal) is not 8"
  expect (evalInt (.offsetofField walTy "hdr" 72) 72)
    "offsetof(Wal, hdr) is not 72"

/-- The static-assert predicate reads the constant's sign: a true condition is
accepted, a false one and a non-constant one are refused. -/
private def controlStaticInversion : Except String Unit := do
  let tcond : SExpr := .cmp .eq (.sizeofType .u64) (.num 8 .int)
  let fcond : SExpr := .cmp .eq (.sizeofType .u64) (.num 7 .int)
  expect (constTrue tcond) "the true condition is refused"
  expect (!constTrue fcond) "the false condition is accepted"
  expect (constEval tcond = some 1) "the true condition is not 1"
  expect (constEval fcond = some 0) "the false condition is not 0"
  expect (constEval (.var "x" .int) = none) "a variable has a constant value"

/-- The agreement detector distinguishes a matching value from a mismatched
one, so an inverted `constEval` is caught rather than silently accepted. -/
private def controlConstEvalAgreement : Except String Unit := do
  expect (agrees (.num 65 .int) 65) "the detector rejected a matching value"
  expect (!agrees (.num 65 .int) 64) "the detector accepted a mismatched value"
  expect (agrees (.arith .sub (.num 9 .int) (.num 4 .int) .int) 5)
    "9 - 4 disagrees"

/-- The element-conversion control: a pointer initializer for an integral
element fails the checker, while the matching integral initializer passes. -/
private def controlArrayElementCast : Except String Unit := do
  expect (!programOK arrayBadInitFunc)
    "a pointer initializer for an integral element is accepted"
  expect (programOK arrayFullFunc) "the integral initializer is refused"

/-- The execution mutant: the for program with `i = i + 2` reaches a different
final value from the `i++` program. -/
private def controlExecMutant : Except String Unit := do
  expect (returnsInt forMutantFunc 2) "the i = i + 2 mutant does not reach 2"
  expect (returnsInt forExprFunc 3) "the i++ program does not reach 3"
  expect (!returnsInt forMutantFunc 3) "the mutant reaches the original value 3"

private def runControls (t0 : Tally) : IO (Except UInt32 Tally) := do
  let mut t := t0
  t ← pureRow t "control-sizeof-typing" controlSizeofTyping
  t ← pureRow t "control-alignof-typing" controlAlignofTyping
  t ← pureRow t "control-offsetof-annotation" controlOffsetofAnnotation
  t ← pureRow t "control-sizeof-exec" controlSizeofExec
  t ← pureRow t "control-static-inversion" controlStaticInversion
  t ← pureRow t "control-constEval-agreement" controlConstEvalAgreement
  t ← pureRow t "control-array-element-cast" controlArrayElementCast
  t ← pureRow t "control-exec-mutant" controlExecMutant
  pure (.ok t)

/-! ## Admit rows: focused units and whole-program literals -/

private def unitDir : String := "tests/coverage-c/units/"

private def parseUnitSource (path src : String) : Except String translation_unit :=
  match parseUnit path src with
  | .ok tu => pure tu
  | .error e =>
    throw s!"parse {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"

private def translateSource (path src : String) : Except String Program := do
  let tu ← parseUnitSource path src
  match translateUnit tu with
  | .ok p => pure p
  | .error e =>
    throw s!"translate {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"

private def funcProgram (name : String) (ret : STy)
    (params : List (String × STy)) (body : SStmt) : Program :=
  { funcs := [{ name := name, ret := ret, params := params, body := body }] }

private def updateAdd (x : String) : SStmt :=
  .assign (.var x .int) (.arith .add (.var x .int) (.num 1 .int) .int)

private def forExprExpected : Program :=
  funcProgram "f" .void [] <|
    .seq (.decl "s" .int (.num 0 .int))
      (.seq (.decl "i" .int (.undef .int))
        (.seq (.assign (.var "i" .int) (.num 0 .int))
          (.loop (.cmp .lt (.var "i" .int) (.num 3 .int))
            (.seq
              (.assign (.var "s" .int)
                (.arith .add (.var "s" .int) (.var "i" .int) .int))
              (updateAdd "i")))))

private def forDeclExpected : Program :=
  funcProgram "f" .void [] <|
    .seq (.decl "s" .int (.num 0 .int))
      (.block (.seq (.decl "i" .int (.num 0 .int))
        (.loop (.cmp .lt (.var "i" .int) (.num 3 .int))
          (.seq
            (.assign (.var "s" .int)
              (.arith .add (.var "s" .int) (.var "i" .int) .int))
            (updateAdd "i")))))

private def blockDeclExpected : Program :=
  funcProgram "f" .void [] <|
    .seq (.decl "y" .int (.num 0 .int))
      (.block (.seq (.decl "x" .int (.num 5 .int))
        (.assign (.var "y" .int) (.var "x" .int))))

private def arrayFullExpected : Program :=
  funcProgram "f" .void [] <|
    .declArray "a" .u8 4
      (some [.num 1 .int, .num 2 .int, .num 3 .int, .num 4 .int])

private def arrayPartialExpected : Program :=
  funcProgram "f" .void [] <|
    .declArray "a" .u8 4 (some [.num 1 .int])

private def arrayUninitExpected : Program :=
  funcProgram "f" .void [] <| .declArray "a" .u8 4 none

private def sizeofExpected : Program :=
  funcProgram "f" .void [] <| .decl "x" .u64 (.sizeofType .u32)

private def alignofExpected : Program :=
  funcProgram "f" .void [] <| .decl "x" .u64 (.alignofType .u32)

private def offsetofExpected : Program :=
  funcProgram "f" .void [] <|
    .decl "x" .u64 (.offsetofField (.struct "Wal" 144 8) "hdr" 72)

private def charExpected : Program :=
  funcProgram "f" .void [] <|
    .seq (.decl "a" .int (.num 65 .int)) (.decl "b" .int (.num 10 .int))

private def staticAcceptExpected : Program :=
  funcProgram "f" .void [] .skip

private def combinedExpected : Program :=
  funcProgram "f" .void [] <|
    .seq (.declArray "a" .u8 2 (some [.num 1 .int]))
      (.seq (.decl "i" .int (.num 65 .int))
        (.seq
          (.seq (.assign (.var "i" .int) (.num 0 .int))
            (.loop (.cmp .lt (.var "i" .int) (.num 2 .int))
              (.seq
                (.assign (.index (.var "a" (.array .u8 2)) (.num 0 .int) .u8)
                  (.arith .add
                    (.index (.var "a" (.array .u8 2)) (.num 0 .int) .u8)
                    (.num 1 .int) .int))
                (updateAdd "i"))))
          (.seq (.decl "n" .u64 (.sizeofType .u32)) .skip)))

private def admitRow (path : String) (expected : Program) (src : String) :
    Except String Unit := do
  let p ← translateSource path src
  if !checkProgram p then throw "checkProgram is false"
  if p != expected then
    throw s!"translated program differs from the expected literal: {repr p}"

private def refuseUnitRow (path : String) (kind : TranslateErrorKind)
    (construct : String) (src : String) : Except String Unit := do
  let tu ← parseUnitSource path src
  match translateUnit tu with
  | .ok _ => throw "the unit translated instead of refusing"
  | .error e =>
    if e.kind != kind then
      throw s!"kind {repr e.kind} ({e.construct}) not {repr kind}"
    else if e.construct != construct then
      throw s!"construct {e.construct} not {construct}"
    else if e.detail.isEmpty then
      throw "refusal detail is empty"
    else pure ()

private structure AdmitUnit where
  row : String
  file : String
  expected : Program

private def admitUnits : List AdmitUnit :=
  [ { row := "admit-for-expr", file := "admit-for-expr.c.i", expected := forExprExpected },
    { row := "admit-for-decl", file := "admit-for-decl.c.i", expected := forDeclExpected },
    { row := "admit-block-decl", file := "admit-block-decl.c.i", expected := blockDeclExpected },
    { row := "admit-array-full", file := "admit-array-full.c.i", expected := arrayFullExpected },
    { row := "admit-array-partial", file := "admit-array-partial.c.i", expected := arrayPartialExpected },
    { row := "admit-array-uninit", file := "admit-array-uninit.c.i", expected := arrayUninitExpected },
    { row := "admit-sizeof", file := "admit-sizeof.c.i", expected := sizeofExpected },
    { row := "admit-alignof", file := "admit-alignof.c.i", expected := alignofExpected },
    { row := "admit-offsetof", file := "admit-offsetof.c.i", expected := offsetofExpected },
    { row := "admit-char", file := "admit-char.c.i", expected := charExpected },
    { row := "admit-static-accept", file := "admit-static-accept.c.i", expected := staticAcceptExpected },
    { row := "admit-combined", file := "admit-combined.c.i", expected := combinedExpected } ]

private structure RefusalUnit where
  row : String
  file : String
  kind : TranslateErrorKind
  construct : String

private def refusalUnits : List RefusalUnit :=
  [ { row := "refuse-sizeof-void", file := "refuse-sizeof-void.c.i",
      kind := .unsupportedConstruct, construct := "CabsEsizeof_type" },
    { row := "refuse-alignof-void", file := "refuse-alignof-void.c.i",
      kind := .unsupportedConstruct, construct := "CabsEalignof" },
    { row := "refuse-offsetof-nonstruct", file := "refuse-offsetof-nonstruct.c.i",
      kind := .unsupportedConstruct, construct := "CabsEoffsetof" },
    { row := "refuse-offsetof-field", file := "refuse-offsetof-field.c.i",
      kind := .unsupportedConstruct, construct := "CabsEoffsetof" },
    { row := "refuse-char-multichar", file := "refuse-char-multichar.c.i",
      kind := .unsupportedConstruct, construct := "CabsCharacter_const" },
    { row := "refuse-char-prefix", file := "refuse-char-prefix.c.i",
      kind := .unsupportedConstruct, construct := "CabsCharacter_const" },
    { row := "refuse-static-false", file := "refuse-static-false.c.i",
      kind := .typeError, construct := "Declaration_static_assert" },
    { row := "refuse-static-nonconst", file := "refuse-static-nonconst.c.i",
      kind := .typeError, construct := "Declaration_static_assert" },
    { row := "refuse-for-nocond", file := "refuse-for-nocond.c.i",
      kind := .unsupportedConstruct, construct := "CabsSfor" },
    { row := "refuse-array-param", file := "refuse-array-param.c.i",
      kind := .unsupportedConstruct, construct := "DDecl_array" },
    { row := "refuse-init-list", file := "refuse-init-list.c.i",
      kind := .unsupportedConstruct, construct := "Init_list" },
    { row := "refuse-struct-object", file := "refuse-struct-object.c.i",
      kind := .unsupportedConstruct, construct := "Declaration_base" },
    { row := "refuse-struct-unknown", file := "refuse-struct-unknown.c.i",
      kind := .unsupportedConstruct, construct := "TSpec_struct" } ]

private def readSource (file : String) : IO (Except String String) := do
  try
    pure (.ok (← IO.FS.readFile (unitDir ++ file)))
  catch e =>
    pure (.error s!"cannot read {unitDir ++ file}: {e}")

private def runAdmit (t0 : Tally) : IO (Except UInt32 Tally) := do
  let mut t := t0
  let mut setupError := false
  for u in admitUnits do
    match (← readSource u.file) with
    | .error e => IO.eprintln s!"setup: {e}"; setupError := true
    | .ok src =>
      t ← pureRow t u.row
        (admitRow (unitDir ++ u.file) u.expected src)
  for u in refusalUnits do
    match (← readSource u.file) with
    | .error e => IO.eprintln s!"setup: {e}"; setupError := true
    | .ok src =>
      t ← pureRow t u.row
        (refuseUnitRow (unitDir ++ u.file) u.kind u.construct src)
  if setupError then pure (.error 2) else pure (.ok t)

/-! ## Groups completed by later rows -/

private def runCabs (t : Tally) : IO (Except UInt32 Tally) := pure (.ok t)
private def runDocs (t : Tally) : IO (Except UInt32 Tally) := pure (.ok t)

end CoverageRun

def main (args : List String) : IO UInt32 := do
  match CoverageRun.parseArgs args with
  | .error msg =>
      IO.eprintln msg
      return 2
  | .ok .help =>
      IO.println CoverageRun.usage
      return 0
  | .ok (.run modes) =>
      let mut t : CoverageRun.Tally := {}
      for mode in modes do
        match mode with
        | .source =>
            match (← CoverageRun.runSource t) with
            | .ok t' => t := t'
            | .error code => return code
        | .admit =>
            match (← CoverageRun.runAdmit t) with
            | .ok t' => t := t'
            | .error code => return code
        | .cabs =>
            match (← CoverageRun.runCabs t) with
            | .ok t' => t := t'
            | .error code => return code
        | .controls =>
            match (← CoverageRun.runControls t) with
            | .ok t' => t := t'
            | .error code => return code
        | .docs =>
            match (← CoverageRun.runDocs t) with
            | .ok t' => t := t'
            | .error code => return code
      IO.println s!"{t.passed} passed, {t.failed} failed"
      return if t.failed = 0 then 0 else 1
