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
import CabsDiff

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

/-- Some fuel reaches a return of the null pointer `.ptr 0 0`. -/
private def returnsNullPtr (f : SFunc) : Bool :=
  (List.range runFuel).any fun k =>
    match runFunc f (k + 1) with
    | some (.ret (.ptr 0 0) _) => true
    | _ => false

/-- The expression evaluates to the null pointer `.ptr 0 0`. -/
private def evalsNullPtr (e : SExpr) : Bool :=
  match evalExpr (fun _ => none) Sealean.Mem.empty e with
  | .ok (.ptr 0 0) => true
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

/-- `for (i = 3; 0 < i; i--) s = s + i;` at the untyped layer: the update is an
`assignOp .sub` the inference lowers to `i = i - 1`, and the loop accumulates
3+2+1. -/
private def forDecrUFunc : UFunc :=
  { name := "forDecr", ret := .u64, params := [], body :=
      .seq (.decl "s" .u64 (.num 0))
        (.seq (.declUninit "i" .u64)
          (.seq
            (.forLoop (some (.assign (.var "i") (.num 3)))
              (.cmp .gt (.var "i") (.num 0))
              (some (.assignOp .sub (.var "i") (.num 1)))
              (.assign (.var "s")
                (.arith .add (.var "s") (.var "i"))))
            (.ret (some (.var "s"))))) }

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

/-- The untyped decrement loop is inferred through `.assignOp .sub` and runs to
6. -/
private def forDecrRunRow : Except String Unit := do
  let p ← match inferProgram [forDecrUFunc] with
    | .ok p => pure p
    | .error e => throw s!"the decrement for loop is refused: {e}"
  let some f := p.funcs.head? | throw "the decrement program has no function"
  expect (checkProgram p) "the decrement for loop fails checkProgram"
  expect (returnsInt f 6) "the decrement for loop does not sum 6"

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

/-- The expression post-increment fixture translates, infers and executes: the
hoisted prelude binds the old value and increments the operand, so `old_value`
returns 5 and `new_value` returns the incremented 6. -/
private def postIncValueRunRow : IO (Except String Unit) := do
  let path := "tests/coverage-c/units/admit-post-inc-value.c.i"
  try
    let src ← IO.FS.readFile path
    pure <| do
      let tu ←
        match parseUnit "units/post-inc-value.c.i" src with
        | .ok tu => pure tu
        | .error e =>
          throw s!"parse {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
      let p ←
        match translateUnit tu with
        | .ok p => pure p
        | .error e =>
          throw s!"translate {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"
      expect (checkProgram p) "checkProgram is false"
      let some oldFn := p.funcs.find? (fun f => f.name = "old_value")
        | throw "the translated program lacks old_value"
      let some newFn := p.funcs.find? (fun f => f.name = "new_value")
        | throw "the translated program lacks new_value"
      expect (returnsInt oldFn 5)
        "old_value does not return the pre-increment value 5"
      expect (returnsInt newFn 6)
        "new_value does not return the incremented value 6"
  catch e =>
    pure (.error s!"cannot read {path}: {e}")

/-- Null-pointer constants convert to `.ptr 0 0` and are falsy, a nonzero
integer-to-pointer cast is refused, and the translated null fixture assigns and
compares them as expected. -/
private def nullPointerRunRow : IO (Except String Unit) := do
  let direct : Except String Unit := do
    expect (typed (.cast (.num 0 .int) (.ptr .u8)))
      "cast of zero to a pointer is not typed"
    expect (evalsNullPtr (.cast (.num 0 .int) (.ptr .u8)))
      "cast of zero to a pointer does not evaluate to .ptr 0 0"
    expect (!typed (.cast (.num 1 .int) (.ptr .u8)))
      "nonzero integer-to-pointer cast is accepted"
    expect (evalInt (.un .not (.cast (.num 0 .int) (.ptr .u8)) .int) 1)
      "the null pointer is not false under logical not"
  match direct with
  | .error e => pure (.error e)
  | .ok () =>
    let path := "tests/coverage-c/units/admit-null-pointer-run.c.i"
    try
      let src ← IO.FS.readFile path
      pure <| do
        let tu ←
          match parseUnit "units/null-pointer-run.c" src with
          | .ok tu => pure tu
          | .error e =>
            throw s!"parse {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
        let p ←
          match translateUnit tu with
          | .ok p => pure p
          | .error e =>
            throw s!"translate {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"
        expect (checkProgram p) "checkProgram is false"
        let some pv := p.funcs.find? (fun f => f.name = "p_value")
          | throw "the translated program lacks p_value"
        let some pn := p.funcs.find? (fun f => f.name = "p_is_null")
          | throw "the translated program lacks p_is_null"
        let some pnn := p.funcs.find? (fun f => f.name = "p_not_null")
          | throw "the translated program lacks p_not_null"
        expect (returnsNullPtr pv)
          "p_value does not return the null pointer .ptr 0 0"
        expect (returnsInt pn 1) "p_is_null does not return 1"
        expect (returnsInt pnn 0) "p_not_null does not return 0"
    catch e =>
      pure (.error s!"cannot read {path}: {e}")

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
  t ← pureRow t "source-for-decr-run" forDecrRunRow
  t ← pureRow t "source-for-decl-run" forDeclRunRow
  t ← pureRow t "source-block-scope" blockScopeRow
  t ← pureRow t "source-array-full-run" arrayFullRow
  t ← pureRow t "source-array-partial-run" arrayPartialRow
  t ← pureRow t "source-array-uninit-fault" arrayUninitRow
  t ← pureRow t "source-array-decay" arrayDecayRow
  t ← pureRow t "source-array-element-reject" arrayElementRejectRow
  t ← pureRow t "source-post-inc-value-run" (← postIncValueRunRow)
  t ← pureRow t "source-null-pointer-run" (← nullPointerRunRow)
  pure (.ok t)

/-! ## Cabs differential helpers

The decoded constructor counts and the three structural shapes the plan pins.
`CabsDiff.tagCounts` walks the decoded tree, so a count is the number of nodes
the decoder produced rather than a literal occurrence in the JSON text. -/

private def oracleDir : String := "tests/oracle/cabs/"

/-- Compare a decoded tag histogram with a pinned expectation, naming every
tag whose count differs. -/
private def checkCounts (counts : List (String × Nat))
    (expected : List (String × Nat)) : Except String Unit := do
  for (tag, n) in expected do
    let got := CabsDiff.lookupCount tag counts
    if got != n then
      throw s!"{tag}: decoded {got}, pinned {n}"

/-- A pinned fixture: the row name, the fixture file and the §3.2 counts. -/
private structure FixtureRow where
  row : String
  file : String
  expected : List (String × Nat)

/-- One count perturbed, the in-memory cut the controls apply. -/
private def bumpFirst : List (String × Nat) → List (String × Nat)
  | [] => []
  | (tag, n) :: rest => (tag, n + 1) :: rest

/-- The Cabs statements of a statement tree, the statement itself included. -/
private partial def stmtChildren : cabs_statement_ → List cabs_statement
  | .CabsSblock ss => ss
  | .CabsSif _ t e => t :: (match e with | none => [] | some e => [e])
  | .CabsSswitch _ b => [b]
  | .CabsSwhile _ b => [b]
  | .CabsSdo _ b => [b]
  | .CabsSfor _ _ _ b => [b]
  | .CabsSlabel _ s => [s]
  | .CabsScase _ s => [s]
  | .CabsSdefault s => [s]
  | .CabsScaseGNU _ _ s => [s]
  | .CabsSpar ss => ss
  | .CabsSmarker s => [s]
  | _ => []

private partial def stmtsIn (s : cabs_statement) : List cabs_statement :=
  s :: (match s with
        | .CabsStatement _ _ k => (stmtChildren k).flatMap stmtsIn)

/-- The declarations a statement tree carries, including a `for` initializer's
declaration. -/
private partial def declsIn (s : cabs_statement) : List cabs_declaration :=
  (stmtsIn s).filterMap fun
    | .CabsStatement _ _ (.CabsSdecl d) => some d
    | .CabsStatement _ _ (.CabsSfor (some (.FC_decl _ d)) _ _ _) => some d
    | _ => none

/-- The declarations of a translation unit: file-scope declarations and the
declarations of every function body's statement tree. -/
private def tuDecls (tu : translation_unit) : List cabs_declaration :=
  match tu with
  | .TUnit ds => ds.flatMap fun
    | .EDecl_decl d => [d]
    | .EDecl_func (.FunDef _ _ _ _ b) => declsIn b
    | _ => []

/-- The statements of a translation unit's function bodies. -/
private def tuStatements (tu : translation_unit) : List cabs_statement :=
  match tu with
  | .TUnit ds => ds.flatMap fun
    | .EDecl_func (.FunDef _ _ _ _ b) => stmtsIn b
    | _ => []

private def staticAssertsOf (d : cabs_declaration) : List static_assert_declaration :=
  match d with
  | .Declaration_static_assert sa => [sa]
  | _ => []

private def initializersOf (d : cabs_declaration) : List initializer_ :=
  match d with
  | .Declaration_base _ _ ids => ids.filterMap fun | .InitDecl _ _ i => i
  | _ => []

/-- A `for` whose initializer is an expression and whose update is a
post-increment: the expression-clause shape `wal_native_reference` carries. -/
private def isForShape (s : cabs_statement) : Bool :=
  match s with
  | .CabsStatement _ _ (.CabsSfor (some (.FC_expr _)) _
      (some (.CabsExpression _ (.CabsEpostincr _))) _) => true
  | _ => false

/-- A static assertion whose condition mentions `sizeof(type)` anywhere. -/
private def assertMentionsSizeofType (sa : static_assert_declaration) : Bool :=
  match sa with
  | .Static_assert cond _ =>
    (CabsDiff.tagListExpression cond).contains "CabsEsizeof_type"

/-- An `Init_list` of eight `Init_expr` entries, none of them designated. -/
private def initListShape (i : initializer_) : Bool :=
  match i with
  | .Init_list _ pairs =>
    pairs.length = 8 &&
      pairs.all fun (desig, init) =>
        desig.isNone &&
          (match init with | .Init_expr _ => true | .Init_list _ _ => false)
  | .Init_expr _ => false

private def decodeOracle (file : String) : IO (Except String translation_unit) := do
  try
    let src ← IO.FS.readFile (oracleDir ++ file)
    match CabsImport.parseJson src with
    | .ok (_, tu) => pure (.ok tu)
    | .error e => pure (.error s!"decode {file}: {e}")
  catch e =>
    pure (.error s!"cannot read {oracleDir ++ file}: {e}")

/-- The §3.2 counts of `wal_native_reference`, the fixture the shape rows and
the count control read. -/
private def walNativeCounts : List (String × Nat) :=
  [ ("CabsSfor", 5), ("FC_expr", 5), ("FC_decl", 0),
    ("Declaration_static_assert", 0), ("CabsEsizeof_expr", 14),
    ("CabsEsizeof_type", 2), ("CabsEalignof", 0), ("CabsEoffsetof", 2),
    ("CabsEstring", 76), ("CabsCharacter_const", 1), ("Init_list", 22),
    ("CabsEpostincr", 25), ("CabsEpostdecr", 0), ("CabsEpreincr", 0),
    ("CabsEpredecr", 0), ("TSpec_struct", 28) ]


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

/-- A partial initializer zero-fills the unnamed elements and an absent
initializer leaves the block undefined: dropping either rule flips one arm. -/
private def controlArrayZeroFill : Except String Unit := do
  expect (programOK arrayPartialFunc) "the partially initialized array is refused"
  expect (returnsInt arrayPartialFunc 1) "the zero-filled elements are not zero"
  expect (programOK arrayUninitFunc) "the uninitialized array is refused"
  expect (faults arrayUninitFunc .uninitializedRead)
    "the uninitialized element read does not fault"

/-- A block-local declaration is accepted inside the block and refused after
it, and a shadowing declaration is refused: dropping the scope rule drops the
second and third arms, and returning the body's environment flips them. -/
private def controlBlockScope : Except String Unit := do
  expect (programOK blockInsideFunc) "a block-local declaration is refused inside"
  expect (returnsInt blockInsideFunc 5) "the block-local value is not 5"
  expect (!programOK blockAfterFunc) "a block-local name is visible after the block"
  expect (!programOK blockShadowFunc) "a shadowing block declaration is accepted"

/-- The decoded count comparison accepts the pinned histogram and rejects one
perturbed count, naming the perturbed tag. -/
private def controlCabsCount : IO (Except String Unit) := do
  match (← decodeOracle "wal_native_reference.cabs.json") with
  | .error e => pure (.error e)
  | .ok tu =>
    let counts := CabsDiff.tagCounts tu
    match checkCounts counts walNativeCounts with
    | .error e => pure (.error s!"the pinned histogram does not match: {e}")
    | .ok () =>
      match checkCounts counts (bumpFirst walNativeCounts) with
      | .ok () => pure (.error "a perturbed count is reported as matching")
      | .error msg =>
        if msg.startsWith "CabsSfor:" then pure (.ok ())
        else pure (.error s!"the perturbed count is reported as {msg}")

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
  t ← pureRow t "control-array-zero-fill" controlArrayZeroFill
  t ← pureRow t "control-block-scope" controlBlockScope
  t ← pureRow t "control-cabs-count" (← controlCabsCount)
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

private def updateSub (x : String) : SStmt :=
  .assign (.var x .int) (.arith .sub (.var x .int) (.num 1 .int) .int)

private def updateSub2 (x : String) : SStmt :=
  .assign (.var x .int) (.arith .sub (.var x .int) (.num 2 .int) .int)

private def forExprExpected : Program :=
  funcProgram "f" .void [] <|
    .seq
      (.seq (.decl "s" .int (.num 0 .int))
        (.seq (.decl "i" .int (.undef .int))
          (.seq (.assign (.var "i" .int) (.num 0 .int))
            (.loop (.cmp .lt (.var "i" .int) (.num 3 .int))
              (.seq
                (.assign (.var "s" .int)
                  (.arith .add (.var "s" .int) (.var "i" .int) .int))
                (updateAdd "i"))))))
      (.ret none)

private def blockDeclExpected : Program :=
  funcProgram "f" .void [] <|
    .seq
      (.seq (.decl "y" .int (.num 0 .int))
        (.block (.seq (.decl "x" .int (.num 5 .int))
          (.assign (.var "y" .int) (.var "x" .int)))))
      (.ret none)

private def nestedBlockDeclExpected : Program :=
  funcProgram "f" .void [] <|
    .seq
      (.seq (.decl "y" .int (.num 0 .int))
        (.seq
          (.ite (.cmp .eq (.var "y" .int) (.num 0 .int))
            (.block (.seq (.decl "a" .int (.num 1 .int))
                          (.assign (.var "y" .int) (.var "a" .int))))
            .skip)
          (.seq
            (.loop (.cmp .eq (.var "y" .int) (.num 1 .int))
              (.block (.seq (.decl "b" .int (.num 2 .int))
                            (.assign (.var "y" .int) (.var "b" .int)))))
            (.seq
              (.block (.seq (.decl "c" .int (.num 3 .int))
                            (.assign (.var "y" .int) (.var "c" .int))))
              (.loop (.cmp .eq (.var "y" .int) (.num 3 .int))
                (.block (.seq (.decl "c" .int (.num 3 .int))
                              (.assign (.var "y" .int) (.var "c" .int)))))))))
      (.ret none)

private def arrayFullExpected : Program :=
  funcProgram "f" .void [] <|
    .seq
      (.declArray "a" .u8 4
        (some [.num 1 .int, .num 2 .int, .num 3 .int, .num 4 .int]))
      (.ret none)

private def arrayPartialExpected : Program :=
  funcProgram "f" .void [] <|
    .seq
      (.declArray "a" .u8 4 (some [.num 1 .int]))
      (.ret none)

private def arrayUninitExpected : Program :=
  funcProgram "f" .void [] <|
    .seq (.declArray "a" .u8 4 none) (.ret none)

private def sizeofExpected : Program :=
  funcProgram "f" .void [] <|
    .seq (.decl "x" .u64 (.sizeofType .u32)) (.ret none)

private def alignofExpected : Program :=
  funcProgram "f" .void [] <|
    .seq (.decl "x" .u64 (.alignofType .u32)) (.ret none)

private def offsetofExpected : Program :=
  funcProgram "f" .void [] <|
    .seq
      (.decl "x" .u64 (.offsetofField (.struct "Wal" 144 8) "hdr" 72))
      (.ret none)

private def charExpected : Program :=
  funcProgram "f" .void [] <|
    .seq
      (.seq (.decl "a" .int (.num 65 .int)) (.decl "b" .int (.num 10 .int)))
      (.ret none)

private def staticAcceptExpected : Program :=
  funcProgram "f" .void [] (.ret none)

private def fileStaticExpected : Program :=
  funcProgram "f" .void [] (.ret none)

private def combinedExpected : Program :=
  funcProgram "f" .void [] <|
    .seq
      (.seq (.declArray "a" .u8 2 (some [.num 1 .int]))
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
            (.seq (.decl "n" .u64 (.sizeofType .u32)) .skip))))
      (.ret none)

private def updateArmsExpected : Program :=
  funcProgram "f" .void [] <|
    .seq
      (.seq (.decl "x" .int (.undef .int))
        (.seq (updateAdd "x") (.seq (updateSub "x") (updateSub2 "x"))))
      (.ret none)

private def pointerSubExpected : Program :=
  funcProgram "f" .void [] <|
    .seq
      (.seq (.declArray "a" .u8 2 (some [.num 1 .int, .num 2 .int]))
        (.seq (.decl "p" (.ptr .u8) (.var "a" (.array .u8 2)))
          (.assign (.var "p" (.ptr .u8))
            (.addrOfIndex (.var "p" (.ptr .u8))
              (.un .neg (.num 1 .int) .int) (.ptr .u8)))))
      (.ret none)

/-- `x = y++` in two functions: the hoisted prelude reads the old value into a
`@post` temporary before incrementing `y`. -/
private def postIncValueExpected : Program :=
  { funcs :=
    [ { name := "old_value", ret := .int, params := [],
        body :=
          .seq (.decl "y" .int (.num 5 .int))
            (.seq (.decl "x" .int (.undef .int))
              (.seq
                (.block (.seq
                  (.decl "@post:4:8" .int (.var "y" .int))
                  (.seq
                    (.assign (.var "y" .int)
                      (.arith .add (.var "y" .int) (.num 1 .int) .int))
                    (.assign (.var "x" .int) (.var "@post:4:8" .int)))))
                (.ret (some (.var "x" .int))))) },
      { name := "new_value", ret := .int, params := [],
        body :=
          .seq (.decl "y" .int (.num 5 .int))
            (.seq (.decl "x" .int (.undef .int))
              (.seq
                (.block (.seq
                  (.decl "@post:10:8" .int (.var "y" .int))
                  (.seq
                    (.assign (.var "y" .int)
                      (.arith .add (.var "y" .int) (.num 1 .int) .int))
                    (.assign (.var "x" .int) (.var "@post:10:8" .int)))))
                (.ret (some (.var "y" .int))))) } ] }

/-- Null pointer forms: a conditional null arm, a return of zero, pointer
initializers, assignment and a null argument to `free`. -/
private def nullPointerExpected : Program :=
  { funcs :=
    [ { name := "pick", ret := .ptr .u8,
        params := [("c", .int), ("p", .ptr .u8)],
        body := .ret (some
          (.cond (.var "c" .int) (.var "p" (.ptr .u8))
            (.cast (.num 0 .int) (.ptr .u8)) (.ptr .u8))) },
      { name := "ret_zero", ret := .ptr .u8, params := [],
        body := .ret (some (.cast (.num 0 .int) (.ptr .u8))) },
      { name := "store", ret := .void, params := [],
        body :=
          .seq
            (.seq
              (.decl "p" (.ptr .u64)
                (.cast (.num 0 .int) (.ptr .u64)))
              (.seq
                (.decl "v" (.ptr .void)
                  (.cast (.num 0 .int) (.ptr .void)))
                (.seq
                  (.assign (.var "p" (.ptr .u64))
                    (.cast (.num 0 .int) (.ptr .u64)))
                  (.externCall "free"
                    [.cast (.num 0 .int) (.ptr .void)] none))))
            (.ret none) } ] }

/-- The explicit-layout helper: null check and return, member store and
address under `map_range`, an allocation return-call and release. -/
private def helperExpected : Program :=
  { funcs :=
    [ { name := "store_upper", ret := .ptr .u64,
        params := [("m", .ptr (.struct "map_range" 24 8)), ("n", .u64)],
        body :=
          .seq
            (.ite
              (.un .not
                (.var "m" (.ptr (.struct "map_range" 24 8))) .int)
              (.ret (some (.cast (.num 0 .int) (.ptr .u64))))
              .skip)
            (.seq
              (.assign
                (.index
                  (.addrOfField
                    (.var "m" (.ptr (.struct "map_range" 24 8)))
                    "upper" 0 (.ptr .u64))
                  (.num 0 .int) .u64)
                (.var "n" .u64))
              (.ret (some
                (.addrOfField
                  (.var "m" (.ptr (.struct "map_range" 24 8)))
                  "upper" 0 (.ptr .u64))))) },
      { name := "alloc_range", ret := .ptr .u64, params := [("n", .u64)],
        body := .block (.seq
          (.decl "@ret:malloc:8:60" (.ptr .void) (.undef (.ptr .void)))
          (.seq
            (.externCall "malloc"
              [.arith .mul (.var "n" .u64) (.num 24 .int) .u64]
              (some ("@ret:malloc:8:60", .ptr .void)))
            (.ret (some
              (.var "@ret:malloc:8:60" (.ptr .void)))))) },
      { name := "release", ret := .void,
        params := [("p", .ptr .u64)],
        body :=
          .seq
            (.externCall "free" [.var "p" (.ptr .u64)] none)
            (.ret none) } ] }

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
    { row := "admit-block-decl", file := "admit-block-decl.c.i", expected := blockDeclExpected },
    { row := "admit-nested-block-decl", file := "admit-nested-block-decl.c.i", expected := nestedBlockDeclExpected },
    { row := "admit-array-full", file := "admit-array-full.c.i", expected := arrayFullExpected },
    { row := "admit-array-partial", file := "admit-array-partial.c.i", expected := arrayPartialExpected },
    { row := "admit-array-uninit", file := "admit-array-uninit.c.i", expected := arrayUninitExpected },
    { row := "admit-sizeof", file := "admit-sizeof.c.i", expected := sizeofExpected },
    { row := "admit-alignof", file := "admit-alignof.c.i", expected := alignofExpected },
    { row := "admit-offsetof", file := "admit-offsetof.c.i", expected := offsetofExpected },
    { row := "admit-char", file := "admit-char.c.i", expected := charExpected },
    { row := "admit-static-accept", file := "admit-static-accept.c.i", expected := staticAcceptExpected },
    { row := "admit-file-static", file := "admit-file-static.c.i", expected := fileStaticExpected },
    { row := "admit-combined", file := "admit-combined.c.i", expected := combinedExpected },
    { row := "admit-update-arms", file := "admit-update-arms.c.i", expected := updateArmsExpected },
    { row := "admit-pointer-sub", file := "admit-pointer-sub.c.i", expected := pointerSubExpected },
    { row := "admit-post-inc-value", file := "admit-post-inc-value.c.i", expected := postIncValueExpected },
    { row := "admit-null-pointer", file := "admit-null-pointer.c.i", expected := nullPointerExpected },
    { row := "admit-helper", file := "admit-helper.c.i", expected := helperExpected } ]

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
    { row := "refuse-file-static-false", file := "refuse-file-static-false.c.i",
      kind := .typeError, construct := "Declaration_static_assert" },
    { row := "refuse-for-nocond", file := "refuse-for-nocond.c.i",
      kind := .unsupportedConstruct, construct := "CabsSfor" },
    { row := "refuse-for-decl", file := "refuse-for-decl.c.i",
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

/-! ## Cabs rows: the decoded fixtures and their pinned shapes -/

private def fixtureRows : List FixtureRow :=
  [ { row := "cabs-btree-layout-probe", file := "btree_layout_probe.cabs.json",
      expected :=
        [ ("CabsSfor", 1), ("FC_expr", 1), ("FC_decl", 0),
          ("Declaration_static_assert", 62), ("CabsEsizeof_expr", 3),
          ("CabsEsizeof_type", 32), ("CabsEalignof", 0), ("CabsEoffsetof", 92),
          ("CabsEstring", 82), ("CabsCharacter_const", 0), ("Init_list", 1),
          ("CabsEpostincr", 19), ("CabsEpostdecr", 1), ("CabsEpreincr", 22),
          ("CabsEpredecr", 0), ("TSpec_struct", 26) ] },
    { row := "cabs-btree-native-probe", file := "btree_native_probe.cabs.json",
      expected :=
        [ ("CabsSfor", 1), ("FC_expr", 1), ("FC_decl", 0),
          ("Declaration_static_assert", 1), ("CabsEsizeof_expr", 3),
          ("CabsEsizeof_type", 2), ("CabsEalignof", 0), ("CabsEoffsetof", 0),
          ("CabsEstring", 23), ("CabsCharacter_const", 0), ("Init_list", 1),
          ("CabsEpostincr", 18), ("CabsEpostdecr", 1), ("CabsEpreincr", 22),
          ("CabsEpredecr", 0), ("TSpec_struct", 29) ] },
    { row := "cabs-btree-pin", file := "btree_pin.cabs.json",
      expected :=
        [ ("CabsSfor", 1), ("FC_expr", 1), ("FC_decl", 0),
          ("Declaration_static_assert", 0), ("CabsEsizeof_expr", 0),
          ("CabsEsizeof_type", 0), ("CabsEalignof", 0), ("CabsEoffsetof", 0),
          ("CabsEstring", 0), ("CabsCharacter_const", 0), ("Init_list", 1),
          ("CabsEpostincr", 18), ("CabsEpostdecr", 1), ("CabsEpreincr", 22),
          ("CabsEpredecr", 0), ("TSpec_struct", 23) ] },
    { row := "cabs-wal-layout-probe", file := "wal_layout_probe.cabs.json",
      expected :=
        [ ("CabsSfor", 0), ("FC_expr", 0), ("FC_decl", 0),
          ("Declaration_static_assert", 52), ("CabsEsizeof_expr", 4),
          ("CabsEsizeof_type", 22), ("CabsEalignof", 4), ("CabsEoffsetof", 70),
          ("CabsEstring", 48), ("CabsCharacter_const", 0), ("Init_list", 2),
          ("CabsEpostincr", 18), ("CabsEpostdecr", 0), ("CabsEpreincr", 0),
          ("CabsEpredecr", 0), ("TSpec_struct", 9) ] },
    { row := "cabs-wal-native-reference", file := "wal_native_reference.cabs.json",
      expected := walNativeCounts },
    { row := "cabs-wal-pin", file := "wal_pin.cabs.json",
      expected :=
        [ ("CabsSfor", 0), ("FC_expr", 0), ("FC_decl", 0),
          ("Declaration_static_assert", 0), ("CabsEsizeof_expr", 0),
          ("CabsEsizeof_type", 0), ("CabsEalignof", 0), ("CabsEoffsetof", 0),
          ("CabsEstring", 0), ("CabsCharacter_const", 0), ("Init_list", 0),
          ("CabsEpostincr", 18), ("CabsEpostdecr", 0), ("CabsEpreincr", 0),
          ("CabsEpredecr", 0), ("TSpec_struct", 8) ] } ]

private def cabsCountRow (f : FixtureRow) : IO (Except String Unit) := do
  match (← decodeOracle f.file) with
  | .error e => pure (.error e)
  | .ok tu => pure (checkCounts (CabsDiff.tagCounts tu) f.expected)

private def cabsForShapeRow (tu : translation_unit) : Except String Unit :=
  expect ((tuStatements tu).any isForShape)
    "no CabsSfor with an FC_expr initializer and a CabsEpostincr update"

private def cabsStaticAssertShapeRow (tu : translation_unit) : Except String Unit :=
  expect ((tuDecls tu).any fun d => (staticAssertsOf d).any assertMentionsSizeofType)
    "no Declaration_static_assert whose condition mentions CabsEsizeof_type"

private def cabsInitShapeRow (tu : translation_unit) : Except String Unit :=
  expect ((tuDecls tu).any fun d => (initializersOf d).any initListShape)
    "no Init_list of eight undesignated Init_expr entries"

private def runCabs (t0 : Tally) : IO (Except UInt32 Tally) := do
  let mut t := t0
  let mut setupError := false
  for f in fixtureRows do
    t ← pureRow t f.row (← cabsCountRow f)
  let shapeRows : List (String × String × (translation_unit → Except String Unit)) :=
    [ ("cabs-for-shape", "wal_native_reference.cabs.json", cabsForShapeRow),
      ("cabs-static-assert-shape", "wal_layout_probe.cabs.json", cabsStaticAssertShapeRow),
      ("cabs-init-shape", "wal_native_reference.cabs.json", cabsInitShapeRow) ]
  for (row, file, check) in shapeRows do
    match (← decodeOracle file) with
    | .error e => IO.eprintln s!"setup: {e}"; setupError := true
    | .ok tu => t ← pureRow t row (check tu)
  if setupError then pure (.error 2) else pure (.ok t)

/-! ## Docs row: the boundary page states every recorded token -/

/-- The rule names and boundary words the boundary page must state. -/
private def docTokens : List String :=
  [ "SStmt.block", "SStmt.declArray", "SExpr.sizeofType", "SExpr.sizeofExpr",
    "SExpr.alignofType", "SExpr.offsetofField", "constEval", "SStmt.forLoop",
    "Assignable.decay", "LibAssignable.objArray", "declArrayExec",
    "break", "continue", "switch", "goto", "string", "designator",
    "array parameter", "struct definition", "file-scope object",
    "member access", "pointer depth", "null pointer constant",
    "value-position post-increment", "void fall-off", "return of a call",
    "_Atomic", "dot member access", "pointer depth two or more" ]

private def containsToken (src token : String) : Bool :=
  (src.splitOn token).length > 1

private def missingTokens (src : String) (tokens : List String) : List String :=
  tokens.filter fun t => !containsToken src t

/-- The page states every token; deleting the first token from the same text
in memory makes the checker report exactly that token missing. -/
private def docsCoverageRow : IO (Except String Unit) := do
  let src ← IO.FS.readFile "docs/planning/c-coverage.md"
  let missing := missingTokens src docTokens
  if !missing.isEmpty then
    pure (.error s!"boundary page is missing {missing}")
  else
    let first := docTokens.head!
    let cut := String.intercalate "" (src.splitOn first)
    let cutMissing := missingTokens cut docTokens
    pure (if cutMissing = [first] then .ok ()
          else .error s!"deletion control reported {cutMissing}, not [{first}]")

private def runDocs (t0 : Tally) : IO (Except UInt32 Tally) := do
  let r ←
    try
      docsCoverageRow
    catch e =>
      pure (.error s!"cannot read docs/planning/c-coverage.md: {e}")
  let t ← pureRow t0 "docs-coverage" r
  pure (.ok t)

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
