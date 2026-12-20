/-
  Driver for the null-pointer constant and explicit-layout helper rows of the
  frontend translation and source execution.

  usage: NullPtrRun.lean

  Positive rows parse their fixtures, translate and check the emitted program,
  and compare it with the expected program or bind its structural pieces; the
  execution rows run translated functions through the bounded source runner
  and evaluate the value-layer conversions directly; the refusal rows require a
  structured `typeError inferProgram` refusal at the named position with a
  non-empty detail; and the helper row translates and checks an explicit-layout
  helper under a supplied `syncSemRegistry` and `defaultExternRegistry`.

  Rows are `PASS <row>` or `FAIL <row>: <detail>`; the run ends with
  `N passed, M failed`. Exit status: 0 when every row passed, 1 on a row
  failure, 2 on a setup error.
-/
import Sealean.C.Frontend.Parser
import Sealean.C.Frontend.Translate
import Sealean.C.Source.Program
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun

open Sealean.C.Source
open Sealean.C.Frontend.Parser
open Sealean.C.Frontend.Lexer
open Sealean.C.Frontend.Translate

namespace NullPtrRun

/-! ## Row bookkeeping -/

private structure Tally where
  passed : Nat := 0
  failed : Nat := 0

private def passRow (t : Tally) (row : String) : IO Tally := do
  IO.println s!"PASS {row}"
  pure { t with passed := t.passed + 1 }

private def failRow (t : Tally) (row detail : String) : IO Tally := do
  IO.eprintln s!"FAIL {row}: {detail}"
  pure { t with failed := t.failed + 1 }

private def pureRow (t : Tally) (row : String) (r : Except String Unit) :
    IO Tally :=
  match r with
  | .ok () => passRow t row
  | .error detail => failRow t row detail

private def readFileOr (path : String) : IO (Except String String) := do
  try
    pure (.ok (← IO.FS.readFile path))
  catch e =>
    pure (.error s!"cannot read {path}: {e}")

/-! ## Kind names -/

private def errorKindName : TranslateErrorKind → String
  | .unsupportedConstruct => "unsupportedConstruct"
  | .typeError => "typeError"
  | .malformedUnit => "malformedUnit"

private def parseKindName : ParseErrorKind → String
  | .lexical => "lexical"
  | .unsupportedConstruct => "unsupportedConstruct"

/-! ## Supplied layout registry -/

/-- The supplied layout registry for the explicit-layout helper: the shipped
registry extended with `struct sync_sem_t` at size 40, alignment 8, with
`limbs` at offset 0 and `len` at offset 32 of type `.u32`. -/
def syncSemRegistry : LayoutRegistry :=
  LayoutRegistry.extend shippedRegistry
    (fun s =>
      if s = "sync_sem_t" then
        some (40, 8, [("limbs", 0, .array .u64 4), ("len", 32, .u32)])
      else none)

/-! ## Expected programs -/

/-- The expected program of `null-ptr/ptr-init.c.i`. -/
private def expectedPtrInit : Program :=
  { funcs :=
    [ { name := "f", ret := .void, params := [],
        body :=
          .seq
            (.seq
              (.decl "p" (.ptr .u64)
                (.cast (.num 0 .int) (.ptr .u64)))
              (.seq
                (.decl "q" (.ptr .u8)
                  (.cast (.num 0 .int) (.ptr .u8)))
                (.seq
                  (.decl "v" (.ptr .void)
                    (.cast (.num 0 .int) (.ptr .void)))
                  (.seq
                    (.assign (.var "p" (.ptr .u64))
                      (.cast (.num 0 .int) (.ptr .u64)))
                    (.assign (.var "v" (.ptr .void))
                      (.cast (.num 0 .int) (.ptr .void)))))))
            (.ret none) } ] }

/-- The expected program of `null-ptr/cmp.c.i`. -/
private def expectedCmp : Program :=
  { funcs :=
    [ { name := "f", ret := .int, params := [("p", .ptr .u64)],
        body :=
          .seq
            (.decl "a" .int
              (.un .not (.var "p" (.ptr .u64)) .int))
            (.seq
              (.decl "b" .int
                (.un .not
                  (.un .not (.var "p" (.ptr .u64)) .int) .int))
              (.seq
                (.decl "c" .int
                  (.un .not (.var "p" (.ptr .u64)) .int))
                (.ret (some
                  (.arith .add
                    (.arith .add (.var "a" .int) (.var "b" .int) .int)
                    (.var "c" .int) .int))))) } ] }

/-- The expected program of `null-ptr/cond.c.i`. -/
private def expectedCond : Program :=
  { funcs :=
    [ { name := "pickA", ret := .ptr .u8,
        params := [("c", .int), ("p", .ptr .u8)],
        body := .ret (some
          (.cond (.var "c" .int) (.var "p" (.ptr .u8))
            (.cast (.num 0 .int) (.ptr .u8)) (.ptr .u8))) },
      { name := "pickB", ret := .ptr .u8,
        params := [("c", .int), ("p", .ptr .u8)],
        body := .ret (some
          (.cond (.var "c" .int) (.cast (.num 0 .int) (.ptr .u8))
            (.var "p" (.ptr .u8)) (.ptr .u8))) } ] }

/-- The expected program of `null-ptr/arg.c.i`. -/
private def expectedArg : Program :=
  { funcs :=
    [ { name := "id", ret := .ptr .u64, params := [("p", .ptr .u64)],
        body := .ret (some (.var "p" (.ptr .u64))) },
      { name := "call_zero", ret := .ptr .u64, params := [],
        body := .block (.seq
          (.decl "@ret:id:2:43" (.ptr .u64) (.undef (.ptr .u64)))
          (.seq
            (.call "id" [.cast (.num 0 .int) (.ptr .u64)]
              (some ("@ret:id:2:43", .ptr .u64)))
            (.ret (some (.var "@ret:id:2:43" (.ptr .u64)))))) },
      { name := "release_zero", ret := .void, params := [],
        body :=
          .seq
            (.externCall "free"
              [.cast (.num 0 .int) (.ptr .void)] none)
            (.ret none) } ] }

/-- The expected program of `null-ptr/ret.c.i`. -/
private def expectedRet : Program :=
  { funcs :=
    [ { name := "empty", ret := .ptr .u8, params := [],
        body := .ret (some
          (.cast (.num 0 .int) (.ptr .u8))) } ] }

/-! ## Structure helpers -/

private partial def exprHas (p : SExpr → Bool) : SExpr → Bool
  | e@(.num ..) => p e
  | e@(.hexNum ..) => p e
  | e@(.var ..) => p e
  | e@(.index a i _) => p e || exprHas p a || exprHas p i
  | e@(.un _ a _) => p e || exprHas p a
  | e@(.arith _ a b _) => p e || exprHas p a || exprHas p b
  | e@(.cmp _ a b) => p e || exprHas p a || exprHas p b
  | e@(.ptrCmp _ a b) => p e || exprHas p a || exprHas p b
  | e@(.land a b) => p e || exprHas p a || exprHas p b
  | e@(.lor a b) => p e || exprHas p a || exprHas p b
  | e@(.cond c a b _) => p e || exprHas p c || exprHas p a || exprHas p b
  | e@(.shift _ a b _) => p e || exprHas p a || exprHas p b
  | e@(.cast a _) => p e || exprHas p a
  | e@(.addrOfIndex a i _) => p e || exprHas p a || exprHas p i
  | e@(.fieldLoad base _ _ _) => p e || exprHas p base
  | e@(.addrOfField base _ _ _) => p e || exprHas p base
  | e@(.decay base _ _ _) => p e || exprHas p base
  | e@(.memcmp a b _) => p e || exprHas p a || exprHas p b
  | e@(.bswap32 a) => p e || exprHas p a
  | e@(.sizeofType _) => p e
  | e@(.sizeofExpr x) => p e || exprHas p x
  | e@(.alignofType _) => p e
  | e@(.offsetofField _ _ _) => p e
  | e@(.undef _) => p e

private partial def lvalHas (p : SExpr → Bool) : SLValue → Bool
  | .var _ _ => false
  | .index a i _ => exprHas p a || exprHas p i

private partial def stmtHas (p : SExpr → Bool) : SStmt → Bool
  | .skip => false
  | .seq a b => stmtHas p a || stmtHas p b
  | .decl _ _ e => exprHas p e
  | .declCell _ _ => false
  | .declArray _ _ _ init =>
      match init with
      | none => false
      | some xs => xs.any (exprHas p)
  | .block body => stmtHas p body
  | .assign lv e => lvalHas p lv || exprHas p e
  | .ite c t e => exprHas p c || stmtHas p t || stmtHas p e
  | .loop c body => exprHas p c || stmtHas p body
  | .ret none => false
  | .ret (some e) => exprHas p e
  | .call _ args _ => args.any (exprHas p)
  | .externCall _ args _ => args.any (exprHas p)

private partial def stmtSatisfies (p : SStmt → Bool) : SStmt → Bool
  | s =>
      p s ||
        match s with
        | .seq a b => stmtSatisfies p a || stmtSatisfies p b
        | .block body => stmtSatisfies p body
        | .ite _ t e => stmtSatisfies p t || stmtSatisfies p e
        | .loop _ body => stmtSatisfies p body
        | _ => false

private def bodyOf? (p : Program) (name : String) : Option SStmt :=
  (p.funcs.find? (fun f => f.name = name)).map (·.body)

private def outcomeDesc : SOutcome → String
  | .step _ => "step"
  | .ret v _ => s!"ret {repr v}"
  | .fault f => s!"fault {repr f}"

private def renderOutcomes (outcomes : List SOutcome) : String :=
  if outcomes.isEmpty then "no terminal outcome within 64 steps"
  else ", ".intercalate (outcomes.map outcomeDesc)

private def runOutcomes (f : SFunc) (p : Program) : List SOutcome :=
  (List.range 64).filterMap fun k =>
    sRunFun (k + 1) (initState f p [] Sealean.Mem.empty)

/-! ## Rows -/

private def translateProgram (inputPath src : String) : Except String Program := do
  let tu ←
    match parseUnit inputPath src with
    | .ok tu => pure tu
    | .error e =>
      throw s!"parse {parseKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
  match translateUnit tu with
  | .ok p => pure p
  | .error e =>
    throw s!"translate {errorKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"

private def admitRow (inputPath src : String) (expected : Program) :
    Except String Unit := do
  let p ← translateProgram inputPath src
  if !checkProgram p then
    throw "checkProgram is false"
  if p = expected then
    pure ()
  else
    throw s!"translated program differs from the expected program: {repr p}"

private def nullExecutionRow (inputPath src : String) : Except String Unit := do
  let p ← translateProgram inputPath src
  if !checkProgram p then
    throw "checkProgram is false"
  let some pv := p.funcs.find? (fun f => f.name = "p_value")
    | throw "translated program lacks p_value"
  let some pn := p.funcs.find? (fun f => f.name = "p_is_null")
    | throw "translated program lacks p_is_null"
  let some pnn := p.funcs.find? (fun f => f.name = "p_not_null")
    | throw "translated program lacks p_not_null"
  let pvOut := runOutcomes pv p
  if !pvOut.any (fun
      | .ret (.ptr 0 0) _ => true
      | _ => false) then
    throw s!"p_value did not return .ptr 0 0; observed {renderOutcomes pvOut}"
  let pnOut := runOutcomes pn p
  if !pnOut.any (fun
      | .ret (.int 1) _ => true
      | _ => false) then
    throw s!"p_is_null did not return .int 1; observed {renderOutcomes pnOut}"
  let pnnOut := runOutcomes pnn p
  if !pnnOut.any (fun
      | .ret (.int 0) _ => true
      | _ => false) then
    throw s!"p_not_null did not return .int 0; observed {renderOutcomes pnnOut}"

private def nullCastRuntimeRow : Except String Unit := do
  let env : Sealean.Env := fun _ => none
  let m := Sealean.Mem.empty
  match evalExpr env m (.cast (.num 0 .int) (.ptr .u8)) with
  | .ok (.ptr 0 0) => pure ()
  | .ok v =>
    throw s!"cast of zero to a pointer evaluated to {repr v} instead of .ptr 0 0"
  | .error f =>
    throw s!"cast of zero to a pointer faulted {repr f} instead of .ptr 0 0"
  match evalExpr env m (.un .not (.cast (.num 0 .int) (.ptr .u8)) .int) with
  | .ok (.int 1) => pure ()
  | .ok v =>
    throw s!"logical not of the null pointer evaluated to {repr v} instead of .int 1"
  | .error f =>
    throw s!"logical not of the null pointer faulted {repr f} instead of .int 1"
  match evalExpr env m
      (.un .not (.un .not (.cast (.num 0 .int) (.ptr .u8)) .int) .int) with
  | .ok (.int 0) => pure ()
  | .ok v =>
    throw s!"double logical not of the null pointer evaluated to {repr v} instead of .int 0"
  | .error f =>
    throw s!"double logical not of the null pointer faulted {repr f} instead of .int 0"
  match evalExpr env m (.cast (.num 1 .int) (.ptr .u8)) with
  | .error .invalidCast => pure ()
  | .error f =>
    throw s!"cast of one to a pointer faulted {repr f} instead of .invalidCast"
  | .ok v =>
    throw s!"cast of one to a pointer evaluated to {repr v} instead of faulting .invalidCast"
  match evalLibArgs env m [.cast (.num 0 .int) (.ptr .void)] [.objPtr] with
  | .ok [.ptr 0 0] => pure ()
  | .ok vs =>
    throw s!"library argument conversion evaluated to {repr vs} instead of [.ptr 0 0]"
  | .error f =>
    throw s!"library argument conversion faulted {repr f} instead of [.ptr 0 0]"
  match externExecWith defaultExternRegistry "free" Sealean.Mem.empty [.ptr 0 0] with
  | .error .invalidPointer => pure ()
  | .error f =>
    throw s!"externExecWith free on null faulted {repr f} instead of .invalidPointer"
  | .ok (_, v) =>
    throw s!"externExecWith free on null returned {repr v} instead of faulting .invalidPointer"

private def refuseRow (inputPath wantKind wantConstruct wantFile : String)
    (wantLine wantCol : Nat) (src : String) : Except String Unit := do
  let tu ←
    match parseUnit inputPath src with
    | .ok tu => pure tu
    | .error e =>
      throw s!"parse {parseKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
  match translateUnit tu with
  | .ok _ => throw "snippet translated instead of refusing"
  | .error e =>
    let observed :=
      s!"{errorKindName e.kind} {e.construct} at {e.file}:{e.line}:{e.col}"
    let wanted :=
      s!"{wantKind} {wantConstruct} at {wantFile}:{wantLine}:{wantCol}"
    if errorKindName e.kind != wantKind then
      throw s!"kind: observed {observed}, wanted {wanted}"
    else if e.construct != wantConstruct then
      throw s!"construct: observed {observed}, wanted {wanted}"
    else if e.file != wantFile || e.line != wantLine || e.col != wantCol then
      throw s!"position: observed {observed}, wanted {wanted}"
    else if e.detail.isEmpty then
      throw "refusal detail is empty"
    else pure ()

private def explicitLayoutRow (src : String) : Except String Unit := do
  let tu ←
    match parseUnit "null-ptr/helper.c" src with
    | .ok tu => pure tu
    | .error e =>
      throw s!"parse {parseKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
  let p ←
    match translateUnitWithExtern syncSemRegistry defaultExternRegistry tu with
    | .ok p => pure p
    | .error e =>
      throw s!"translate {errorKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"
  match checkProgramWithExtern syncSemRegistry defaultExternRegistry p with
  | .ok () => pure ()
  | .error detail => throw s!"checkProgramWithExtern failed: {detail}"
  if checkProgramWith syncSemRegistry p then
    throw "checkProgramWith syncSemRegistry accepted the helper without the extern registry"
  if checkProgram p then
    throw "checkProgram accepted the helper without the supplied layout registry"
  let expectedNames :=
    ["log_msg", "sync_addr", "sync_set", "alloc_zero", "grow", "release",
      "notify", "sync_release"]
  if p.funcs.map (·.name) != expectedNames then
    throw s!"function names {repr (p.funcs.map (·.name))} differ from {repr expectedNames}"
  match bodyOf? p "sync_addr" with
  | none => throw "translated program lacks sync_addr"
  | some body => do
    if !stmtHas (fun e => match e with
        | .addrOfField (.var "s" (.ptr (.struct "sync_sem_t" 40 8)))
            "len" 32 (.ptr .u32) => true
        | _ => false) body then
      throw "sync_addr lacks &s->len at offset 32 with type .ptr .u32"
    if !stmtHas (fun e => match e with
        | .un .not (.var "s" (.ptr (.struct "sync_sem_t" 40 8))) .int => true
        | _ => false) body then
      throw "sync_addr lacks the null check lowered to !s"
    if !stmtSatisfies (fun s => match s with
        | .ret (some (.cast (.num 0 .int) (.ptr .u32))) => true
        | _ => false) body then
      throw "sync_addr lacks the null return .cast 0 (.ptr .u32)"
  match bodyOf? p "sync_set" with
  | none => throw "translated program lacks sync_set"
  | some body => do
    if !stmtHas (fun e => match e with
        | .un .not (.var "s" (.ptr (.struct "sync_sem_t" 40 8))) .int => true
        | _ => false) body then
      throw "sync_set lacks the null check lowered to !s"
    if !stmtSatisfies (fun s => match s with
        | .assign
            (.index (.addrOfField (.var "s" (.ptr (.struct "sync_sem_t" 40 8)))
              "len" 32 (.ptr .u32)) (.num 0 .int) .u32)
            (.var "n" .u32) => true
        | _ => false) body then
      throw "sync_set lacks the member store s->len = n at offset 32"
    if !stmtSatisfies (fun s => match s with
        | .ret (some (.fieldLoad (.var "s" (.ptr (.struct "sync_sem_t" 40 8)))
            "len" 32 .u32)) => true
        | _ => false) body then
      throw "sync_set lacks the field load return s->len at offset 32 with type .u32"
    if !stmtSatisfies (fun s => match s with
        | .ret (some (.num 0 .int)) => true
        | _ => false) body then
      throw "sync_set lacks the integral return .ret (some (.num 0 .int))"
    if stmtSatisfies (fun s => match s with
        | .ret (some (.cast _ (.ptr _))) => true
        | _ => false) body then
      throw "sync_set cast its integral return 0 to a pointer"
  match bodyOf? p "alloc_zero" with
  | none => throw "translated program lacks alloc_zero"
  | some body =>
    let expected : SStmt :=
      .block (.seq
        (.decl "@ret:malloc:23:45" (.ptr .void) (.undef (.ptr .void)))
        (.seq
          (.externCall "malloc" [.var "n" .u64]
            (some ("@ret:malloc:23:45", .ptr .void)))
          (.ret (some (.var "@ret:malloc:23:45" (.ptr .void))))))
    if body != expected then
      throw s!"alloc_zero body differs from the expected return-call shape: {repr body}"
  match bodyOf? p "grow" with
  | none => throw "translated program lacks grow"
  | some body =>
    let expected : SStmt :=
      .block (.seq
        (.decl "@ret:realloc:25:49" (.ptr .void) (.undef (.ptr .void)))
        (.seq
          (.externCall "realloc" [.var "p" (.ptr .void), .var "n" .u64]
            (some ("@ret:realloc:25:49", .ptr .void)))
          (.ret (some (.var "@ret:realloc:25:49" (.ptr .void))))))
    if body != expected then
      throw s!"grow body differs from the expected registry return-call shape: {repr body}"
  match bodyOf? p "release" with
  | none => throw "translated program lacks release"
  | some body =>
    if body != .seq (.externCall "free" [.var "p" (.ptr .void)] none) (.ret none) then
      throw s!"release body differs from the expected free call and void return: {repr body}"
  match bodyOf? p "log_msg" with
  | none => throw "translated program lacks log_msg"
  | some body =>
    if body != .ret none then
      throw s!"log_msg body differs from .ret none: {repr body}"
  match bodyOf? p "notify" with
  | none => throw "translated program lacks notify"
  | some body =>
    let expected : SStmt :=
      .seq
        (.block (.seq
          (.declArray "@str:29:29" .u8 3
            (some [.num 104 .int, .num 105 .int, .num 0 .int]))
          (.call "log_msg"
            [.addrOfIndex (.var "@str:29:29" (.array .u8 3))
              (.num 0 .int) (.ptr .u8)] none)))
        (.ret none)
    if body != expected then
      throw s!"notify body differs from the expected hoisted string and fall-off shape: {repr body}"
  match bodyOf? p "sync_release" with
  | none => throw "translated program lacks sync_release"
  | some body =>
    let expected : SStmt :=
      .seq
        (.ite (.un .not (.var "s" (.ptr (.struct "sync_sem_t" 40 8))) .int)
          (.ret none) .skip)
        (.seq
          (.assign
            (.index (.addrOfField (.var "s" (.ptr (.struct "sync_sem_t" 40 8)))
              "len" 32 (.ptr .u32)) (.num 0 .int) .u32)
            (.num 0 .int))
          (.ret none))
    if body != expected then
      throw s!"sync_release body differs from the expected member store and explicit returns: {repr body}"

end NullPtrRun

def main : IO UInt32 := do
  let ptrInit ←
    match (← NullPtrRun.readFileOr
        "tests/frontend/null-ptr/ptr-init.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let cmp ←
    match (← NullPtrRun.readFileOr
        "tests/frontend/null-ptr/cmp.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let cond ←
    match (← NullPtrRun.readFileOr
        "tests/frontend/null-ptr/cond.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let arg ←
    match (← NullPtrRun.readFileOr
        "tests/frontend/null-ptr/arg.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let ret ←
    match (← NullPtrRun.readFileOr
        "tests/frontend/null-ptr/ret.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let exec ←
    match (← NullPtrRun.readFileOr
        "tests/frontend/null-ptr/exec.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let nonzero ←
    match (← NullPtrRun.readFileOr
        "tests/frontend/null-ptr/nonzero-cast.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let ptrToInt ←
    match (← NullPtrRun.readFileOr
        "tests/frontend/null-ptr/ptr-to-int.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let relNull ←
    match (← NullPtrRun.readFileOr
        "tests/frontend/null-ptr/rel-null.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let castPreserved ←
    match (← NullPtrRun.readFileOr
        "tests/frontend/refusal/cast-int-to-pointer.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let helper ←
    match (← NullPtrRun.readFileOr
        "tests/frontend/null-ptr/helper.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let mut t : NullPtrRun.Tally := {}
  t ← NullPtrRun.pureRow t "null-ptr-init-assign-cast"
    (NullPtrRun.admitRow "null-ptr/ptr-init.c" ptrInit
      NullPtrRun.expectedPtrInit)
  t ← NullPtrRun.pureRow t "null-cmp-lowering"
    (NullPtrRun.admitRow "null-ptr/cmp.c" cmp NullPtrRun.expectedCmp)
  t ← NullPtrRun.pureRow t "null-cond-arm"
    (NullPtrRun.admitRow "null-ptr/cond.c" cond NullPtrRun.expectedCond)
  t ← NullPtrRun.pureRow t "null-arg-call-free"
    (NullPtrRun.admitRow "null-ptr/arg.c" arg NullPtrRun.expectedArg)
  t ← NullPtrRun.pureRow t "null-return-pointer"
    (NullPtrRun.admitRow "null-ptr/ret.c" ret NullPtrRun.expectedRet)
  t ← NullPtrRun.pureRow t "null-execution-semantics"
    (NullPtrRun.nullExecutionRow "null-ptr/exec.c" exec)
  t ← NullPtrRun.pureRow t "null-cast-runtime"
    NullPtrRun.nullCastRuntimeRow
  t ← NullPtrRun.pureRow t "nonzero-int-to-pointer-refused"
    (NullPtrRun.refuseRow "null-ptr/nonzero-cast.c"
      "typeError" "inferProgram" "null-ptr/nonzero-cast.c" 1 1 nonzero)
  t ← NullPtrRun.pureRow t "pointer-to-int-cast-refused"
    (NullPtrRun.refuseRow "null-ptr/ptr-to-int.c"
      "typeError" "inferProgram" "null-ptr/ptr-to-int.c" 1 1 ptrToInt)
  t ← NullPtrRun.pureRow t "relational-pointer-null-refused"
    (NullPtrRun.refuseRow "null-ptr/rel-null.c"
      "typeError" "inferProgram" "null-ptr/rel-null.c" 1 1 relNull)
  t ← NullPtrRun.pureRow t "cast-int-to-pointer-preserved"
    (NullPtrRun.refuseRow "refusal/cast-int-to-pointer.c"
      "typeError" "inferProgram" "refusal/cast-int-to-pointer.c" 1 1 castPreserved)
  t ← NullPtrRun.pureRow t "explicit-layout-helper"
    (NullPtrRun.explicitLayoutRow helper)
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed = 0 then 0 else 1
