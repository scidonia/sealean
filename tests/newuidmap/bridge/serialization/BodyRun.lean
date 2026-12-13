/-
The admitted `write_mapping` body's formatting-loop shape, read from the
recorded dumps.

The importer and checker are the committed front end (`importUnit`,
`buildProgramCtx`, `checkTranslationUnit`); this driver adds one census: the
`write_mapping` definition's body carries one `for` loop whose body makes
exactly one `seprintf` call. The call has exactly six arguments: the `pos` and
`end` designators, the format string literal, and member accesses for `upper`,
`lower` and `count` in that order. The format's interned bytes are checked
against `"%lu %lu %lu\n"`. The call's designator classifies as a project
function or a library signature, depending on whether `seprintf.h`'s inline
definition is part of the imported unit; both are accepted and the observed
classification is printed.

Rows:

- `info h2-write-mapping callee=seprintf kind=<func|libFunc> format=%lu %lu %lu\n pos=pos end=end`
  the observed designator classification and the pinned argument names.
- `PASS h2-write-mapping args=upper,lower,count` the shape was found.
- `FAIL h2-write-mapping: <observed shape>` the unit was refused or the
  definition, loop, call, argument shape or format bytes differ.

Exit status: 0 the row passed, 1 the row failed, 2 a usage or input error.

Run from the repository root:

  lake env lean --run tests/newuidmap/bridge/serialization/BodyRun.lean \
    --dumps DIR --source DIR --build DIR
-/
import Sealean.C.Source.Admission.Check
import Sealean.C.Frontend.ClangImport

-- The walks below take a fuel argument that is intentionally unused in the
-- leaf cases.
set_option linter.unusedVariables false

namespace SerializationBodyRun

open Sealean.C.Source.Admission

/-! ## Command line -/

structure Options where
  dumps : Option String := none
  source : Option String := none
  build : Option String := none
deriving Repr

def parseOptions : List String → Except String Options
  | [] => .ok {}
  | "--dumps" :: v :: rest => do
      let o ← parseOptions rest
      return { o with dumps := some v }
  | "--source" :: v :: rest => do
      let o ← parseOptions rest
      return { o with source := some v }
  | "--build" :: v :: rest => do
      let o ← parseOptions rest
      return { o with build := some v }
  | a :: _ => throw s!"unexpected argument: {a}"

def usage : String :=
  "usage: BodyRun --dumps DIR --source DIR --build DIR"

def readFileOr (p : String) : IO (Except String String) := do
  try
    let t ← IO.FS.readFile p
    pure (.ok t)
  catch e =>
    pure (.error s!"{p}: {e}")

/-- A required option value, or a usage exit. -/
def requireOpt (flag : String) : Option String → IO String
  | some v => pure v
  | none => do
      IO.eprintln s!"missing {flag}\n{usage}"
      IO.Process.exit 2

/-! ## Statement and expression walks -/

/-- The traversal budget: a syntax tree's node count plus slack. -/
def walkFuel : Nat := 1000000

mutual
  /-- Every call in an expression, paired with its argument list. -/
  def exprCalls : Nat → TExpr → List (TExpr × List TExpr)
    | 0, _ => []
    | f + 1, .ident _ _ _ => []
    | f + 1, .intConst _ _ => []
    | f + 1, .strLit _ _ => []
    | f + 1, .generic e _ => exprCalls f e
    | f + 1, .subscript b i _ => exprCalls f b ++ exprCalls f i
    | f + 1, .call c args _ _ =>
        (c, args) :: (exprCalls f c ++ args.flatMap (exprCalls f))
    | f + 1, .member b _ _ _ _ _ _ => exprCalls f b
    | f + 1, .memberPtr b _ _ _ _ _ _ => exprCalls f b
    | f + 1, .postIncr e _ => exprCalls f e
    | f + 1, .postDecr e _ => exprCalls f e
    | f + 1, .compound _ inits => inits.flatMap (initCalls f)
    | f + 1, .unary _ e _ => exprCalls f e
    | f + 1, .sizeofType _ => []
    | f + 1, .sizeofExpr e _ => exprCalls f e
    | f + 1, .cast _ e => exprCalls f e
    | f + 1, .binary _ a b _ => exprCalls f a ++ exprCalls f b
    | f + 1, .cond c a b _ => exprCalls f c ++ exprCalls f a ++ exprCalls f b
    | f + 1, .condGNU c b _ => exprCalls f c ++ exprCalls f b
    | f + 1, .assign _ l r _ => exprCalls f l ++ exprCalls f r
    | f + 1, .comma l r _ => exprCalls f l ++ exprCalls f r
    | f + 1, .stmtExpr body value _ =>
        body.flatMap (stmtCalls f) ++
          (match value with | some e => exprCalls f e | none => [])

  def initCalls : Nat → TInit → List (TExpr × List TExpr)
    | 0, _ => []
    | f + 1, .expr e => exprCalls f e
    | f + 1, .list items => items.flatMap (initCalls f)

  def stmtCalls : Nat → TStmt → List (TExpr × List TExpr)
    | 0, _ => []
    | f + 1, .block ss => ss.flatMap (stmtCalls f)
    | f + 1, .decl ds => ds.flatMap (fun (_, _, i) =>
        match i with | some init => initCalls f init | none => [])
    | f + 1, .expr e => exprCalls f e
    | f + 1, .null => []
    | f + 1, .ifThen c t e =>
        exprCalls f c ++ stmtCalls f t ++
          (match e with | some s => stmtCalls f s | none => [])
    | f + 1, .switch c b => exprCalls f c ++ stmtCalls f b
    | f + 1, .while c b => exprCalls f c ++ stmtCalls f b
    | f + 1, .doWhile b c => stmtCalls f b ++ exprCalls f c
    | f + 1, .forLoop i c p b =>
        (match i with | some s => stmtCalls f s | none => []) ++
        (match c with | some e => exprCalls f e | none => []) ++
        (match p with | some e => exprCalls f e | none => []) ++
        stmtCalls f b
    | f + 1, .label _ b => stmtCalls f b
    | f + 1, .case _ b => stmtCalls f b
    | f + 1, .default b => stmtCalls f b
    | f + 1, .goto _ => []
    | f + 1, .continue => []
    | f + 1, .break => []
    | f + 1, .return e => match e with | some x => exprCalls f x | none => []
end

mutual
  /-- Every `for` loop in an expression, including statement-expression bodies. -/
  def exprLoops : Nat → TExpr → List TStmt
    | 0, _ => []
    | f + 1, .ident _ _ _ => []
    | f + 1, .intConst _ _ => []
    | f + 1, .strLit _ _ => []
    | f + 1, .generic e _ => exprLoops f e
    | f + 1, .subscript b i _ => exprLoops f b ++ exprLoops f i
    | f + 1, .call c args _ _ => exprLoops f c ++ args.flatMap (exprLoops f)
    | f + 1, .member b _ _ _ _ _ _ => exprLoops f b
    | f + 1, .memberPtr b _ _ _ _ _ _ => exprLoops f b
    | f + 1, .postIncr e _ => exprLoops f e
    | f + 1, .postDecr e _ => exprLoops f e
    | f + 1, .compound _ inits => inits.flatMap (initLoops f)
    | f + 1, .unary _ e _ => exprLoops f e
    | f + 1, .sizeofType _ => []
    | f + 1, .sizeofExpr e _ => exprLoops f e
    | f + 1, .cast _ e => exprLoops f e
    | f + 1, .binary _ a b _ => exprLoops f a ++ exprLoops f b
    | f + 1, .cond c a b _ => exprLoops f c ++ exprLoops f a ++ exprLoops f b
    | f + 1, .condGNU c b _ => exprLoops f c ++ exprLoops f b
    | f + 1, .assign _ l r _ => exprLoops f l ++ exprLoops f r
    | f + 1, .comma l r _ => exprLoops f l ++ exprLoops f r
    | f + 1, .stmtExpr body value _ =>
        body.flatMap (stmtLoops f) ++
          (match value with | some e => exprLoops f e | none => [])

  def initLoops : Nat → TInit → List TStmt
    | 0, _ => []
    | f + 1, .expr e => exprLoops f e
    | f + 1, .list items => items.flatMap (initLoops f)

  def stmtLoops : Nat → TStmt → List TStmt
    | 0, _ => []
    | f + 1, .block ss => ss.flatMap (stmtLoops f)
    | f + 1, .decl ds => ds.flatMap (fun (_, _, i) =>
        match i with | some init => initLoops f init | none => [])
    | f + 1, .expr e => exprLoops f e
    | f + 1, .null => []
    | f + 1, .ifThen c t e =>
        exprLoops f c ++ stmtLoops f t ++
          (match e with | some s => stmtLoops f s | none => [])
    | f + 1, .switch c b => exprLoops f c ++ stmtLoops f b
    | f + 1, .while c b => exprLoops f c ++ stmtLoops f b
    | f + 1, .doWhile b c => stmtLoops f b ++ exprLoops f c
    | f + 1, .forLoop i c p b =>
        (.forLoop i c p b) ::
          (stmtLoops f b ++
            (match i with | some s => stmtLoops f s | none => []) ++
            (match c with | some e => exprLoops f e | none => []) ++
            (match p with | some e => exprLoops f e | none => []))
    | f + 1, .label _ b => stmtLoops f b
    | f + 1, .case _ b => stmtLoops f b
    | f + 1, .default b => stmtLoops f b
    | f + 1, .goto _ => []
    | f + 1, .continue => []
    | f + 1, .break => []
    | f + 1, .return e => match e with | some x => exprLoops f x | none => []
end

/-! ## Shapes for the failure row -/

/-- The spelling of an identifier's classification. -/
def kindName : IdentKind → String
  | .local => "local"
  | .global => "global"
  | .func => "func"
  | .libFunc => "libFunc"
  | .enumConst => "enumConst"

/-- A compact spelling of an expression's constructor, for the failure row. -/
def exprShape : TExpr → String
  | .ident n k _ => s!"ident {n} ({kindName k})"
  | .intConst v _ => s!"int {v}"
  | .strLit i _ => s!"strLit {i}"
  | .generic e _ => s!"generic ({exprShape e})"
  | .subscript b i _ => s!"subscript ({exprShape b}) ({exprShape i})"
  | .call c args _ _ => s!"call ({exprShape c}) [{args.length} args]"
  | .member _ r f _ _ _ _ => s!"member {r}.{f}"
  | .memberPtr _ _ f _ _ _ _ => s!"memberPtr {f}"
  | .postIncr e _ => s!"postIncr ({exprShape e})"
  | .postDecr e _ => s!"postDecr ({exprShape e})"
  | .compound _ _ => "compound"
  | .unary _ e _ => s!"unary ({exprShape e})"
  | .sizeofType _ => "sizeofType"
  | .sizeofExpr e _ => s!"sizeofExpr ({exprShape e})"
  | .cast _ e => s!"cast ({exprShape e})"
  | .binary _ a b _ => s!"binary ({exprShape a}) ({exprShape b})"
  | .cond c a b _ => s!"cond ({exprShape c}) ({exprShape a}) ({exprShape b})"
  | .condGNU c b _ => s!"condGNU ({exprShape c}) ({exprShape b})"
  | .assign _ l r _ => s!"assign ({exprShape l}) ({exprShape r})"
  | .comma l r _ => s!"comma ({exprShape l}) ({exprShape r})"
  | .stmtExpr _ _ _ => "stmtExpr"

/-- The argument list spelling used by the failure row. -/
def argsShape (args : List TExpr) : String :=
  String.intercalate ", " (args.map exprShape)

/-- The classification of a `seprintf` designator. The recorded unit includes
`seprintf.h`'s inline definition, so the call is a project function (`.func`);
a unit without that definition would reach the library signature (`.libFunc`). -/
def seprintfKind : TExpr → Option IdentKind
  | .ident "seprintf" .func _ => some .func
  | .ident "seprintf" .libFunc _ => some .libFunc
  | _ => none

/-! ## The row -/

/-- The `write_mapping` body's formatting-loop shape: one `for` loop, one
`seprintf` call in its body, six arguments (`pos`, `end`, the format string
literal, then `upper`, `lower`, `count`), and the format's interned bytes equal
to `"%lu %lu %lu\n"`. -/
def loopShape (f : TFunc) (strings : List (List Nat)) :
    Except String (String × IdentKind) := do
  let loops := stmtLoops walkFuel f.body
  if loops.length ≠ 1 then
    throw s!"expected exactly one for loop in write_mapping, found {loops.length}"
  let body := match loops with
    | [.forLoop _ _ _ b] => b
    | _ => .null
  let bodyCalls := stmtCalls walkFuel body
  let calls := bodyCalls.filterMap (fun p =>
    match seprintfKind p.1 with
    | some kind => some (kind, p.2)
    | none => none)
  if calls.length ≠ 1 then
    throw s!"expected exactly one seprintf call in the loop body, found {calls.length}; \
      calls [{String.intercalate "; " (bodyCalls.map (fun p => s!"{exprShape p.1} ({p.2.length} args)"))}]"
  let (kind, args) := match calls with
    | [(kind, args)] => (kind, args)
    | _ => (.func, [])
  -- The pinned format: `"%lu %lu %lu\n"`.
  let expectedFormat : List Nat := [37, 108, 117, 32, 37, 108, 117, 32, 37, 108, 117, 10]
  match args with
  | [.ident "pos" _ _, .ident "end" _ _, .strLit idx _,
     .memberPtr _ _ f1 _ _ _ _, .memberPtr _ _ f2 _ _ _ _,
     .memberPtr _ _ f3 _ _ _ _] =>
      match strings[idx]? with
      | none =>
          let observed := String.intercalate ";"
            (strings.map (fun bs => String.intercalate "," (bs.map toString)))
          throw s!"format string index {idx} does not resolve in typed.strings \
            ({strings.length} entries); strings=[{observed}]"
      | some bs =>
          if bs ≠ expectedFormat then
            throw s!"format string {idx} has bytes {bs}, expected {expectedFormat}"
          else if f1 = "upper" && f2 = "lower" && f3 = "count" then
            pure (s!"{f1},{f2},{f3}", kind)
          else
            throw s!"unexpected member fields {f1},{f2},{f3} (callee kind {kindName kind})"
  | _ => throw s!"unexpected seprintf arguments [{argsShape args}] (callee kind {kindName kind})"

end SerializationBodyRun

open Sealean.C.Source.Admission SerializationBodyRun in
def main (args : List String) : IO UInt32 := do
  let opts ←
    match parseOptions args with
    | .ok o => pure o
    | .error e =>
        IO.eprintln s!"{e}\n{usage}"
        IO.Process.exit 2
  let dumps ← requireOpt "--dumps" opts.dumps
  let source ← requireOpt "--source" opts.source
  let build ← requireOpt "--build" opts.build
  let astPath := s!"{dumps}/ast/idmapping.ast.txt"
  let layoutPath := s!"{dumps}/layout/idmapping.layout.txt"
  let astText ← match (← readFileOr astPath) with
    | .ok t => pure t
    | .error e => IO.eprintln s!"setup: {e}"; IO.Process.exit 2
  let layoutText ← match (← readFileOr layoutPath) with
    | .ok t => pure t
    | .error e => IO.eprintln s!"setup: {e}"; IO.Process.exit 2
  let roots : Sealean.C.Frontend.ClangImport.Roots := { source, build }
  match Sealean.C.Frontend.ClangImport.importUnit roots astText layoutText with
  | .error e =>
      IO.println s!"FAIL h2-write-mapping: import {e.construct} at \
        {e.position.file}:{e.position.line}:{e.position.col} {e.message}"
      return 1
  | .ok tu =>
      match buildProgramCtx [("idmapping", tu)] with
      | .error e =>
          IO.println s!"FAIL h2-write-mapping: program-context {e.construct} at \
            {fmtLoc e.loc} {e.reason}"
          return 1
      | .ok prog =>
          match checkTranslationUnit prog "idmapping" tu with
          | .error e =>
              IO.println s!"FAIL h2-write-mapping: type {e.construct} at \
                {fmtLoc e.loc} {e.reason}"
              return 1
          | .ok typed =>
              match typed.funcs.find? (fun f => f.name = "write_mapping") with
              | none =>
                  IO.println "FAIL h2-write-mapping: no write_mapping definition in the typed unit"
                  return 1
              | some f =>
                  match loopShape f typed.strings with
                  | .ok (fields, kind) =>
                      IO.println s!"info h2-write-mapping callee=seprintf kind={kindName kind} format=%lu %lu %lu\\n pos=pos end=end"
                      IO.println s!"PASS h2-write-mapping args={fields}"
                      return 0
                  | .error e =>
                      IO.println s!"FAIL h2-write-mapping: {e}"
                      return 1
