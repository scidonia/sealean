/-
  Driver for the excluded structural diagnostic rows of the frontend
  translation.

  usage: StructuralDiagnosticsRun.lean

  Reads the checked-in `.c.i` fixtures and exercises the public parser and
  translator entry points: named field-list and anonymous struct definitions
  keep stable details; dot member access keeps one stable detail on the
  expression, assignment lvalue, assignment lvalue to a call destination,
  statement and operand address-of, statement and inline post-increment
  routes; pointer depth, unknown struct tags,
  by-value struct objects, malformed layout registries and parser or direct
  Cabs `_Atomic` refusals keep their exact kind, construct, position and
  detail.

  Rows are `PASS <row>` or `FAIL <row>: <detail>`; the run ends with
  `N passed, M failed`. Exit status: 0 when every row passed, 1 on a row
  failure, 2 on a setup error.
-/
import Sealean.C.Frontend.Cabs
import Sealean.C.Frontend.Parser
import Sealean.C.Frontend.Translate
import Sealean.C.Source.Typing

open Sealean.C.Source
open Sealean.C.Frontend.Parser
open Sealean.C.Frontend.Lexer
open Sealean.C.Frontend.Translate

namespace StructuralDiagnosticsRun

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

private partial def readAll : List String → IO (Except String (List String))
  | [] => pure (.ok [])
  | path :: rest => do
    match (← readFileOr path) with
    | .error e => pure (.error e)
    | .ok text =>
      match (← readAll rest) with
      | .error e => pure (.error e)
      | .ok texts => pure (.ok (text :: texts))

/-! ## Kind names -/

private def errorKindName : TranslateErrorKind → String
  | .unsupportedConstruct => "unsupportedConstruct"
  | .typeError => "typeError"
  | .malformedUnit => "malformedUnit"

private def parseKindName : ParseErrorKind → String
  | .lexical => "lexical"
  | .unsupportedConstruct => "unsupportedConstruct"

/-! ## Assertion helpers -/

private def expectParseOk (inputPath src : String) :
    Except String translation_unit := do
  match parseUnit inputPath src with
  | .ok tu => pure tu
  | .error e =>
    throw s!"parse {parseKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"

private def checkTranslateError (wantConstruct wantFile wantDetail : String)
    (wantLine wantCol : Nat) (r : Except TranslateError Program) :
    Except String Unit :=
  match r with
  | .ok _ => .error "snippet translated instead of refusing"
  | .error e =>
    let observed :=
      s!"{errorKindName e.kind} {e.construct} at {e.file}:{e.line}:{e.col}"
    let wanted :=
      s!"unsupportedConstruct {wantConstruct} at {wantFile}:{wantLine}:{wantCol}"
    if errorKindName e.kind != "unsupportedConstruct" then
      .error s!"kind: observed {observed}, wanted {wanted}"
    else if e.construct != wantConstruct then
      .error s!"construct: observed {observed}, wanted {wanted}"
    else if e.file != wantFile || e.line != wantLine || e.col != wantCol then
      .error s!"position: observed {observed}, wanted {wanted}"
    else if e.detail != wantDetail then
      .error s!"detail: observed {e.detail}, wanted {wantDetail}"
    else .ok ()

private def checkParseError (wantConstruct wantFile : String)
    (wantLine wantCol : Nat) (r : Except ParseError translation_unit) :
    Except String Unit :=
  match r with
  | .ok _ => .error "snippet parsed instead of refusing"
  | .error e =>
    let observed :=
      s!"{parseKindName e.kind} {e.construct} at {e.file}:{e.line}:{e.col}"
    let wanted :=
      s!"unsupportedConstruct {wantConstruct} at {wantFile}:{wantLine}:{wantCol}"
    if parseKindName e.kind != "unsupportedConstruct" then
      .error s!"kind: observed {observed}, wanted {wanted}"
    else if e.construct != wantConstruct then
      .error s!"construct: observed {observed}, wanted {wanted}"
    else if e.file != wantFile || e.line != wantLine || e.col != wantCol then
      .error s!"position: observed {observed}, wanted {wanted}"
    else .ok ()

/-! ## Rows -/

private def translateRefusalRow (inputPath wantConstruct wantFile wantDetail :
    String) (wantLine wantCol : Nat) (src : String) : Except String Unit := do
  let tu ← expectParseOk inputPath src
  checkTranslateError wantConstruct wantFile wantDetail wantLine wantCol
    (translateUnit tu)

private def translateWithRefusalRow (L : LayoutRegistry)
    (inputPath wantConstruct wantFile wantDetail : String)
    (wantLine wantCol : Nat) (src : String) : Except String Unit := do
  let tu ← expectParseOk inputPath src
  checkTranslateError wantConstruct wantFile wantDetail wantLine wantCol
    (translateUnitWith L tu)

private def parseRefusalRow (inputPath wantConstruct wantFile : String)
    (wantLine wantCol : Nat) (src : String) : Except String Unit :=
  checkParseError wantConstruct wantFile wantLine wantCol
    (parseUnit inputPath src)

private def badSyncRegistry : LayoutRegistry :=
  LayoutRegistry.extend shippedRegistry (fun s =>
    if s = "sync_sem_t" then
      some (40, 8, [("limbs", 0, .array .u64 4), ("len", 34, .u32)])
    else none)

private def registryLayoutRow (src : String) : Except String Unit :=
  translateWithRefusalRow badSyncRegistry
    "structural-diagnostics/struct-layout.c" "TSpec_struct"
    "structural-diagnostics/struct-layout.c"
    "struct sync_sem_t: field len at offset 34 is not aligned to 4" 1 16 src

private def injectAtomicQual : translation_unit → Except String translation_unit
  | .TUnit [.EDecl_func (.FunDef loc attrs specs dcl body)] =>
    pure (.TUnit [.EDecl_func (.FunDef loc attrs
      { specs with type_qualifiers := specs.type_qualifiers ++ [.Q_Atomic] }
      dcl body)])
  | _ =>
    .error "atomic-base.c.i did not parse to a single function definition"

private def injectAtomicType : translation_unit → Except String translation_unit
  | .TUnit [.EDecl_func (.FunDef loc attrs specs dcl body)] =>
    let tn : type_name := .Type_name (.Attrs []) [] [] [] none
    pure (.TUnit [.EDecl_func (.FunDef loc attrs
      { specs with type_specifiers :=
          specs.type_specifiers ++ [.TSpec loc (.TSpec_Atomic tn)] }
      dcl body)])
  | _ =>
    .error "atomic-base.c.i did not parse to a single function definition"

private def atomicQualTranslateRow (src : String) : Except String Unit := do
  let tu ← expectParseOk "structural-diagnostics/atomic-base.c" src
  let injected ← injectAtomicQual tu
  checkTranslateError "Q_Atomic" "structural-diagnostics/atomic-base.c"
    "Q_Atomic" 1 1 (translateUnit injected)

private def atomicTypeTranslateRow (src : String) : Except String Unit := do
  let tu ← expectParseOk "structural-diagnostics/atomic-base.c" src
  let injected ← injectAtomicType tu
  checkTranslateError "TSpec_Atomic" "structural-diagnostics/atomic-base.c"
    "type specifier TSpec_Atomic" 1 1 (translateUnit injected)

end StructuralDiagnosticsRun

def main : IO UInt32 := do
  let fixturePaths :=
    [ "tests/frontend/structural-diagnostics/struct-definition.c.i",
      "tests/frontend/structural-diagnostics/anonymous-struct.c.i",
      "tests/frontend/refusal/memberof.c.i",
      "tests/frontend/structural-diagnostics/dot-member-expression.c.i",
      "tests/frontend/structural-diagnostics/dot-member-lvalue.c.i",
      "tests/frontend/structural-diagnostics/dot-member-address-statement.c.i",
      "tests/frontend/structural-diagnostics/dot-member-address-value.c.i",
      "tests/frontend/structural-diagnostics/dot-member-postincr.c.i",
      "tests/frontend/structural-diagnostics/dot-member-postincr-value.c.i",
      "tests/frontend/structural-diagnostics/dot-member-call-destination.c.i",
      "tests/frontend/refusal/ptr-depth2.c.i",
      "tests/frontend/refusal/struct-type.c.i",
      "tests/frontend/structural-diagnostics/struct-object.c.i",
      "tests/frontend/structural-diagnostics/struct-layout.c.i",
      "tests/parser/refusal/atomic-qual.c.i",
      "tests/parser/refusal/atomic-type.c.i",
      "tests/frontend/structural-diagnostics/atomic-base.c.i" ]
  match (← StructuralDiagnosticsRun.readAll fixturePaths) with
  | .error e =>
    IO.eprintln s!"setup: {e}"
    return 2
  | .ok [structDef, anonStruct, memberof, dotExpr, dotLvalue, dotAddrStmt,
         dotAddrValue, dotPostIncr, dotPostIncrValue, dotCallDest, ptrDepth,
         structTag, structObj, structLayout, atomicQual, atomicType,
         atomicBase] => do
    let mut t : StructuralDiagnosticsRun.Tally := {}
    let dotDetail := "dot member access is outside the admitted source subset"
    t ← StructuralDiagnosticsRun.pureRow t "struct-definition-detail"
      (StructuralDiagnosticsRun.translateRefusalRow
        "structural-diagnostics/struct-definition.c" "TSpec_struct"
        "structural-diagnostics/struct-definition.c"
        "struct definition is outside the admitted source subset" 1 16
        structDef)
    t ← StructuralDiagnosticsRun.pureRow t "anonymous-struct-detail"
      (StructuralDiagnosticsRun.translateRefusalRow
        "structural-diagnostics/anonymous-struct.c" "TSpec_struct"
        "structural-diagnostics/anonymous-struct.c"
        "anonymous struct is outside the admitted source subset" 1 16
        anonStruct)
    t ← StructuralDiagnosticsRun.pureRow t "dot-member-existing-statement"
      (StructuralDiagnosticsRun.translateRefusalRow
        "refusal/memberof.c" "CabsEmemberof" "refusal/memberof.c"
        dotDetail 1 24 memberof)
    t ← StructuralDiagnosticsRun.pureRow t "dot-member-expression"
      (StructuralDiagnosticsRun.translateRefusalRow
        "structural-diagnostics/dot-member-expression.c" "CabsEmemberof"
        "structural-diagnostics/dot-member-expression.c" dotDetail 1 35
        dotExpr)
    t ← StructuralDiagnosticsRun.pureRow t "dot-member-lvalue"
      (StructuralDiagnosticsRun.translateRefusalRow
        "structural-diagnostics/dot-member-lvalue.c" "CabsEmemberof"
        "structural-diagnostics/dot-member-lvalue.c" dotDetail 1 24 dotLvalue)
    t ← StructuralDiagnosticsRun.pureRow t "dot-member-address-statement"
      (StructuralDiagnosticsRun.translateRefusalRow
        "structural-diagnostics/dot-member-address-statement.c"
        "CabsEmemberof"
        "structural-diagnostics/dot-member-address-statement.c" dotDetail
        1 25 dotAddrStmt)
    t ← StructuralDiagnosticsRun.pureRow t "dot-member-address-value"
      (StructuralDiagnosticsRun.translateRefusalRow
        "structural-diagnostics/dot-member-address-value.c" "CabsEmemberof"
        "structural-diagnostics/dot-member-address-value.c" dotDetail 1 37
        dotAddrValue)
    t ← StructuralDiagnosticsRun.pureRow t "dot-member-postincr"
      (StructuralDiagnosticsRun.translateRefusalRow
        "structural-diagnostics/dot-member-postincr.c" "CabsEmemberof"
        "structural-diagnostics/dot-member-postincr.c" dotDetail 1 24
        dotPostIncr)
    t ← StructuralDiagnosticsRun.pureRow t "dot-member-postincr-value"
      (StructuralDiagnosticsRun.translateRefusalRow
        "structural-diagnostics/dot-member-postincr-value.c" "CabsEmemberof"
        "structural-diagnostics/dot-member-postincr-value.c" dotDetail 1 35
        dotPostIncrValue)
    t ← StructuralDiagnosticsRun.pureRow t "dot-member-call-destination"
      (StructuralDiagnosticsRun.translateRefusalRow
        "structural-diagnostics/dot-member-call-destination.c" "CabsEmemberof"
        "structural-diagnostics/dot-member-call-destination.c" dotDetail 2 24
        dotCallDest)
    t ← StructuralDiagnosticsRun.pureRow t "pointer-depth-detail"
      (StructuralDiagnosticsRun.translateRefusalRow
        "refusal/ptr-depth2.c" "PDecl" "refusal/ptr-depth2.c"
        "pointer depth two or more" 1 21 ptrDepth)
    t ← StructuralDiagnosticsRun.pureRow t "struct-tag-unknown-detail"
      (StructuralDiagnosticsRun.translateRefusalRow
        "refusal/struct-type.c" "TSpec_struct" "refusal/struct-type.c"
        "struct tag S is outside the layout registry" 1 16 structTag)
    t ← StructuralDiagnosticsRun.pureRow t "struct-object-byvalue"
      (StructuralDiagnosticsRun.translateRefusalRow
        "structural-diagnostics/struct-object.c" "Declaration_base"
        "structural-diagnostics/struct-object.c"
        "a struct-typed object declaration" 1 27 structObj)
    t ← StructuralDiagnosticsRun.pureRow t "registry-layout-detail"
      (StructuralDiagnosticsRun.registryLayoutRow structLayout)
    t ← StructuralDiagnosticsRun.pureRow t "atomic-qual-parse"
      (StructuralDiagnosticsRun.parseRefusalRow "refusal/atomic-qual.c"
        "Q_Atomic" "refusal/atomic-qual.c" 1 1 atomicQual)
    t ← StructuralDiagnosticsRun.pureRow t "atomic-type-parse"
      (StructuralDiagnosticsRun.parseRefusalRow "refusal/atomic-type.c"
        "TSpec_Atomic" "refusal/atomic-type.c" 1 1 atomicType)
    t ← StructuralDiagnosticsRun.pureRow t "atomic-qual-translate"
      (StructuralDiagnosticsRun.atomicQualTranslateRow atomicBase)
    t ← StructuralDiagnosticsRun.pureRow t "atomic-type-translate"
      (StructuralDiagnosticsRun.atomicTypeTranslateRow atomicBase)
    IO.println s!"{t.passed} passed, {t.failed} failed"
    return if t.failed = 0 then 0 else 1
  | .ok _ =>
    IO.eprintln "setup: unexpected fixture list"
    return 2
