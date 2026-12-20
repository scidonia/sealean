/-
  Driver for the pinned field-store and field-address rows.

  Reads the fixtures under `tests/frontend/field-store/`, parses them, and
  runs the ten rows: `positive-field-store` and `positive-field-address`
  translate the shipped-registry fixtures to their pinned programs and check
  them; `sync-slice` translates the `sync_sem_t` slice under `syncSemRegistry`,
  compares the emitted program, checks it, and locates the index-0 field store
  lvalue and field address node; `shipped-control` requires the shipped
  registry to refuse `sync_sem_t`; `unknown-field-store` and
  `unknown-field-address` require the inference refusal to name the field, the
  struct and the layout registry; `mutation-control` changes the first store
  right-hand side in memory and requires a changed, checked, different term;
  `integral-field-for-update` translates the integral-field `for`-clause
  post-increment update under `syncSemRegistry`, checks it, and requires exact
  equality with the pinned program binding the field store to the update
  position; `pointer-field-inc-refusal`
  requires the pointer-typed field statement post-increment to be refused at
  inference by the pointer-compound rule; `fixtures-readonly` requires all
  seven fixture files to be unchanged during the run.

  Rows print `PASS <row>` or `FAIL <row>: <detail>`; the run ends with
  `N passed, M failed`. Exit status: 0 every row passed, 1 a row failure,
  2 a usage or setup error.
-/
import Sealean.C.Frontend.Parser
import Sealean.C.Frontend.Translate
import Sealean.C.Source.Typing
import FieldStoreFixture

open Sealean.C.Source
open Sealean.C.Frontend.Parser
open Sealean.C.Frontend.Translate

namespace FieldStoreRun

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

/-! ## Helpers -/

private def fixtureDir : String := "tests/frontend/field-store"

private def storePath : String := s!"{fixtureDir}/field-store.c.i"
private def addrPath : String := s!"{fixtureDir}/field-address.c.i"
private def slicePath : String := s!"{fixtureDir}/slice.c.i"
private def unknownStorePath : String := s!"{fixtureDir}/unknown-field-store.c.i"
private def unknownAddrPath : String := s!"{fixtureDir}/unknown-field-address.c.i"
private def forUpdatePath : String := s!"{fixtureDir}/for-update.c.i"
private def pointerIncPath : String := s!"{fixtureDir}/pointer-field-inc.c.i"

private def fixturePaths : List String :=
  [storePath, addrPath, slicePath, unknownStorePath, unknownAddrPath,
    forUpdatePath, pointerIncPath]

private def parseFixture (path src : String) :
    Except String translation_unit :=
  match parseUnit path src with
  | .ok tu => .ok tu
  | .error e =>
    .error s!"parse {path}: {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"

private def withUnit (parsed : Except String translation_unit)
    (f : translation_unit → Except String Unit) : Except String Unit :=
  match parsed with
  | .error e => .error e
  | .ok tu => f tu

private def expectContains (what : String) (s : String)
    (needles : List String) : Except String Unit :=
  match needles.find? (fun n => !(s.contains n)) with
  | some missing => .error s!"{what}: detail does not name '{missing}': {s}"
  | none => .ok ()

private def expectTranslateOk (what : String) (res : Except TranslateError Program) :
    Except String Program :=
  match res with
  | .ok p => .ok p
  | .error e =>
    .error s!"{what}: translation failed kind={repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}: {e.detail}"

private def expectRefusal (what : String) (res : Except TranslateError Program)
    (construct : String) (needles : List String) : Except String Unit :=
  match res with
  | .ok _ => .error s!"{what}: expected refusal, translated successfully"
  | .error e =>
    if e.kind != .unsupportedConstruct || e.construct != construct then
      .error s!"{what}: got kind={repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}, expected unsupportedConstruct {construct}"
    else
      expectContains what e.detail needles

private def expectTypeErrorInfer (what : String) (res : Except TranslateError Program)
    (needles : List String) : Except String Unit :=
  match res with
  | .ok _ => .error s!"{what}: expected type error, translated successfully"
  | .error e =>
    if e.kind != .typeError || e.construct != "inferProgram" then
      .error s!"{what}: got kind={repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}, expected typeError inferProgram"
    else
      expectContains what e.detail needles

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

private def lvalueHas (p : SExpr → Bool) : SLValue → Bool
  | .var _ _ => false
  | .index a i _ => exprHas p a || exprHas p i

private partial def stmtHas (pe : SExpr → Bool) (plv : SLValue → Bool) : SStmt → Bool
  | .skip => false
  | .seq a b => stmtHas pe plv a || stmtHas pe plv b
  | .decl _ _ e => exprHas pe e
  | .declCell _ _ => false
  | .declArray _ _ _ init =>
      match init with
      | none => false
      | some xs => xs.any (exprHas pe)
  | .block body => stmtHas pe plv body
  | .assign lv e => plv lv || exprHas pe e
  | .ite c t e => exprHas pe c || stmtHas pe plv t || stmtHas pe plv e
  | .loop c body => exprHas pe c || stmtHas pe plv body
  | .ret none => false
  | .ret (some e) => exprHas pe e
  | .call _ args _ => args.any (exprHas pe)
  | .externCall _ args _ => args.any (exprHas pe)

private def programHasExpr (p : SExpr → Bool) (prog : Program) : Bool :=
  prog.funcs.any (fun f => stmtHas p (fun _ => false) f.body)

private def programHasLValue (p : SLValue → Bool) (prog : Program) : Bool :=
  prog.funcs.any (fun f => stmtHas (fun _ => false) p f.body)

/-- The typed program of `for-update.c.i`: `count` assigns `i = 0`, loops
while `sem->len < 1`, and runs the empty body followed by the field store
update `sem->len++` in the loop's post position. -/
private def fieldForUpdateProg : Program where
  funcs :=
    [ { name := "count", ret := .void,
        params := [("sem", semTy), ("i", .u32)],
        body := .seq
          (.seq
            (.assign (.var "i" .u32) (.num 0 .int))
            (.loop
              (.cmp .lt (.fieldLoad (.var "sem" semTy) "len" 32 .u32)
                (.num 1 .int))
              (.seq
                .skip
                (.assign lenLValue
                  (.arith .add lenLValue.toExpr (.num 1 .int) .u32)))))
          (.ret none) } ]

/-! ## Rows -/

private def positiveFieldStoreRow (tu : translation_unit) : Except String Unit := do
  let p ← expectTranslateOk "translateUnit field-store.c.i" (translateUnit tu)
  if p != shippedFieldStoreProg then
    throw s!"translated program differs from shippedFieldStoreProg: {repr p}"
  if !checkProgram p then
    throw "checkProgram of the translated field-store program is false"

private def positiveFieldAddressRow (tu : translation_unit) : Except String Unit := do
  let p ← expectTranslateOk "translateUnit field-address.c.i" (translateUnit tu)
  if p != shippedFieldAddrProg then
    throw s!"translated program differs from shippedFieldAddrProg: {repr p}"
  if !checkProgram p then
    throw "checkProgram of the translated field-address program is false"

private def syncSliceRow (tu : translation_unit) : Except String Unit := do
  let p ← expectTranslateOk "translateUnitWith syncSemRegistry slice.c.i"
    (translateUnitWith syncSemRegistry tu)
  if p != fieldStoreProg then
    throw s!"translated program differs from fieldStoreProg: {repr p}"
  if !checkProgramWith syncSemRegistry p then
    throw "checkProgramWith syncSemRegistry of the translated slice is false"
  if !checkProgramWith syncSemRegistry fieldStoreProg then
    throw "checkProgramWith syncSemRegistry fieldStoreProg is false"
  let lv := programHasLValue (fun lv => match lv with
    | .index (.addrOfField _ "len" 32 (.ptr .u32)) (.num 0 .int) .u32 => true
    | _ => false) p
  let addr := programHasExpr (fun e => match e with
    | .addrOfField _ "len" 32 (.ptr .u32) => true
    | _ => false) p
  if !lv then
    throw "term lacks the index-0 field store lvalue over addrOfField len at offset 32"
  if !addr then
    throw "term lacks the addrOfField len node at offset 32 with pointer-to-u32 type"

private def shippedControlRow (tu : translation_unit) : Except String Unit := do
  expectRefusal "translateUnit slice.c.i" (translateUnit tu) "TSpec_struct" ["sync_sem_t"]

private def unknownFieldStoreRow (tu : translation_unit) : Except String Unit := do
  expectTypeErrorInfer "translateUnitWith syncSemRegistry unknown-field-store.c.i"
    (translateUnitWith syncSemRegistry tu) ["missing", "sync_sem_t", "layout registry"]

private def unknownFieldAddressRow (tu : translation_unit) : Except String Unit := do
  expectTypeErrorInfer "translateUnitWith syncSemRegistry unknown-field-address.c.i"
    (translateUnitWith syncSemRegistry tu) ["missing", "sync_sem_t", "layout registry"]

private def mutationControlRow (src : String) : Except String Unit := do
  let mutated := src.replace "sem->len = n;" "sem->len = 0;"
  if mutated = src then
    throw "mutation did not change the slice bytes"
  let tu ← parseFixture slicePath mutated
  let p ← expectTranslateOk "translateUnitWith syncSemRegistry mutated slice"
    (translateUnitWith syncSemRegistry tu)
  if !checkProgramWith syncSemRegistry p then
    throw "checkProgramWith syncSemRegistry of the mutated program is false"
  if p != mutatedFieldStoreProg then
    throw s!"mutated program differs from mutatedFieldStoreProg: {repr p}"
  if p == fieldStoreProg then
    throw "mutated program equals the unmutated fieldStoreProg"

private def integralFieldForUpdateRow (tu : translation_unit) : Except String Unit := do
  let p ← expectTranslateOk "translateUnitWith syncSemRegistry for-update.c.i"
    (translateUnitWith syncSemRegistry tu)
  if !checkProgramWith syncSemRegistry p then
    throw "checkProgramWith syncSemRegistry of the translated for-update program is false"
  if p != fieldForUpdateProg then
    throw s!"translated program differs from fieldForUpdateProg: {repr p}"

private def pointerFieldIncRefusalRow (tu : translation_unit) : Except String Unit := do
  expectTypeErrorInfer "translateUnit pointer-field-inc.c.i" (translateUnit tu)
    ["compound assignment on a pointer requires a variable and a literal index"]

private def fixturesReadonlyRow (snapshot : List (String × String)) :
    IO (Except String Unit) := do
  for (path, before) in snapshot do
    match ← readFileOr path with
    | .error e => return .error e
    | .ok after =>
      if after != before then
        return .error s!"fixture {path} changed during the run"
  return .ok ()

/-! ## Entry point -/

private def usage : String := "usage: FieldStoreRun.lean [--help]"

private def runAll : IO UInt32 := do
  let mut snapshot : List (String × String) := []
  for path in fixturePaths do
    match ← readFileOr path with
    | .error e =>
      IO.eprintln s!"setup: {e}"
      return 2
    | .ok content => snapshot := snapshot ++ [(path, content)]
  let contents (path : String) : String :=
    match snapshot.find? (fun p => p.1 = path) with
    | some p => p.2
    | none => ""
  let parsedStore := parseFixture storePath (contents storePath)
  let parsedAddr := parseFixture addrPath (contents addrPath)
  let parsedSlice := parseFixture slicePath (contents slicePath)
  let parsedUnknownStore := parseFixture unknownStorePath (contents unknownStorePath)
  let parsedUnknownAddr := parseFixture unknownAddrPath (contents unknownAddrPath)
  let parsedForUpdate := parseFixture forUpdatePath (contents forUpdatePath)
  let parsedPointerInc := parseFixture pointerIncPath (contents pointerIncPath)
  let mut t : Tally := {}
  t ← pureRow t "positive-field-store" (withUnit parsedStore positiveFieldStoreRow)
  t ← pureRow t "positive-field-address" (withUnit parsedAddr positiveFieldAddressRow)
  t ← pureRow t "sync-slice" (withUnit parsedSlice syncSliceRow)
  t ← pureRow t "shipped-control" (withUnit parsedSlice shippedControlRow)
  t ← pureRow t "unknown-field-store" (withUnit parsedUnknownStore unknownFieldStoreRow)
  t ← pureRow t "unknown-field-address" (withUnit parsedUnknownAddr unknownFieldAddressRow)
  match ← readFileOr slicePath with
  | .ok src => t ← pureRow t "mutation-control" (mutationControlRow src)
  | .error e => t ← pureRow t "mutation-control" (.error e)
  t ← pureRow t "integral-field-for-update" (withUnit parsedForUpdate integralFieldForUpdateRow)
  t ← pureRow t "pointer-field-inc-refusal" (withUnit parsedPointerInc pointerFieldIncRefusalRow)
  t ← pureRow t "fixtures-readonly" (← fixturesReadonlyRow snapshot)
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed = 0 then 0 else 1

end FieldStoreRun

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => FieldStoreRun.runAll
  | ["--help"] =>
    IO.println FieldStoreRun.usage
    return 0
  | _ =>
    IO.eprintln FieldStoreRun.usage
    return 2
