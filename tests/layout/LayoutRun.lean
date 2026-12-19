/-
  Driver for the pinned layout-registry rows.

  Reads `tests/layout/slice.c.i`, parses it, and runs the seven rows:
  `pinned-slice` translates the slice with `syncSemRegistry` and checks the
  program and its field loads and `offsetof`; `shipped-control` requires the
  shipped registry to refuse `sync_sem_t`; `wrong-offset-named` and
  `wrong-size-named` require the inconsistent layouts and wrong `offsetof`
  offset/size to be refused by name; `layoutOK-negatives` checks the three
  malformed layouts and the accepted supplied layout; `registries-coexist`
  checks the shipped table is unchanged and the two supplied registries are
  independent; `default-compat` checks the shipped `checkExpr` field-load
  example.

  Rows print `PASS <row>` or `FAIL <row>: <detail>`; the run ends with
  `N passed, M failed`. Exit status: 0 every row passed, 1 a row failure,
  2 a usage or setup error.
-/
import Sealean.C.Frontend.Parser
import Sealean.C.Frontend.Translate
import Sealean.C.Source.Typing
import LayoutFixture

open Sealean.C.Source
open Sealean.C.Frontend.Parser
open Sealean.C.Frontend.Translate

namespace LayoutRun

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

private def slicePath : String := "tests/layout/slice.c.i"

private def withSlice (parsed : Except String translation_unit)
    (f : translation_unit → Except String Unit) : Except String Unit :=
  match parsed with
  | .error e => .error s!"parse failed: {e}"
  | .ok tu => f tu

private def expectContains (what : String) (s : String)
    (needles : List String) : Except String Unit :=
  match needles.find? (fun n => !(s.contains n)) with
  | some missing => .error s!"{what}: detail does not name '{missing}': {s}"
  | none => .ok ()

private def expectRefusal (what : String) (res : Except TranslateError Program)
    (construct : String) (needles : List String) : Except String Unit :=
  match res with
  | .ok _ => .error s!"{what}: expected refusal, translated successfully"
  | .error e =>
    if e.kind != .unsupportedConstruct || e.construct != construct then
      .error s!"{what}: got kind={repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}, expected unsupportedConstruct {construct}"
    else
      expectContains what e.detail needles

private def expectExactDetail (what : String) (got expected : String) :
    Except String Unit :=
  if got = expected then .ok ()
  else .error s!"{what}: detail {repr got} differs from {repr expected}"

private def expectExactRefusal (what : String) (res : Except TranslateError Program)
    (construct detail : String) : Except String Unit :=
  match res with
  | .ok _ => .error s!"{what}: expected refusal, translated successfully"
  | .error e =>
    if e.kind != .unsupportedConstruct || e.construct != construct then
      .error s!"{what}: got kind={repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}, expected unsupportedConstruct {construct}"
    else
      expectExactDetail what e.detail detail

private def expectExactInferRefusal (what : String) (L : LayoutRegistry) (u : UExpr)
    (detail : String) : Except String Unit :=
  match inferExprWith L [] u with
  | .ok _ => .error s!"{what}: expected inference error, got ok"
  | .error msg => expectExactDetail what msg detail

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
  | .assign _ e => exprHas p e
  | .ite c t e => exprHas p c || stmtHas p t || stmtHas p e
  | .loop c body => exprHas p c || stmtHas p body
  | .ret none => false
  | .ret (some e) => exprHas p e
  | .call _ args _ => args.any (exprHas p)
  | .externCall _ args _ => args.any (exprHas p)

private def programHas (p : SExpr → Bool) (prog : Program) : Bool :=
  prog.funcs.any (fun f => stmtHas p f.body)

/-! ## Rows -/

private def pinnedSliceRow (tu : translation_unit) : Except String Unit := do
  let p ←
    match translateUnitWith syncSemRegistry tu with
    | .ok p => pure p
    | .error e =>
      throw s!"translate {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}: {e.detail}"
  if p != syncReadProg then
    throw s!"translated program differs from syncReadProg: {repr p}"
  if !checkProgramWith syncSemRegistry syncReadProg then
    throw "checkProgramWith syncSemRegistry syncReadProg is false"
  let limbs := programHas (fun e => match e with
    | .fieldLoad _ "limbs" 0 (.array .u64 4) => true
    | _ => false) syncReadProg
  let len := programHas (fun e => match e with
    | .fieldLoad _ "len" 32 .u32 => true
    | _ => false) syncReadProg
  let off := programHas (fun e => match e with
    | .offsetofField (.struct "sync_sem_t" 40 8) "len" 32 => true
    | _ => false) syncReadProg
  if !limbs then
    throw "term lacks field load limbs at offset 0 with type .array .u64 4"
  if !len then
    throw "term lacks field load len at offset 32 with type .u32"
  if !off then
    throw "term lacks offsetof sync_sem_t.len at offset 32"

private def shippedControlRow (tu : translation_unit) : Except String Unit := do
  expectRefusal "translateUnit" (translateUnit tu) "TSpec_struct" ["sync_sem_t"]
  expectRefusal "translateUnitWith structInfo" (translateUnitWith structInfo tu)
    "TSpec_struct" ["sync_sem_t"]

private def wrongOffsetRegistry : LayoutRegistry :=
  fun s =>
    if s = "sync_sem_t" then
      some (40, 8, [("limbs", 0, .array .u64 4), ("len", 34, .u32)])
    else none

private def wrongOffsetRow (tu : translation_unit) : Except String Unit := do
  expectExactRefusal "translateUnitWith wrong-offset registry"
    (translateUnitWith wrongOffsetRegistry tu)
    "TSpec_struct" "struct sync_sem_t: field len at offset 34 is not aligned to 4"
  expectExactInferRefusal "inferExprWith wrong offset" syncSemRegistry
    (.offsetofField (.struct "sync_sem_t" 40 8) "len" 34)
    "offsetof of field len in struct sync_sem_t has offset 34, registry records 32"

private def wrongSizeRegistry : LayoutRegistry :=
  fun s =>
    if s = "sync_sem_t" then some (36, 8, syncSemFields) else none

private def wrongSizeRow (tu : translation_unit) : Except String Unit := do
  expectExactRefusal "translateUnitWith wrong-size registry"
    (translateUnitWith wrongSizeRegistry tu)
    "TSpec_struct" "struct sync_sem_t: size 36 is not a multiple of alignment 8"
  expectExactInferRefusal "inferExprWith wrong size" syncSemRegistry
    (.offsetofField (.struct "sync_sem_t" 36 8) "len" 32)
    "offsetof base struct sync_sem_t size 36 align 8 disagrees with registry size 40 align 8"

private def layoutOKNegativesRow : Except String Unit := do
  if layoutOK 24 8 [("limbs", 16, .array .u64 2)] then
    throw "out-of-bounds layout accepted"
  if layoutOK 16 8 [("x", 4, .u64)] then
    throw "misaligned layout accepted"
  if layoutOK 36 8 [("limbs", 0, .array .u64 4)] then
    throw "non-multiple size layout accepted"
  if !layoutOK 40 8 syncSemFields then
    throw "syncSemFields layout rejected"

private def registriesCoexistRow : Except String Unit := do
  if !(structInfo "sync_sem_t").isNone then
    throw "shipped structInfo has a sync_sem_t entry"
  if structInfo "Wal" != some (144, 8, walFields) then
    throw s!"shipped Wal entry differs: {repr (structInfo "Wal")}"
  if !checkProgramWith syncSemRegistry syncReadProg then
    throw "syncSemRegistry rejects syncReadProg"
  if checkProgramWith structInfo syncReadProg then
    throw "shipped structInfo accepts syncReadProg"
  if checkProgramWith altSemRegistry syncReadProg then
    throw "altSemRegistry accepts syncReadProg"
  let syncEntry := syncSemRegistry "sync_sem_t"
  let altEntry := altSemRegistry "sync_sem_t"
  if syncEntry != some (40, 8, syncSemFields) then
    throw s!"syncSemRegistry entry differs: {repr syncEntry}"
  if altEntry != some (24, 8, altSemFields) then
    throw s!"altSemRegistry entry differs: {repr altEntry}"
  if syncEntry == altEntry then
    throw "syncSemRegistry and altSemRegistry entries are not distinct"

private def defaultCompatRow : Except String Unit := do
  if !checkExpr [("pWal", .ptr (.struct "Wal" 144 8))]
      (.fieldLoad (.var "pWal" (.ptr (.struct "Wal" 144 8))) "szPage" 56 .u32) then
    throw "shipped checkExpr rejected the Wal szPage field load"

/-! ## Entry point -/

private def usage : String := "usage: LayoutRun.lean [--help]"

private def runAll : IO UInt32 := do
  let srcR ← readFileOr slicePath
  match srcR with
  | .error e =>
    IO.eprintln s!"setup: {e}"
    return 2
  | .ok src =>
    let parsed : Except String translation_unit :=
      match parseUnit slicePath src with
      | .ok tu => .ok tu
      | .error e =>
        .error s!"parse {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
    let mut t : Tally := {}
    t ← pureRow t "pinned-slice" (withSlice parsed pinnedSliceRow)
    t ← pureRow t "shipped-control" (withSlice parsed shippedControlRow)
    t ← pureRow t "wrong-offset-named" (withSlice parsed wrongOffsetRow)
    t ← pureRow t "wrong-size-named" (withSlice parsed wrongSizeRow)
    t ← pureRow t "layoutOK-negatives" layoutOKNegativesRow
    t ← pureRow t "registries-coexist" registriesCoexistRow
    t ← pureRow t "default-compat" defaultCompatRow
    IO.println s!"{t.passed} passed, {t.failed} failed"
    return if t.failed = 0 then 0 else 1

end LayoutRun

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => LayoutRun.runAll
  | ["--help"] =>
    IO.println LayoutRun.usage
    return 0
  | _ =>
    IO.eprintln LayoutRun.usage
    return 2
