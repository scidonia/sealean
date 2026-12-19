/-
  Driver for the pinned-slice behavior rows.

  Reads the fixtures under `tests/source-slice/fixtures/` and the existing
  `tests/frontend/field-store/slice.c.i`, then runs the eighteen behavior rows
  covering the generated `SliceA`/`SliceB`/`FieldStoreSlice` declarations, the
  `readPinnedSlice` API, the named missing-item and mutation refusals, the
  field-store source-map probe, the macro non-invocation and prelude-input
  rows, and fixture read-only behavior.
  Rows print `PASS <row>` or `FAIL <row>: <detail>`; the run ends with
  `N passed, M failed`. Exit status: 0 every row passed, 1 a row failure,
  2 a usage or setup error.
-/
import Sealean.C.Source.PinnedSlice
import FieldStoreFixture
import SliceFixtures

open Sealean.C.Source

namespace SliceRun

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

/-! ## Fixture paths -/

private def fixtureDir : String := "tests/source-slice/fixtures"

private def sliceAPath : String := s!"{fixtureDir}/slice_a.c.i"
private def sliceBPath : String := s!"{fixtureDir}/slice_b.c.i"
private def missingFunctionPath : String := s!"{fixtureDir}/missing_function.c.i"
private def missingTypePath : String := s!"{fixtureDir}/missing_type.c.i"
private def missingMacroPath : String := s!"{fixtureDir}/missing_macro.c.i"
private def missingLayoutPath : String := s!"{fixtureDir}/missing_layout.c.i"
private def fieldStorePath : String := "tests/frontend/field-store/slice.c.i"
private def macroNoninvokePath : String := s!"{fixtureDir}/macro_noninvoke.c.i"
private def preludePath : String := s!"{fixtureDir}/prelude_slice.c.i"

private def fixturePaths : List String :=
  [sliceAPath, sliceBPath, missingFunctionPath, missingTypePath,
    missingMacroPath, missingLayoutPath, fieldStorePath, macroNoninvokePath,
    preludePath]

/-! ## Expected typed programs -/

private def sliceAProg : Program where
  funcs :=
    [ { name := "entry", ret := .u64, params := [("n", .u64)],
        body := .ret (some
          (.arith .add (.var "n" .u64) (.num 1 .int) .u64)) } ]

private def sliceAMutantProg : Program where
  funcs :=
    [ { name := "entry", ret := .u64, params := [("n", .u64)],
        body := .ret (some
          (.arith .add (.var "n" .u64) (.num 2 .int) .u64)) } ]

private def sliceBProg : Program where
  funcs :=
    [ { name := "entry", ret := .u64, params := [("n", .u64)],
        body := .ret (some
          (.arith .add
            (.arith .add (.var "n" .u64) (.var "n" .u64) .u64)
            (.num 1 .int) .u64)) } ]

private def sliceBMutantProg : Program where
  funcs :=
    [ { name := "entry", ret := .u64, params := [("n", .u64)],
        body := .ret (some
          (.arith .add
            (.arith .add (.var "n" .u64) (.var "n" .u64) .u64)
            (.num 2 .int) .u64)) } ]

private def macroNoninvokeProg : Program where
  funcs :=
    [ { name := "entry", ret := .u64, params := [("x", .u64)],
        body := .ret (some (.var "x" .u64)) } ]

private def macroNoninvokeMutantProg : Program where
  funcs :=
    [ { name := "entry", ret := .u64, params := [("x", .u64)],
        body := .ret (some
          (.arith .add (.var "x" .u64) (.num 1 .int) .u64)) } ]

/-! ## Request and result helpers -/

private def sliceAInputs : SliceInputs where
  prelude := ""
  types := [SliceType.mk "uint64_t" "unsigned long"]
  macros := []
  layout := sliceLayout

private def sliceBInputs : SliceInputs where
  prelude := ""
  types := [SliceType.mk "uint64_t" "unsigned long"]
  macros := [SliceMacro.mk "TWICE" ["x"] "((x) + (x))"]
  layout := sliceLayout

private def missingTypeInputs : SliceInputs where
  prelude := ""
  types := []
  macros := []
  layout := sliceLayout

private def missingMacroInputs : SliceInputs where
  prelude := ""
  types := [SliceType.mk "uint64_t" "unsigned long"]
  macros := []
  layout := sliceLayout

private def missingLayoutInputs : SliceInputs where
  prelude := ""
  types := [SliceType.mk "uint32_t" "unsigned int"]
  macros := []
  layout := sliceLayout

private def fieldStoreInputs : SliceInputs where
  prelude := ""
  types := []
  macros := []
  layout := syncSemRegistry

private def macroNoninvokeInputs : SliceInputs where
  prelude := ""
  types := []
  macros := [SliceMacro.mk "F" ["a"] "((a) + (a))"]
  layout := sliceLayout

private def preludeInputs : SliceInputs where
  prelude := "typedef unsigned long u64p;\n"
  types := []
  macros := []
  layout := sliceLayout

private def sliceAValidMutation : SliceMutation :=
  SliceMutation.mk "return n + 1;" "return n + 2;"

private def sliceBValidMutation : SliceMutation :=
  SliceMutation.mk "return TWICE(n) + 1;" "return TWICE(n) + 2;"

private def fieldStoreValidMutation : SliceMutation :=
  SliceMutation.mk "sem->len = n;" "sem->len = 0;"

private def macroNoninvokeValidMutation : SliceMutation :=
  SliceMutation.mk "return x;" "return x + 1;"

private def preludeValidMutation : SliceMutation :=
  SliceMutation.mk "return n + 1;" "return n + 2;"

private def requestOf (entry : String) (sig : List STy × STy)
    (inputs : SliceInputs) (mutation : SliceMutation)
    (file src : String) : PinnedSliceRequest where
  entry := entry
  sig := sig
  inputs := inputs
  mutation := mutation
  file := file
  src := src

private def expectOk (what : String) (res : Except SliceError PinnedSliceResult) :
    Except String PinnedSliceResult :=
  match res with
  | .ok r => .ok r
  | .error e =>
      .error s!"{what}: expected success, got kind={repr e.kind} name={e.name} detail={e.detail}"

private def expectErr (what : String) (res : Except SliceError PinnedSliceResult) :
    Except String SliceError :=
  match res with
  | .ok _ => .error s!"{what}: expected refusal, succeeded"
  | .error e => .ok e

private def checkError (what : String) (res : Except SliceError PinnedSliceResult)
    (kind : SliceErrorKind) (name? : Option String) (detail : String) :
    Except String SliceError := do
  let e ← expectErr what res
  if e.kind != kind then
    throw s!"{what}: kind {repr e.kind}, expected {repr kind}"
  match name? with
  | some expectedName =>
      if e.name != expectedName then
        throw s!"{what}: name '{e.name}', expected '{expectedName}'"
  | none => pure ()
  if e.detail != detail then
    throw s!"{what}: detail '{e.detail}', expected '{detail}'"
  pure e

private def expectProgram (what : String) (actual expected : Program) :
    Except String Unit :=
  if actual == expected then
    .ok ()
  else
    .error s!"{what}: program differs: got {repr actual}, expected {repr expected}"

private def expectContains (what : String) (s : String)
    (needles : List String) : Except String Unit :=
  match needles.find? (fun n => !(s.contains n)) with
  | some missing => .error s!"{what}: detail does not name '{missing}': {s}"
  | none => .ok ()

private def expectFunctionNames (what : String) (p : Program) : Except String Unit :=
  let names := p.funcs.map (fun f => f.name)
  if names == ["entry"] then
    .ok ()
  else
    .error s!"{what}: function names {repr names}, expected [\"entry\"]"

/-! ## Rows -/

private def ps1SliceARow : Except String Unit := do
  expectProgram "SliceA" SliceA sliceAProg
  expectProgram "SliceA_mutant" SliceA_mutant sliceAMutantProg
  expectFunctionNames "SliceA" SliceA
  expectFunctionNames "SliceA_mutant" SliceA_mutant
  if !checkProgramWith sliceLayout SliceA then
    throw "checkProgramWith sliceLayout SliceA is false"
  if !checkProgramWith sliceLayout SliceA_mutant then
    throw "checkProgramWith sliceLayout SliceA_mutant is false"
  if SliceA == SliceA_mutant then
    throw "SliceA equals SliceA_mutant"

private def ps1SliceBRow : Except String Unit := do
  expectProgram "SliceB" SliceB sliceBProg
  expectProgram "SliceB_mutant" SliceB_mutant sliceBMutantProg
  expectFunctionNames "SliceB" SliceB
  expectFunctionNames "SliceB_mutant" SliceB_mutant
  if !checkProgramWith sliceLayout SliceB then
    throw "checkProgramWith sliceLayout SliceB is false"
  if !checkProgramWith sliceLayout SliceB_mutant then
    throw "checkProgramWith sliceLayout SliceB_mutant is false"
  if SliceB == SliceB_mutant then
    throw "SliceB equals SliceB_mutant"

private def ps1DistinctProgramsRow : Except String Unit := do
  if SliceA == SliceB then
    throw "SliceA and SliceB emitted the same Program"
  if !checkProgramWith sliceLayout SliceA then
    throw "checkProgramWith sliceLayout SliceA is false"
  if !checkProgramWith sliceLayout SliceB then
    throw "checkProgramWith sliceLayout SliceB is false"

private def ps1ApiSliceARow (src : String) : Except String Unit := do
  let req := requestOf "entry" ([.u64], .u64) sliceAInputs
    sliceAValidMutation "source-slice/slice_a.c" src
  let r ← expectOk "readPinnedSlice slice_a" (readPinnedSlice req)
  expectProgram "slice_a api program" r.program sliceAProg
  expectProgram "slice_a api mutant" r.mutant sliceAMutantProg
  if r.program == r.mutant then
    throw "slice_a api program equals mutant"
  if !checkProgramWith sliceLayout r.program then
    throw "slice_a api program does not check under sliceLayout"
  if !checkProgramWith sliceLayout r.mutant then
    throw "slice_a api mutant does not check under sliceLayout"

private def ps1ApiSliceBRow (src : String) : Except String Unit := do
  let req := requestOf "entry" ([.u64], .u64) sliceBInputs
    sliceBValidMutation "source-slice/slice_b.c" src
  let r ← expectOk "readPinnedSlice slice_b" (readPinnedSlice req)
  expectProgram "slice_b api program" r.program sliceBProg
  expectProgram "slice_b api mutant" r.mutant sliceBMutantProg
  if r.program == r.mutant then
    throw "slice_b api program equals mutant"
  if !checkProgramWith sliceLayout r.program then
    throw "slice_b api program does not check under sliceLayout"
  if !checkProgramWith sliceLayout r.mutant then
    throw "slice_b api mutant does not check under sliceLayout"

private def ps2MissingFunctionRow (src : String) : Except String Unit := do
  let req := requestOf "entry" ([.u64], .u64) sliceAInputs
    (SliceMutation.mk "return n;" "return n + 1;")
    "source-slice/missing_function.c" src
  let _ ← checkError "missing function" (readPinnedSlice req)
    .missingFunction (some "entry") "missing function 'entry'"
  pure ()

private def ps3MissingTypeRow (src : String) : Except String Unit := do
  let req := requestOf "entry" ([.u32], .u32) missingTypeInputs
    (SliceMutation.mk "return n;" "return n + 1;")
    "source-slice/missing_type.c" src
  let _ ← checkError "missing type" (readPinnedSlice req)
    .missingType (some "__cerbty_uint32_t") "missing type '__cerbty_uint32_t'"
  pure ()

private def ps4MissingMacroRow (src : String) : Except String Unit := do
  let req := requestOf "entry" ([.u64], .u64) missingMacroInputs
    (SliceMutation.mk "return SCALE(n);" "return SCALE(n) + 1;")
    "source-slice/missing_macro.c" src
  let _ ← checkError "missing macro" (readPinnedSlice req)
    .missingMacro (some "SCALE") "missing macro 'SCALE'"
  pure ()

private def ps5MissingLayoutRow (src : String) : Except String Unit := do
  let sig : List STy × STy :=
    ([.ptr (.struct "sync_sem_t" 40 8), .u32], .u32)
  let req := requestOf "readLen" sig missingLayoutInputs
    (SliceMutation.mk "*sem" "*s") "source-slice/missing_layout.c" src
  let _ ← checkError "missing layout" (readPinnedSlice req)
    .missingLayout (some "sync_sem_t") "missing layout for struct 'sync_sem_t'"
  pure ()

private def ps6ValidMutationRow (src : String) : Except String Unit := do
  let req := requestOf "entry" ([.u64], .u64) sliceAInputs
    sliceAValidMutation "source-slice/slice_a.c" src
  let r ← expectOk "valid mutation" (readPinnedSlice req)
  expectProgram "valid mutation program" r.program sliceAProg
  expectProgram "valid mutation mutant" r.mutant sliceAMutantProg
  if r.program == r.mutant then
    throw "valid mutation did not change the emitted program"
  if !checkProgramWith sliceLayout r.program then
    throw "valid mutation program does not check under sliceLayout"
  if !checkProgramWith sliceLayout r.mutant then
    throw "valid mutation mutant does not check under sliceLayout"

private def ps6MutationNotAppliedRow (src : String) : Except String Unit := do
  let req := requestOf "entry" ([.u64], .u64) sliceAInputs
    (SliceMutation.mk "missing line" "missing line")
    "source-slice/slice_a.c" src
  let _ ← checkError "mutation not applied" (readPinnedSlice req)
    .mutationNotApplied none "mutation did not apply: 'missing line' not found"
  pure ()

private def ps6MutationAmbiguousRow (src : String) : Except String Unit := do
  let req := requestOf "entry" ([.u64], .u64) sliceAInputs
    (SliceMutation.mk "uint64_t" "unsigned long")
    "source-slice/slice_a.c" src
  let _ ← checkError "mutation ambiguous" (readPinnedSlice req)
    .mutationAmbiguous none
    "mutation is ambiguous: 'uint64_t' occurs more than once"
  pure ()

private def ps6MutationNoChangeRow (src : String) : Except String Unit := do
  let req := requestOf "entry" ([.u64], .u64) sliceAInputs
    (SliceMutation.mk "return n + 1;" "return  n + 1;")
    "source-slice/slice_a.c" src
  let _ ← checkError "mutation no change" (readPinnedSlice req)
    .mutationNoChange none "mutation did not change the emitted program"
  pure ()

private def ps7FieldStoreProgramsRow (src : String) : Except String Unit := do
  expectProgram "FieldStoreSlice" FieldStoreSlice fieldStoreProg
  expectProgram "FieldStoreSlice_mutant" FieldStoreSlice_mutant mutatedFieldStoreProg
  if FieldStoreSlice == FieldStoreSlice_mutant then
    throw "FieldStoreSlice equals FieldStoreSlice_mutant"
  if !checkProgramWith syncSemRegistry FieldStoreSlice then
    throw "checkProgramWith syncSemRegistry FieldStoreSlice is false"
  if !checkProgramWith syncSemRegistry FieldStoreSlice_mutant then
    throw "checkProgramWith syncSemRegistry FieldStoreSlice_mutant is false"
  let sig : List STy × STy :=
    ([.ptr (.struct "sync_sem_t" 40 8), .u32], .void)
  let req := requestOf "syncSet" sig fieldStoreInputs
    fieldStoreValidMutation "field-store/slice.c" src
  let r ← expectOk "field-store API" (readPinnedSlice req)
  expectProgram "field-store api program" r.program fieldStoreProg
  expectProgram "field-store api mutant" r.mutant mutatedFieldStoreProg
  if r.program == r.mutant then
    throw "field-store api program equals mutant"
  if !checkProgramWith syncSemRegistry r.program then
    throw "field-store api program does not check under syncSemRegistry"
  if !checkProgramWith syncSemRegistry r.mutant then
    throw "field-store api mutant does not check under syncSemRegistry"

private def ps7SourceMapProbeRow (src : String) : Except String Unit := do
  let sig : List STy × STy :=
    ([.ptr (.struct "sync_sem_t" 40 8), .u32], .void)
  let req := requestOf "syncSet" sig fieldStoreInputs
    (SliceMutation.mk "sem->len = n;" "sem->missing = n;")
    "field-store/slice.c" src
  let e ← expectErr "source-map probe" (readPinnedSlice req)
  if e.kind != .translateError then
    throw s!"source-map probe: kind {repr e.kind}, expected translateError"
  if e.file != "field-store/slice.c" then
    throw s!"source-map probe: file '{e.file}', expected 'field-store/slice.c'"
  if e.line != 4 then
    throw s!"source-map probe: line {e.line}, expected 4"
  expectContains "source-map probe" e.detail ["missing", "sync_sem_t", "layout registry"]

private def ps9MacroNoninvocationRow (src : String) : Except String Unit := do
  let req := requestOf "entry" ([.u64], .u64) macroNoninvokeInputs
    macroNoninvokeValidMutation "source-slice/macro_noninvoke.c" src
  let r ← expectOk "macro noninvocation" (readPinnedSlice req)
  expectProgram "macro noninvocation program" r.program macroNoninvokeProg
  expectProgram "macro noninvocation mutant" r.mutant macroNoninvokeMutantProg
  if r.program == r.mutant then
    throw "macro noninvocation program equals mutant"
  if !checkProgramWith sliceLayout r.program then
    throw "macro noninvocation program does not check under sliceLayout"
  if !checkProgramWith sliceLayout r.mutant then
    throw "macro noninvocation mutant does not check under sliceLayout"

private def ps10PreludeInputRow (src : String) : Except String Unit := do
  let req := requestOf "entry" ([.u64], .u64) preludeInputs
    preludeValidMutation "source-slice/prelude_slice.c" src
  let r ← expectOk "prelude input" (readPinnedSlice req)
  expectProgram "prelude input program" r.program sliceAProg
  expectProgram "prelude input mutant" r.mutant sliceAMutantProg
  if r.program == r.mutant then
    throw "prelude input program equals mutant"
  if !checkProgramWith sliceLayout r.program then
    throw "prelude input program does not check under sliceLayout"
  if !checkProgramWith sliceLayout r.mutant then
    throw "prelude input mutant does not check under sliceLayout"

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

private def usage : String := "usage: SliceRun.lean [--help]"

private def runAll : IO UInt32 := do
  let mut snapshot : List (String × String) := []
  for path in fixturePaths do
    match ← readFileOr path with
    | .error e =>
      IO.eprintln s!"setup: {e}"
      return 2
    | .ok content => snapshot := snapshot ++ [(path, content)]
  let get (path : String) : String :=
    match snapshot.find? (fun p => p.1 = path) with
    | some p => p.2
    | none => ""
  let sliceASrc := get sliceAPath
  let sliceBSrc := get sliceBPath
  let missingFunctionSrc := get missingFunctionPath
  let missingTypeSrc := get missingTypePath
  let missingMacroSrc := get missingMacroPath
  let missingLayoutSrc := get missingLayoutPath
  let fieldStoreSrc := get fieldStorePath
  let macroNoninvokeSrc := get macroNoninvokePath
  let preludeSrc := get preludePath
  let mut t : Tally := {}
  t ← pureRow t "ps1-slice-a" ps1SliceARow
  t ← pureRow t "ps1-slice-b" ps1SliceBRow
  t ← pureRow t "ps1-distinct-programs" ps1DistinctProgramsRow
  t ← pureRow t "ps1-api-slice-a" (ps1ApiSliceARow sliceASrc)
  t ← pureRow t "ps1-api-slice-b" (ps1ApiSliceBRow sliceBSrc)
  t ← pureRow t "ps2-missing-function" (ps2MissingFunctionRow missingFunctionSrc)
  t ← pureRow t "ps3-missing-type" (ps3MissingTypeRow missingTypeSrc)
  t ← pureRow t "ps4-missing-macro" (ps4MissingMacroRow missingMacroSrc)
  t ← pureRow t "ps5-missing-layout" (ps5MissingLayoutRow missingLayoutSrc)
  t ← pureRow t "ps6-valid-mutation" (ps6ValidMutationRow sliceASrc)
  t ← pureRow t "ps6-mutation-not-applied" (ps6MutationNotAppliedRow sliceASrc)
  t ← pureRow t "ps6-mutation-ambiguous" (ps6MutationAmbiguousRow sliceASrc)
  t ← pureRow t "ps6-mutation-no-change" (ps6MutationNoChangeRow sliceASrc)
  t ← pureRow t "ps7-field-store-programs" (ps7FieldStoreProgramsRow fieldStoreSrc)
  t ← pureRow t "ps7-source-map-probe" (ps7SourceMapProbeRow fieldStoreSrc)
  t ← pureRow t "ps7-fixtures-readonly" (← fixturesReadonlyRow snapshot)
  t ← pureRow t "ps9-macro-noninvocation" (ps9MacroNoninvocationRow macroNoninvokeSrc)
  t ← pureRow t "ps10-prelude-input" (ps10PreludeInputRow preludeSrc)
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed = 0 then 0 else 1

end SliceRun

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => SliceRun.runAll
  | ["--help"] =>
    IO.println SliceRun.usage
    return 0
  | _ =>
    IO.eprintln SliceRun.usage
    return 2
