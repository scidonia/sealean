/-
The whole-program type-checking driver: import each requested unit from its
recorded dump, build the program's symbol table, check every unit, and print
one row per unit plus the refusal rows for crafted out-of-surface terms.

Rows:

- `PASS type <unit>: functions=<n> globals=<m> expressions=<e> statements=<s>`
  the unit checked, with its definition counts and construct census totals.
- `FAIL type <unit>: <construct> at <file>:<line>:<col> <reason>`
  the unit was refused, either by the importer or by the checker.
- `FAIL type <unit>: the unit imports no definition`
  the unit checked but its typed IR carries no function and no object. Every
  admitted unit of the closure defines at least one, so an empty unit is a
  reading defect (an unreadable dump imported as nothing) rather than an
  admitted unit.
- `PASS refuse-<shape>` / `FAIL refuse-<shape>: ...`
  a crafted term outside the admitted surface was refused with the expected
  construct (or was admitted, which fails the row).
- `PASS system-layouts` is not printed; a transcribed system-record mismatch
  prints `FAIL system-layouts: ...`.

The run ends with `N passed, M failed`. Exit status: 0 every row passed, 1 a
row failed, 2 a usage or input error.

Run from the repository root:

  lake env lean --run tests/newuidmap/refinement/admission/TypeRun.lean \
    --dumps DIR --source DIR --build DIR \
    --units newuidmap,idmapping,subordinateio|all \
    --system-layouts tests/newuidmap/refinement/admission/system-layouts.tsv \
    [--ast DIR]

`--units all` selects every `kind = tu` row of
`c/newuidmap/admission/closure.tsv`, `nss` included. The unit `nss` is read from
`--nss DIR`, the output directory of `shim-nss.sh` holding `nss.ast.txt` and
`nss.layout.txt`: its atomic operations are admitted through the committed
preprocessed shim because the unshimmed dump carries the `__atomic_*` builtins
the importer refuses. `--units all` without `--nss` is therefore a setup error,
never a silent skip. An explicit `--units` list without `--nss` keeps reading
the dumps, which serves focused runs. `--ast DIR` overrides the dump's `ast`
subdirectory.
-/
import Sealean.C.Source.Admission.Check
import Sealean.C.Frontend.ClangImport

namespace RefinementTypeRun

open Sealean.C.Source.Admission

/-! ## Command line -/

structure Options where
  dumps : Option String := none
  source : Option String := none
  build : Option String := none
  units : Option String := none
  systemLayouts : Option String := none
  ast : Option String := none
  nss : Option String := none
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
  | "--units" :: v :: rest => do
      let o ← parseOptions rest
      return { o with units := some v }
  | "--system-layouts" :: v :: rest => do
      let o ← parseOptions rest
      return { o with systemLayouts := some v }
  | "--ast" :: v :: rest => do
      let o ← parseOptions rest
      return { o with ast := some v }
  | "--nss" :: v :: rest => do
      let o ← parseOptions rest
      return { o with nss := some v }
  | a :: _ => throw s!"unexpected argument: {a}"

def usage : String :=
  "usage: TypeRun --dumps DIR --source DIR --build DIR --units LIST|all --system-layouts FILE [--nss DIR] [--ast DIR]"

/-! ## Inputs -/

def readFileOr (p : String) : IO (Except String String) := do
  try
    let t ← IO.FS.readFile p
    pure (.ok t)
  catch e =>
    pure (.error s!"{p}: {e}")

/-- The `kind = tu` rows of the pinned closure table. -/
def parseClosureUnits (text : String) : List String :=
  (text.splitOn "\n").filterMap (fun line =>
    match line.splitOn "\t" with
    | "tu" :: u :: _ => some u
    | _ => none)

/-- Expand the `--units` selector. `all` includes `nss`, so it needs the shim
output directory the unit is read from; an explicit list is taken as given. -/
def selectedUnits (closureText : String) (spec : String)
    (nss : Option String) : Except String (List String) :=
  if spec = "all" then
    match nss with
    | none =>
        .error "--units all includes nss, which is read from --nss DIR (shim-nss.sh output); pass --nss or name the units explicitly"
    | some _ =>
        let us := parseClosureUnits closureText
        if us.isEmpty then .error "closure.tsv has no kind = tu rows" else .ok us
  else
    let us := (spec.splitOn ",").map (fun s => s.trimAscii.toString)
    let us := us.filter (fun s => !s.isEmpty)
    if us.isEmpty then .error "empty --units list" else .ok us

/-- The object-model spelling of a system-record field type, as the committed
table records it. -/
def otySpell : Sealean.C.Obj.OTy → String
  | .void => "void"
  | .i8 => "i8"
  | .u8 => "u8"
  | .i16 => "i16"
  | .u16 => "u16"
  | .i32 => "i32"
  | .u32 => "u32"
  | .i64 => "i64"
  | .u64 => "u64"
  | .ptr t => "ptr " ++ otySpell t
  | .array t n => s!"array[{n}] {otySpell t}"
  | .record name _ _ => s!"record {name}"
  | .enum name _ => s!"enum {name}"
  | .func ret params _ =>
      let ps := String.intercalate "," (params.map otySpell)
      s!"func {otySpell ret} ({ps})"

/-- The transcribed rows of the committed system-layout table. -/
def transcribedRows : List String :=
  systemRecordInfos.flatMap (fun r =>
    r.fields.map (fun f =>
      s!"{r.name}\t{r.size}\t{r.align}\t{f.name}\t{f.offset}\t{otySpell f.ty}"))

/-- The AST and layout input files of a unit: `nss` from the shim output when
`--nss` is given, every other unit (and `nss` without the shim) from the dumps. -/
def unitInputs (astDir dumps : String) (nss : Option String) (u : String) :
    String × String :=
  match nss with
  | some dir =>
      if u = "nss" then (s!"{dir}/nss.ast.txt", s!"{dir}/nss.layout.txt")
      else (s!"{astDir}/{u}.ast.txt", s!"{dumps}/layout/{u}.layout.txt")
  | none => (s!"{astDir}/{u}.ast.txt", s!"{dumps}/layout/{u}.layout.txt")

/-- The data rows of a system-layout file. -/
def dataRows (text : String) : List String :=
  (text.splitOn "\n").filterMap (fun line =>
    let l := line.trimAscii.toString
    if l.isEmpty || l.startsWith "#" || l.startsWith "record\t" then none else some l)

/-- Check the committed table against the transcribed constant. -/
def layoutsAgree (text : String) : Except String Unit :=
  let rows := dataRows text
  if rows = transcribedRows then .ok ()
  else
    let missing := transcribedRows.filter (fun r => !rows.contains r)
    let extra := rows.filter (fun r => !transcribedRows.contains r)
    .error s!"{rows.length} rows disagree with the transcribed {transcribedRows.length}: \
      missing {missing.take 2}, extra {extra.take 2}"

/-! ## Crafted out-of-surface terms -/

private def loc : CerbLocation.Loc := .unknown
private def attrs : attributes := Attrs []
private def ident (n : String) : identifier := Identifier loc n
private def emptySpecs : specifiers :=
  { storage_classes := []
    type_specifiers := []
    type_qualifiers := []
    function_specifiers := []
    alignment_specifiers := []
    specifier_attributes := Attrs [] }
private def ts (x : cabs_type_specifier_) : cabs_type_specifier := TSpec loc x
private def expr (x : cabs_expression_) : cabs_expression := CabsExpression loc x
private def stmt (x : cabs_statement_) : cabs_statement := CabsStatement loc attrs x
private def intSpecs : specifiers := { emptySpecs with type_specifiers := [ts TSpec_int] }
private def voidSpecs : specifiers := { emptySpecs with type_specifiers := [ts TSpec_void] }

/-- A declarator with `n` pointer levels around its name. -/
private def pointerDecl (n : Nat) (name : String) : declarator :=
  let rec chain : Nat → Option pointer_declarator
    | 0 => none
    | k + 1 => some (PDecl loc attrs [] (chain k))
  Declarator (chain n) (DDecl_identifier attrs (ident name))

/-- A function definition `ret name(params) { body }`. -/
private def funDef (name : String) (ret : specifiers) (params : parameter_type_list)
    (body : List cabs_statement) : external_declaration :=
  EDecl_func (FunDef loc attrs ret
    (Declarator none (DDecl_function (DDecl_identifier attrs (ident name)) params))
    (stmt (CabsSblock body)))

private def unitOf (decls : List external_declaration) : translation_unit := TUnit decls

/-- A three-level pointer declaration. -/
def depth3Term : translation_unit :=
  unitOf [EDecl_decl (Declaration_base attrs intSpecs
    [InitDecl loc (pointerDecl 3 "p") none])]

/-- A false static assertion. -/
def falseAssertTerm : translation_unit :=
  unitOf [EDecl_decl (Declaration_static_assert
    (Static_assert (expr (CabsEconst (CabsInteger_const ("0", none)))) (none, [])))]

/-- A function returning an unknown identifier. -/
def unknownIdentTerm : translation_unit :=
  let params := Params [PDeclaration_abs_decl attrs voidSpecs none] false attrs
  unitOf [funDef "f" intSpecs params
    [stmt (CabsSreturn (some (expr (CabsEident (ident "missing_name")))))]]

/-- A member access through a pointer to an opaque record. -/
def opaqueMemberTerm : translation_unit :=
  let params := Params [PDeclaration_abs_decl attrs voidSpecs none] false attrs
  let fileStruct := { emptySpecs with
    type_specifiers := [ts (TSpec_struct attrs (some (ident "_IO_FILE")) none)] }
  let decl := Declaration_base attrs fileStruct
    [InitDecl loc (pointerDecl 1 "f") none]
  unitOf [funDef "g" intSpecs params
    [stmt (CabsSdecl decl),
     stmt (CabsSreturn (some (expr (CabsEmemberofptr (expr (CabsEident (ident "f")))
       (ident "data")))))]]

/-- A union type specifier. -/
def unionTerm : translation_unit :=
  unitOf [EDecl_decl (Declaration_base attrs
    { emptySpecs with type_specifiers := [ts (TSpec_union attrs (some (ident "U")) none)] } [])]

/-- An inline-assembly statement. -/
def asmTerm : translation_unit :=
  let params := Params [PDeclaration_abs_decl attrs voidSpecs none] false attrs
  unitOf [funDef "h" voidSpecs params [stmt (CabsSasm false false [])]]

/-! ## Output -/

def reportLoc (l : CerbLocation.Loc) : String := fmtLoc l

/-- The printed position of an importer refusal. -/
def importPos (p : Sealean.C.Frontend.ClangAst.Pos) : String :=
  s!"{p.file}:{p.line}:{p.col}"

/-- Report one crafted refusal row. -/
def expectRefusal (prog : ProgramCtx) (row expected : String)
    (tu : translation_unit) : IO Bool := do
  match checkTranslationUnit prog "negative" tu with
  | .error e =>
      if e.construct = expected then
        IO.println s!"PASS {row}"
        pure true
      else do
        IO.println s!"FAIL {row}: refused {e.construct} at {reportLoc e.loc} {e.reason}"
        pure false
  | .ok _ =>
      IO.println s!"FAIL {row}: admitted"
      pure false

/-- A required option value, or a usage exit. -/
def requireOpt (flag : String) : Option String → IO String
  | some v => pure v
  | none => do
      IO.eprintln s!"missing {flag}\n{usage}"
      IO.Process.exit 2

end RefinementTypeRun

open Sealean.C.Source.Admission RefinementTypeRun in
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
  let unitSpec ← requireOpt "--units" opts.units
  let layoutsFile ← requireOpt "--system-layouts" opts.systemLayouts
  let closureText ← match (← readFileOr "c/newuidmap/admission/closure.tsv") with
    | .ok t => pure t
    | .error e => IO.eprintln s!"setup: {e}"; IO.Process.exit 2
  let units ← match selectedUnits closureText unitSpec opts.nss with
    | .ok us => pure us
    | .error e => IO.eprintln s!"setup: {e}"; IO.Process.exit 2
  let layoutText ← match (← readFileOr layoutsFile) with
    | .ok t => pure t
    | .error e => IO.eprintln s!"setup: {e}"; IO.Process.exit 2
  let layoutOk ← match layoutsAgree layoutText with
    | .ok () => pure true
    | .error e =>
        IO.println s!"FAIL system-layouts: {e}"
        pure false
  let astDir := opts.ast.getD s!"{dumps}/ast"
  let roots : Sealean.C.Frontend.ClangImport.Roots := { source, build }
  let mut passed := if layoutOk then 1 else 0
  let mut failed := if layoutOk then 0 else 1
  -- Import every selected unit first, so the program table covers the whole set.
  let mut imported : List (String × translation_unit) := []
  let mut importFailures : List String := []
  for u in units do
    let (astPath, layoutPath) := unitInputs astDir dumps opts.nss u
    match (← readFileOr astPath), (← readFileOr layoutPath) with
    | .ok astText, .ok unitLayout =>
        match Sealean.C.Frontend.ClangImport.importUnit roots astText unitLayout with
        | .ok tu => imported := imported ++ [(u, tu)]
        | .error e =>
            IO.println s!"FAIL type {u}: {e.construct} at {importPos e.position} {e.message}"
            failed := failed + 1
            importFailures := importFailures ++ [u]
    | .error e1, _ =>
        IO.println s!"FAIL type {u}: import at <unknown> {e1}"
        failed := failed + 1
        importFailures := importFailures ++ [u]
    | _, .error e2 =>
        IO.println s!"FAIL type {u}: layout at <unknown> {e2}"
        failed := failed + 1
        importFailures := importFailures ++ [u]
  let prog ← match buildProgramCtx imported with
    | .ok p => pure p
    | .error e =>
        IO.println s!"FAIL program-context: {e.construct} at {reportLoc e.loc} {e.reason}"
        IO.println s!"{passed} passed, {failed + 1} failed"
        IO.Process.exit 1
  for (u, tu) in imported do
    match checkTranslationUnit prog u tu with
    | .ok typed =>
        let fs := typed.funcs.length
        let gs := typed.globals.length
        if fs = 0 && gs = 0 then
          IO.println s!"FAIL type {u}: the unit imports no definition"
          failed := failed + 1
        else
          IO.println s!"PASS type {u}: functions={fs} globals={gs} expressions={typed.exprTotal} statements={typed.stmtTotal}"
          passed := passed + 1
    | .error e =>
        IO.println s!"FAIL type {u}: {e.construct} at {reportLoc e.loc} {e.reason}"
        failed := failed + 1
  -- The crafted out-of-surface terms, checked against the same program table.
  if ← expectRefusal prog "refuse-pointer-depth-3" "Declarator" depth3Term then
    passed := passed + 1 else failed := failed + 1
  if ← expectRefusal prog "refuse-false-static-assert" "Declaration_static_assert"
      falseAssertTerm then passed := passed + 1 else failed := failed + 1
  if ← expectRefusal prog "refuse-unknown-identifier" "CabsEident" unknownIdentTerm then
    passed := passed + 1 else failed := failed + 1
  if ← expectRefusal prog "refuse-opaque-member" "CabsEmemberofptr" opaqueMemberTerm then
    passed := passed + 1 else failed := failed + 1
  if ← expectRefusal prog "refuse-union" "TSpec_union" unionTerm then
    passed := passed + 1 else failed := failed + 1
  if ← expectRefusal prog "refuse-asm" "CabsSasm" asmTerm then
    passed := passed + 1 else failed := failed + 1
  IO.println s!"{passed} passed, {failed} failed"
  return if failed = 0 then 0 else 1
