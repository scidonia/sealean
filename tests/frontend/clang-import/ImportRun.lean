/-
  Driver for the Clang printed-text-AST importer harness.

  usage: ImportRun.lean [--read] [--decls] [--help]

  `--read` reads the committed excerpt `fixtures/open-decls.ast.txt` and the
  crafted `fixtures/nested-project.ast.txt` and `fixtures/generic-selection.ast.txt`
  and checks five rows:

  - `read-census`     the project-node kind histogram of the open excerpt, and
                      of the typedef excerpt where loc-less type children are
                      kept but not counted;
  - `read-location`   the `samedev_openat` declaration's span begin, own
                      position, and each parameter's own position and
                      inherited file;
  - `read-boundary`   no dropped non-project subtree contains a project node;
  - `read-invariant`  the crafted excerpt's one project node under a system
                      node is reported, with the dropped kind and the
                      survivor's location;
  - `read-association`  a loc-less `case` association block under a kept
                      project `_Generic` selection is kept with its project
                      expression, and no violation is reported.

  `--decls` reads the committed declaration excerpts and checks five rows:

  - `type-expansion`        a system typedef expands to concrete specifiers and
                            a project typedef stays its name;
  - `type-system-typedef`   a chained system typedef in a larger type, an
                            opaque `FILE *`, and the project-typedef twin;
  - `type-grammar-refusal`  an anonymous struct field is refused, with its
                            named-field twin importing;
  - `typeof-operand`        the printed `typeof (_Generic(…))` spelling's
                            generic selection structure, with a plain twin;
  - `typeof-operand-refusal` a `typeof` operand outside the printed expression
                            grammar is refused, with an in-grammar twin;
  - `decls-tu`              the `commonio_entry` record's imported translation
                            unit equals the expected Cabs, with the bitfield
                            width from the layout excerpt.

  With no argument `--read` runs. Rows are `PASS <row>` or `FAIL <row>:
  <detail>`; the run ends with `N passed, M failed`. Exit status: 0 when every
  row passed, 1 on a row failure, 2 on a usage or setup error.
-/
import Sealean.C.Frontend.ClangImport

open Sealean.C.Frontend.ClangAst
open Sealean.C.Frontend.ClangImport

namespace ImportRun

/-! ## Fixtures and roots -/

private def fixtures : String := "tests/frontend/clang-import/fixtures"

private def openDeclsPath : String := fixtures ++ "/open-decls.ast.txt"

private def nestedProjectPath : String := fixtures ++ "/nested-project.ast.txt"

private def commonioEntryPath : String := fixtures ++ "/commonio-entry.ast.txt"

private def commonioEntryLayoutPath : String := fixtures ++ "/commonio-entry.layout.txt"

private def prototypesTypedefPath : String := fixtures ++ "/prototypes-typedef.ast.txt"

private def mallocarrayPath : String := fixtures ++ "/mallocarray.ast.txt"

private def subidEnumsPath : String := fixtures ++ "/subid-enums.ast.txt"

private def fieldAnonymousPath : String := fixtures ++ "/field-anonymous.ast.txt"

private def fieldNamedPath : String := fixtures ++ "/field-named.ast.txt"

private def getnumTypeofPath : String := fixtures ++ "/getnum-typeof.ast.txt"

private def getnumPlainPath : String := fixtures ++ "/getnum-plain.ast.txt"

private def associationPath : String := fixtures ++ "/association.ast.txt"

private def typedefDeclPath : String := fixtures ++ "/typedef-decl.ast.txt"

private def typeofRefusalPath : String := fixtures ++ "/getnum-operand-refusal.ast.txt"

private def typeofRefusalTwinPath : String := fixtures ++ "/getnum-operand-twin.ast.txt"

private def systemTypedefPath : String := fixtures ++ "/system-typedef.ast.txt"

private def systemTypedefProjectPath : String :=
  fixtures ++ "/system-typedef-project.ast.txt"

private def roots : Roots := { source := "/src", build := "/build" }

private def openHeader : String := "/src/lib/fs/open/open.h"

private def nestedFile : String := "/src/lib/nested/nested.c"

private def unknownLoc : CerbLocation.Loc := .unknown

private def u : CerbLocation.Loc := .unknown

private def ident (s : String) : identifier := Identifier u s

private def ts (s : cabs_type_specifier_) : cabs_type_specifier := TSpec u s

/-! ## Command line -/

private inductive Mode where
  | read
  | decls

private inductive Request where
  | help
  | run (modes : List Mode)

private def usage : String :=
  "usage: ImportRun.lean [--read] [--decls] [--help]"

private def parseArgs (args : List String) : Except String Request :=
  let rec go (modes : List Mode) : List String → Except String (List Mode)
    | [] => .ok modes.reverse
    | "--read" :: rest => go (.read :: modes) rest
    | "--decls" :: rest => go (.decls :: modes) rest
    | _ => .error usage
  match args with
  | [] => .ok (.run [.read])
  | ["--help"] => .ok .help
  | _ => match go [] args with
    | .ok modes =>
      if modes.isEmpty then .error usage else .ok (.run modes)
    | .error e => .error e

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

/-! ## Small helpers -/

private partial def collect (p : Node → Bool) : List Node → List Node
  | [] => []
  | n :: rest =>
    (if p n then [n] else []) ++ collect p n.children ++ collect p rest

private def joinWith (sep : String) : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ sep ++ joinWith sep rest

private def showPos (p : Pos) : String :=
  s!"{p.file}:{p.line}:{p.col}"

private def expectPos (step : String) (actual : Option Pos) (expected : Pos) :
    Except String Unit :=
  match actual with
  | none => throw s!"{step}: expected {showPos expected}, no location printed"
  | some p =>
    if p == expected then pure ()
    else throw s!"{step}: expected {showPos expected}, got {showPos p}"

private def onlyFunction (path : String) (proj : Projection) : Except String Node := do
  let fns := collect (fun n => n.kind = "FunctionDecl") proj.nodes
  match fns with
  | [fn] => pure fn
  | [] => throw s!"{path}: no project FunctionDecl"
  | _ => throw s!"{path}: expected one project FunctionDecl, found {fns.length}"

/-! ## read rows (slice S1) -/

private def expectedCensus : List (String × Nat) :=
  [("FunctionDecl", 1), ("ParmVarDecl", 3)]

private def readCensusRow (openDump typedefDump : Dump) : Except String Unit := do
  let openProj := projectNodes roots.source roots.build openDump
  let got := census openProj.nodes
  if got != expectedCensus then
    throw s!"open-decls census differs: expected {repr expectedCensus}, got {repr got}"
  let typedefProj := projectNodes roots.source roots.build typedefDump
  match collect (fun n => n.kind = "TypedefDecl") typedefProj.nodes with
  | [td] =>
    if !td.loc.isSome then
      throw "typedef-decl: the typedef carries no location, so the excerpt does not exercise the located-node rule"
    match td.children with
    | [ptr] =>
      if ptr.kind != "PointerType" then
        throw s!"typedef-decl: expected the type child to be a PointerType, got {ptr.kind}"
      if ptr.loc.isSome then
        throw "typedef-decl: the type child carries a location, so the excerpt does not exercise the loc-less rule"
      let expected : List (String × Nat) := [("TypedefDecl", 1)]
      let got := census typedefProj.nodes
      if got != expected then
        throw s!"typedef-decl census differs: expected {repr expected}, got {repr got}"
    | kids => throw s!"typedef-decl: expected one type child, found {kids.length}"
  | ds => throw s!"typedef-decl: expected one project TypedefDecl, found {ds.length}"

private def checkPos (step : String) (actual expected : Pos) : Except String Unit :=
  if actual == expected then pure ()
  else throw s!"{step}: expected {showPos expected}, got {showPos actual}"

private def checkPositions (step : String) (actuals : List (Option Pos))
    (expected : List Pos) : Except String Unit :=
  match actuals, expected with
  | [], [] => pure ()
  | a :: as, e :: es => do
    expectPos s!"{step} {showPos e}" a e
    checkPositions step as es
  | _ :: _, [] => throw s!"{step}: more positions than expected"
  | [], _ :: _ => throw s!"{step}: fewer positions than expected"

private def readLocationRow (d : Dump) : Except String Unit := do
  let proj := projectNodes roots.source roots.build d
  let fn ← onlyFunction openDeclsPath proj
  match fn.span with
  | none => throw "samedev_openat: no location span printed"
  | some (beginPos, endPos) => do
    let beginExpected : Pos := { file := openHeader, line := 13, col := 1 }
    let endExpected : Pos := { file := openHeader, line := 13, col := 65 }
    checkPos "samedev_openat span begin" beginPos beginExpected
    checkPos "samedev_openat span end" endPos endExpected
  let ownExpected : Pos := { file := openHeader, line := 13, col := 12 }
  expectPos "samedev_openat own position" fn.loc ownExpected
  let params := fn.children.filter (fun n => n.kind = "ParmVarDecl")
  let expectedParams : List Pos :=
    [{ file := openHeader, line := 13, col := 31 },
     { file := openHeader, line := 13, col := 50 },
     { file := openHeader, line := 13, col := 60 }]
  if params.length != expectedParams.length then
    throw s!"samedev_openat: expected {expectedParams.length} parameters, found {params.length}"
  checkPositions "samedev_openat parameter" (params.map (fun n => n.loc)) expectedParams

private def violationText (v : DropViolation) : String :=
  match v.projectDescendants with
  | [] => v.droppedKind
  | d :: _ =>
    let locText := match d.loc with
      | some p => showPos p
      | none => "<no location>"
    s!"{v.droppedKind} drops {d.kind} at {locText}"

private def readBoundaryRow (d : Dump) : Except String Unit := do
  let proj := projectNodes roots.source roots.build d
  if proj.droppedSubtrees = 0 then
    throw "no non-project subtree in the excerpt: the filter was not exercised"
  if !proj.violations.isEmpty then
    throw s!"{proj.violations.length} dropped subtree(s) contain project nodes: {joinWith "; " (proj.violations.map violationText)}"

private def readInvariantRow (d : Dump) : Except String Unit := do
  let proj := projectNodes roots.source roots.build d
  match proj.violations with
  | [v] =>
    if v.droppedKind != "TypedefDecl" then
      throw s!"expected the dropped node to be a TypedefDecl, got {v.droppedKind}"
    let expected : Pos := { file := nestedFile, line := 5, col := 5 }
    match v.projectDescendants with
    | [survivor] =>
      if survivor.kind != "FunctionDecl" then
        throw s!"expected the survivor to be a FunctionDecl, got {survivor.kind}"
      expectPos "nested-project survivor" survivor.loc expected
    | ds =>
      throw s!"expected one project descendant under the dropped node, got {ds.length}"
  | vs =>
    throw s!"expected one dropped subtree with a project descendant, got {vs.length}"

private def readGenericCaseRow (d : Dump) : Except String Unit := do
  let proj := projectNodes roots.source roots.build d
  if !proj.violations.isEmpty then
    throw s!"{proj.violations.length} dropped subtree(s) contain project nodes: {joinWith "; " (proj.violations.map violationText)}"
  let cases := collect (fun n => n.kind = "case") proj.nodes
  match cases with
  | [c] =>
    if c.loc.isSome then
      throw "the case association carries a location: the excerpt does not exercise the loc-less rule"
    match c.children with
    | [lit] =>
      if lit.kind != "IntegerLiteral" then
        throw s!"expected the case association's expression to be an IntegerLiteral, got {lit.kind}"
      let expected : Pos := { file := "/src/lib/xtest.c", line := 20, col := 30 }
      expectPos "case association expression" lit.loc expected
      match collect (fun n => n.kind = "GenericSelectionExpr") proj.nodes with
      | [g] =>
        if g.children.any (fun k => k == c) then pure ()
        else throw "the GenericSelectionExpr does not hold the case association"
      | gs => throw s!"expected one project GenericSelectionExpr, found {gs.length}"
    | kids =>
      throw s!"expected the case association to hold one expression, found {kids.length}"
  | cs =>
    throw s!"expected one loc-less case association, found {cs.length}"

private def runRead (t0 : Tally) : IO (Except UInt32 Tally) := do
  match (← readAll [openDeclsPath, nestedProjectPath, associationPath,
      typedefDeclPath]) with
  | .error e =>
    IO.eprintln s!"setup: {e}"
    pure (.error 2)
  | .ok [openText, nestedText, associationText, typedefText] =>
    match parseDump openText, parseDump nestedText, parseDump associationText,
        parseDump typedefText with
    | .ok openDump, .ok nestedDump, .ok associationDump, .ok typedefDump => do
      let t ← pureRow t0 "read-census" (readCensusRow openDump typedefDump)
      let t ← pureRow t "read-location" (readLocationRow openDump)
      let t ← pureRow t "read-boundary" (readBoundaryRow openDump)
      let t ← pureRow t "read-invariant" (readInvariantRow nestedDump)
      let t ← pureRow t "read-association" (readGenericCaseRow associationDump)
      pure (.ok t)
    | _, _, _, _ =>
      IO.eprintln "setup: a --read fixture is not a parsable dump"
      pure (.error 2)
  | .ok _ =>
    IO.eprintln "setup: unexpected fixture list"
    pure (.error 2)

/-! ## Structural comparison (test-only)

  `tests/parser/CabsDiff.lean` is the repository's comparator for the oracle
  fixtures. It refuses the constructors this slice's excerpts use (`SDecl_bitfield`,
  `AbsDecl_direct`, `CabsEgeneric`, `CabsEcompound`), so the declaration rows
  compare structure here, over exactly the constructors those rows construct,
  ignoring every location. A constructor outside that set is reported rather
  than silently accepted. -/

private def cmpEq (path : String) (ok : Bool) (detail : String) : Except String Unit :=
  if ok then pure () else throw s!"{path}: {detail}"

private def cmpStr (path : String) (actual expected : String) : Except String Unit :=
  cmpEq path (actual == expected) s!"expected \"{expected}\", got \"{actual}\""

private def cmpBool (path : String) (actual expected : Bool) : Except String Unit :=
  cmpEq path (actual == expected) s!"expected {expected}, got {actual}"

private partial def cmpList {α : Type} (path : String)
    (cmp : String → α → α → Except String Unit) (i : Nat) :
    List α → List α → Except String Unit
  | [], [] => pure ()
  | a :: as, b :: bs => do
    cmp s!"{path}[{i}]" a b
    cmpList path cmp (i + 1) as bs
  | _ :: _, [] => throw s!"{path}: expected fewer elements than observed at index {i}"
  | [], _ :: _ => throw s!"{path}: expected more elements at index {i}"

private def cmpIdent (path : String) (actual expected : identifier) :
    Except String Unit :=
  match actual, expected with
  | Identifier _ a, Identifier _ e => cmpStr path a e

private partial def cmpIdentOpt (path : String) (actual expected : Option identifier) :
    Except String Unit :=
  match actual, expected with
  | none, none => pure ()
  | some a, some e => cmpIdent path a e
  | some _, none => throw s!"{path}: expected no identifier, got one"
  | none, some _ => throw s!"{path}: expected an identifier, got none"

private def cmpAttrs (path : String) (actual expected : attributes) :
    Except String Unit :=
  match actual, expected with
  | Attrs a, Attrs e =>
    if a.isEmpty && e.isEmpty then pure ()
    else if a.length != e.length then
      throw s!"{path}: attribute count differs"
    else throw s!"{path}: attributes are not compared by this row"

private def cmpUnaryOp (path : String) (actual expected : cabs_unary_operator) :
    Except String Unit :=
  cmpEq path (actual == expected) "unary operators differ"

private def cmpBinaryOp (path : String) (actual expected : cabs_binary_operator) :
    Except String Unit :=
  cmpEq path (actual == expected) "binary operators differ"

private def cmpAssignOp (path : String) (actual expected : cabs_assignment_operator) :
    Except String Unit :=
  cmpEq path (actual == expected) "assignment operators differ"

private def cmpQualifier (path : String) (actual expected : cabs_type_qualifier) :
    Except String Unit :=
  cmpEq path (actual == expected) "type qualifiers differ"

private def cmpStorage (path : String) (actual expected : storage_class_specifier) :
    Except String Unit :=
  cmpEq path (actual == expected) "storage classes differ"

private def cmpFuncSpec (path : String) (actual expected : function_specifier) :
    Except String Unit :=
  cmpEq path (actual == expected) "function specifiers differ"

mutual

private partial def cmpExpr (path : String) (actual expected : cabs_expression) :
    Except String Unit :=
  match actual, expected with
  | CabsExpression _ a, CabsExpression _ e => cmpExpr_ path a e

private partial def cmpExpr_ (path : String) (actual expected : cabs_expression_) :
    Except String Unit :=
  match actual, expected with
  | CabsEident a, CabsEident e => cmpIdent path a e
  | CabsEconst a, CabsEconst e => cmpConstant path a e
  | CabsEgeneric ac aa, CabsEgeneric ec ea => do
    cmpExpr (path ++ ".control") ac ec
    cmpList (path ++ ".associations") cmpAssoc 0 aa ea
  | CabsEcompound aty ae, CabsEcompound et ee => do
    cmpTypeName (path ++ ".type") aty et
    cmpList (path ++ ".init") cmpInitPair 0 ae ee
  | CabsEcast aty ae, CabsEcast et ee => do
    cmpTypeName (path ++ ".type") aty et
    cmpExpr (path ++ ".expr") ae ee
  | CabsEunary ao ae, CabsEunary eo ee => do
    cmpUnaryOp (path ++ ".op") ao eo
    cmpExpr (path ++ ".expr") ae ee
  | CabsEbinary ao al ar, CabsEbinary eo el er => do
    cmpBinaryOp (path ++ ".op") ao eo
    cmpExpr (path ++ ".lhs") al el
    cmpExpr (path ++ ".rhs") ar er
  | CabsEassign ao al ar, CabsEassign eo el er => do
    cmpAssignOp (path ++ ".op") ao eo
    cmpExpr (path ++ ".lhs") al el
    cmpExpr (path ++ ".rhs") ar er
  | CabsEcomma al ar, CabsEcomma el er => do
    cmpExpr (path ++ ".lhs") al el
    cmpExpr (path ++ ".rhs") ar er
  | CabsEsizeof_type aty, CabsEsizeof_type et => cmpTypeName (path ++ ".type") aty et
  | CabsEsizeof_expr ae, CabsEsizeof_expr ee => cmpExpr (path ++ ".expr") ae ee
  | CabsEalignof aty, CabsEalignof et => cmpTypeName (path ++ ".type") aty et
  | _, _ => throw s!"{path}: expression constructors differ"

private partial def cmpAssoc (path : String) (actual expected : cabs_generic_association) :
    Except String Unit :=
  match actual, expected with
  | GA_type aty ae, GA_type et ee => do
    cmpTypeName (path ++ ".type") aty et
    cmpExpr (path ++ ".expr") ae ee
  | GA_default ae, GA_default ee => cmpExpr (path ++ ".expr") ae ee
  | _, _ => throw s!"{path}: generic association constructors differ"

private partial def cmpConstant (path : String) (actual expected : cabs_constant) :
    Except String Unit :=
  match actual, expected with
  | CabsInteger_const (an, asuf), CabsInteger_const (en, esuf) => do
    cmpStr (path ++ ".text") an en
    cmpEq (path ++ ".suffix") (asuf == esuf) "integer suffixes differ"
  | CabsCharacter_const (ap, ac), CabsCharacter_const (ep, ec) => do
    cmpEq (path ++ ".prefix") (ap == ep) "character prefixes differ"
    cmpStr (path ++ ".text") ac ec
  | _, _ => throw s!"{path}: constant constructors differ"

private partial def cmpTypeName (path : String) (actual expected : type_name) :
    Except String Unit :=
  match actual, expected with
  | Type_name aa aspec aq ag ad, Type_name ea espec eq eg ed => do
    cmpAttrs (path ++ ".attrs") aa ea
    cmpList (path ++ ".specifiers") cmpTypeSpecifier 0 aspec espec
    cmpList (path ++ ".qualifiers") cmpQualifier 0 aq eq
    cmpEq (path ++ ".alignments") (ag.length == eg.length) "alignment specifiers differ"
    cmpAbsDeclOpt (path ++ ".declarator") ad ed

private partial def cmpTypeSpecifier (path : String) (actual expected : cabs_type_specifier) :
    Except String Unit :=
  match actual, expected with
  | TSpec _ a, TSpec _ e => cmpTypeSpecifier_ path a e

private partial def cmpTypeSpecifier_ (path : String) (actual expected : cabs_type_specifier_) :
    Except String Unit :=
  match actual, expected with
  | TSpec_void, TSpec_void => pure ()
  | TSpec_char, TSpec_char => pure ()
  | TSpec_short, TSpec_short => pure ()
  | TSpec_int, TSpec_int => pure ()
  | TSpec_long, TSpec_long => pure ()
  | TSpec_float, TSpec_float => pure ()
  | TSpec_double, TSpec_double => pure ()
  | TSpec_signed, TSpec_signed => pure ()
  | TSpec_unsigned, TSpec_unsigned => pure ()
  | TSpec_Bool, TSpec_Bool => pure ()
  | TSpec_Complex, TSpec_Complex => pure ()
  | TSpec_name a, TSpec_name e => cmpIdent (path ++ ".name") a e
  | TSpec_struct aa ai am, TSpec_struct ea ei em => do
    cmpAttrs (path ++ ".attrs") aa ea
    cmpIdentOpt (path ++ ".tag") ai ei
    cmpStructDeclsOpt (path ++ ".fields") am em
  | TSpec_union aa ai am, TSpec_union ea ei em => do
    cmpAttrs (path ++ ".attrs") aa ea
    cmpIdentOpt (path ++ ".tag") ai ei
    cmpStructDeclsOpt (path ++ ".fields") am em
  | TSpec_enum aa ai ae, TSpec_enum ea ei ee => do
    cmpAttrs (path ++ ".attrs") aa ea
    cmpIdentOpt (path ++ ".tag") ai ei
    cmpEnumeratorsOpt (path ++ ".enumerators") ae ee
  | TSpec_typeof_expr a, TSpec_typeof_expr e =>
    cmpExpr (path ++ ".operand") a e
  | TSpec_typeof_type a, TSpec_typeof_type e =>
    cmpTypeName (path ++ ".operand") a e
  | TSpec_Atomic a, TSpec_Atomic e => cmpTypeName (path ++ ".type") a e
  | _, _ => throw s!"{path}: type specifier constructors differ"

private partial def cmpStructDeclsOpt (path : String)
    (actual expected : Option (List struct_declaration)) : Except String Unit :=
  match actual, expected with
  | none, none => pure ()
  | some a, some e => cmpList path cmpStructDecl 0 a e
  | _, _ => throw s!"{path}: member presence differs"

private partial def cmpEnumeratorsOpt (path : String)
    (actual expected : Option (List (identifier × attributes × Option cabs_expression))) :
    Except String Unit :=
  match actual, expected with
  | none, none => pure ()
  | some a, some e =>
    cmpList path (fun p x y => do
      cmpIdent (p ++ ".name") x.1 y.1
      cmpAttrs (p ++ ".attrs") x.2.1 y.2.1
      match x.2.2, y.2.2 with
      | none, none => pure ()
      | some xv, some yv => cmpExpr (p ++ ".value") xv yv
      | _, _ => throw s!"{p}: enumerator value presence differs") 0 a e
  | _, _ => throw s!"{path}: enumerator presence differs"

private partial def cmpStructDecl (path : String) (actual expected : struct_declaration) :
    Except String Unit :=
  match actual, expected with
  | Struct_declaration aa ats aty aq ag ad,
    Struct_declaration ea es et eq eg ed => do
    cmpAttrs (path ++ ".attrs") aa ea
    cmpAttrs (path ++ ".specifier_attrs") ats es
    cmpList (path ++ ".specifiers") cmpTypeSpecifier 0 aty et
    cmpList (path ++ ".qualifiers") cmpQualifier 0 aq eq
    cmpEq (path ++ ".alignments") (ag.length == eg.length) "alignment specifiers differ"
    cmpList (path ++ ".declarators") cmpStructDeclarator 0 ad ed
  | _, _ => throw s!"{path}: member constructors differ"

private partial def cmpStructDeclarator (path : String) (actual expected : struct_declarator) :
    Except String Unit :=
  match actual, expected with
  | SDecl_simple a, SDecl_simple e => cmpDeclarator (path ++ ".declarator") a e
  | SDecl_bitfield ad aw, SDecl_bitfield ed ew => do
    match ad, ed with
    | some a, some e => cmpDeclarator (path ++ ".declarator") a e
    | none, none => pure ()
    | _, _ => throw s!"{path}: bitfield declarator presence differs"
    cmpExpr (path ++ ".width") aw ew
  | _, _ => throw s!"{path}: struct declarator constructors differ"

private partial def cmpDeclarator (path : String) (actual expected : declarator) :
    Except String Unit :=
  match actual, expected with
  | Declarator ap ad, Declarator ep ed => do
    cmpPointerOpt (path ++ ".pointer") ap ep
    cmpDirect (path ++ ".direct") ad ed

private partial def cmpPointerOpt (path : String) (actual expected : Option pointer_declarator) :
    Except String Unit :=
  match actual, expected with
  | none, none => pure ()
  | some a, some e => cmpPointer path a e
  | _, _ => throw s!"{path}: pointer presence differs"

private partial def cmpPointer (path : String) (actual expected : pointer_declarator) :
    Except String Unit :=
  match actual, expected with
  | PDecl _ aa aq ai, PDecl _ ea eq ei => do
    cmpAttrs (path ++ ".attrs") aa ea
    cmpList (path ++ ".qualifiers") cmpQualifier 0 aq eq
    cmpPointerOpt (path ++ ".inner") ai ei

private partial def cmpDirect (path : String) (actual expected : direct_declarator) :
    Except String Unit :=
  match actual, expected with
  | DDecl_identifier aa ai, DDecl_identifier ea ei => do
    cmpAttrs (path ++ ".attrs") aa ea
    cmpIdent (path ++ ".name") ai ei
  | DDecl_declarator ad, DDecl_declarator ed =>
    cmpDeclarator (path ++ ".declarator") ad ed
  | DDecl_array ad aa, DDecl_array ed ea => do
    cmpDirect (path ++ ".inner") ad ed
    match aa, ea with
    | ADecl _ _ aq _ _, ADecl _ _ eq _ _ =>
      cmpList (path ++ ".array.qualifiers") cmpQualifier 0 aq eq
  | DDecl_function ad ap, DDecl_function ed ep => do
    cmpDirect (path ++ ".inner") ad ed
    cmpParams (path ++ ".params") ap ep
  | _, _ => throw s!"{path}: direct declarator constructors differ"

private partial def cmpParams (path : String) (actual expected : parameter_type_list) :
    Except String Unit :=
  match actual, expected with
  | Params ap av aa, Params ep ev ea => do
    cmpAttrs (path ++ ".attrs") aa ea
    cmpBool (path ++ ".variadic") av ev
    cmpList (path ++ ".parameters") cmpParameter 0 ap ep

private partial def cmpParameter (path : String) (actual expected : parameter_declaration) :
    Except String Unit :=
  match actual, expected with
  | PDeclaration_decl aa aspec ad, PDeclaration_decl ea espec ed => do
    cmpAttrs (path ++ ".attrs") aa ea
    cmpSpecifiers (path ++ ".specifiers") aspec espec
    cmpDeclarator (path ++ ".declarator") ad ed
  | PDeclaration_abs_decl aa aspec ad, PDeclaration_abs_decl ea espec ed => do
    cmpAttrs (path ++ ".attrs") aa ea
    cmpSpecifiers (path ++ ".specifiers") aspec espec
    cmpAbsDeclOpt (path ++ ".declarator") ad ed
  | _, _ => throw s!"{path}: parameter constructors differ"

private partial def cmpSpecifiers (path : String) (actual expected : specifiers) :
    Except String Unit := do
  cmpList (path ++ ".storage") cmpStorage 0 actual.storage_classes expected.storage_classes
  cmpList (path ++ ".specifiers") cmpTypeSpecifier 0 actual.type_specifiers expected.type_specifiers
  cmpList (path ++ ".qualifiers") cmpQualifier 0 actual.type_qualifiers expected.type_qualifiers
  cmpList (path ++ ".function") cmpFuncSpec 0 actual.function_specifiers expected.function_specifiers
  cmpEq (path ++ ".alignments")
    (actual.alignment_specifiers.length = expected.alignment_specifiers.length)
    "alignment specifiers differ"
  cmpAttrs (path ++ ".specifier_attrs") actual.specifier_attributes expected.specifier_attributes

private partial def cmpAbsDeclOpt (path : String) (actual expected : Option abstract_declarator) :
    Except String Unit :=
  match actual, expected with
  | none, none => pure ()
  | some a, some e => cmpAbsDecl path a e
  | _, _ => throw s!"{path}: abstract declarator presence differs"

private partial def cmpAbsDecl (path : String) (actual expected : abstract_declarator) :
    Except String Unit :=
  match actual, expected with
  | AbsDecl_pointer a, AbsDecl_pointer e => cmpPointer (path ++ ".pointer") a e
  | AbsDecl_direct ap ad, AbsDecl_direct ep ed => do
    cmpPointerOpt (path ++ ".pointer") ap ep
    cmpDirectAbs (path ++ ".direct") ad ed
  | _, _ => throw s!"{path}: abstract declarator constructors differ"

private partial def cmpDirectAbs (path : String) (actual expected : direct_abstract_declarator) :
    Except String Unit :=
  match actual, expected with
  | DAbs_abs_declarator a, DAbs_abs_declarator e =>
    cmpAbsDecl (path ++ ".inner") a e
  | DAbs_array ai aa, DAbs_array ei ea => do
    match ai, ei with
    | none, none => pure ()
    | some a, some e => cmpDirectAbs (path ++ ".inner") a e
    | _, _ => throw s!"{path}: array inner declarator presence differs"
    match aa, ea with
    | ADecl _ _ aq _ _, ADecl _ _ eq _ _ =>
      cmpList (path ++ ".array.qualifiers") cmpQualifier 0 aq eq
  | DAbs_function ai ap, DAbs_function ei ep => do
    match ai, ei with
    | none, none => pure ()
    | some a, some e => cmpDirectAbs (path ++ ".inner") a e
    | _, _ => throw s!"{path}: function inner declarator presence differs"
    cmpParams (path ++ ".params") ap ep
  | _, _ => throw s!"{path}: direct abstract declarator constructors differ"

private partial def cmpDeclaration (path : String) (actual expected : cabs_declaration) :
    Except String Unit :=
  match actual, expected with
  | Declaration_base aa aspec ai, Declaration_base ea espec ei => do
    cmpAttrs (path ++ ".attrs") aa ea
    cmpSpecifiers (path ++ ".specifiers") aspec espec
    cmpList (path ++ ".declarators") cmpInitDeclarator 0 ai ei
  | Declaration_static_assert a, Declaration_static_assert e =>
    match a, e with
    | Static_assert ac am, Static_assert ec em => do
      cmpExpr (path ++ ".condition") ac ec
      cmpStringLiteral (path ++ ".message") am em
  | _, _ => throw s!"{path}: declaration constructors differ"

private partial def cmpStringLiteral (path : String) (actual expected : cabs_string_literal) :
    Except String Unit :=
  match actual, expected with
  | (none, a), (none, e) =>
    cmpList (path ++ ".parts")
      (fun p x y => cmpList (p ++ ".chars") (fun q c d => cmpStr q c d) 0 x.2 y.2) 0 a e
  | _, _ => throw s!"{path}: string literal encoding differs or is not compared"

private partial def cmpInitDeclarator (path : String) (actual expected : init_declarator) :
    Except String Unit :=
  match actual, expected with
  | InitDecl _ ad ai, InitDecl _ ed ei => do
    cmpDeclarator (path ++ ".declarator") ad ed
    match ai, ei with
    | none, none => pure ()
    | some a, some e => cmpInitializer (path ++ ".initializer") a e
    | _, _ => throw s!"{path}: initializer presence differs"

private partial def cmpInitializer (path : String) (actual expected : initializer_) :
    Except String Unit :=
  match actual, expected with
  | Init_expr a, Init_expr e => cmpExpr (path ++ ".expr") a e
  | Init_list _ a, Init_list _ e => cmpList (path ++ ".entries") cmpInitPair 0 a e
  | _, _ => throw s!"{path}: initializer constructors differ"

private partial def cmpInitPair (path : String)
    (actual expected : Option (List designator) × initializer_) :
    Except String Unit :=
  match actual, expected with
  | (none, ai), (none, ei) => cmpInitializer (path ++ ".init") ai ei
  | (some _, _), _ => throw s!"{path}: designators are not compared by this row"
  | _, (some _, _) => throw s!"{path}: designators are not compared by this row"

private partial def cmpExternal (path : String) (actual expected : external_declaration) :
    Except String Unit :=
  match actual, expected with
  | EDecl_decl a, EDecl_decl e => cmpDeclaration (path ++ ".decl") a e
  | _, _ => throw s!"{path}: external declaration constructors differ"

private partial def compareTU (actual expected : translation_unit) : Except String Unit :=
  match actual, expected with
  | TUnit a, TUnit e => cmpList "decls" cmpExternal 0 a e

end

/-! ## Declaration-row helpers -/

mutual

private def directName? (d : direct_declarator) : Option String :=
  match d with
  | DDecl_identifier _ (Identifier _ name) => some name
  | DDecl_declarator d' => declName? d'
  | DDecl_array d' _ => directName? d'
  | DDecl_function d' _ => directName? d'

private def declName? (d : declarator) : Option String :=
  match d with
  | Declarator _ dd => directName? dd

end

private def externalName? (e : external_declaration) : Option String :=
  match e with
  | EDecl_decl (Declaration_base _ _ (InitDecl _ d _ :: _)) => declName? d
  | _ => none

private def findExternal (name : String) (tu : translation_unit) :
    Option external_declaration :=
  match tu with
  | TUnit ds => ds.find? (fun d => externalName? d = some name)

private def tuDecls (tu : translation_unit) : List external_declaration :=
  match tu with
  | TUnit ds => ds

private def findRecord (tag : String) (tu : translation_unit) :
    Option cabs_declaration :=
  (tuDecls tu).findSome? (fun d =>
    match d with
    | EDecl_decl c@(Declaration_base _ specs _) =>
      if specs.type_specifiers.any (fun s =>
          match s with
          | TSpec _ (TSpec_struct _ (some (Identifier _ t)) _) => t == tag
          | _ => false) then some c else none
    | _ => none)

private def importFixture (astPath layoutPath : String) :
    IO (Except String translation_unit) := do
  match (← readFileOr astPath) with
  | .error e => pure (.error e)
  | .ok astText =>
    match (← readFileOr layoutPath) with
    | .error e => pure (.error e)
    | .ok layoutText =>
      match importUnit roots astText layoutText with
      | .ok tu => pure (.ok tu)
      | .error e =>
        pure (.error s!"refused {repr e.kind} construct={e.construct} at {showPos e.position}: {e.message}")

private def importAst (astPath : String) : IO (Except String translation_unit) := do
  match (← readFileOr astPath) with
  | .error e => pure (.error e)
  | .ok astText =>
    pure (match importUnit roots astText "" with
      | .ok tu => .ok tu
      | .error e =>
        .error s!"refused {repr e.kind} construct={e.construct} at {showPos e.position}: {e.message}")

private def expectedRefusal (actual : Except ImportError translation_unit)
    (kind : ImportErrorKind) (construct : String) (position : Pos) : Except String Unit :=
  match actual with
  | .ok _ => throw s!"expected a {repr kind} refusal, the import succeeded"
  | .error e => do
    if e.kind != kind then
      throw s!"expected kind {repr kind}, got {repr e.kind} ({e.construct}: {e.message})"
    if e.construct != construct then
      throw s!"expected construct \"{construct}\", got \"{e.construct}\""
    if e.position != position then
      throw s!"expected position {showPos position}, got {showPos e.position}"

/-! ## type-expansion -/

private def isUnsignedLong (specs : List cabs_type_specifier) : Bool :=
  match specs with
  | [TSpec _ TSpec_unsigned, TSpec _ TSpec_long] => true
  | _ => false

private def paramSpecifiers (p : parameter_declaration) :
    Option (List cabs_type_specifier) :=
  match p with
  | PDeclaration_decl _ specs _ => some specs.type_specifiers
  | PDeclaration_abs_decl _ specs _ => some specs.type_specifiers

private def functionParams (decl : cabs_declaration) :
    Option (parameter_type_list) :=
  match decl with
  | Declaration_base _ _ (InitDecl _ (Declarator _ (DDecl_function _ params)) _ :: _) =>
    some params
  | _ => none

private def typeExpansionRow (t0 : Tally) : IO Tally := do
  let checkMallocResult : Except String Unit ← match (← importAst mallocarrayPath) with
    | .error e => pure (.error e)
    | .ok tu =>
      match findExternal "mallocarray" tu with
      | none => pure (.error "mallocarray: no imported declaration")
      | some (EDecl_decl decl) =>
        match functionParams decl with
        | none => pure (.error "mallocarray: imported declaration is not a function declarator")
        | some (Params ps _ _) =>
          if ps.length != 2 then
            pure (.error s!"mallocarray: expected 2 parameters, got {ps.length}")
          else
            match ps.map paramSpecifiers with
            | [some a, some b] =>
              if isUnsignedLong a && isUnsignedLong b then pure (.ok ())
              else pure (.error "mallocarray: expected both parameters to expand to [unsigned long]")
            | _ => pure (.error "mallocarray: unreadable parameter specifiers")
      | some _ => pure (.error "mallocarray: unexpected declaration form")
  let checkCleanupResult : Except String Unit ← match (← importAst prototypesTypedefPath) with
    | .error e => pure (.error e)
    | .ok tu =>
      match findExternal "add_cleanup" tu with
      | none => pure (.error "add_cleanup: no imported declaration")
      | some (EDecl_decl decl) =>
        match functionParams decl with
        | none => pure (.error "add_cleanup: imported declaration is not a function declarator")
        | some (Params ps _ _) =>
          match ps with
          | PDeclaration_decl _ specs _ :: _ =>
            match specs.type_specifiers with
            | [TSpec _ (TSpec_name (Identifier _ "cleanup_function"))] => pure (.ok ())
            | _ => pure (.error "add_cleanup: expected the first parameter's specifier to be TSpec_name cleanup_function")
          | _ => pure (.error "add_cleanup: first parameter is not a named declaration")
      | some _ => pure (.error "add_cleanup: unexpected declaration form")
  pureRow t0 "type-expansion"
    (match checkMallocResult with
     | .error e => .error e
     | .ok () => checkCleanupResult)

/-! ## type-system-typedef -/

private def declSpecifiers (decl : cabs_declaration) :
    Option (specifiers × declarator) :=
  match decl with
  | Declaration_base _ specs (InitDecl _ d _ :: _) => some (specs, d)
  | _ => none

private def pointerDepth (d : declarator) : Nat :=
  match d with
  | Declarator p _ => ptrDepth p
where
  ptrDepth : Option pointer_declarator → Nat
    | none => 0
    | some (PDecl _ _ _ inner) => 1 + ptrDepth inner

private def hasStructTag (name : String) (specs : List cabs_type_specifier) : Bool :=
  match specs with
  | [TSpec _ (TSpec_struct _ (some (Identifier _ tag)) none)] => tag = name
  | _ => false

private def hasNameSpec (name : String) (specs : List cabs_type_specifier) : Bool :=
  match specs with
  | [TSpec _ (TSpec_name (Identifier _ n))] => n = name
  | _ => false

private def systemTypedefRow (t0 : Tally) : IO Tally := do
  let checkChain : Except String Unit ← match (← importAst systemTypedefPath) with
    | .error e => pure (.error e)
    | .ok tu =>
      match findExternal "data" tu with
      | none => pure (.error "data: no imported declaration")
      | some (EDecl_decl decl) =>
        match declSpecifiers decl with
        | none => pure (.error "data: unreadable declaration")
        | some (specs, d) =>
          if hasStructTag "__user_cap_data_struct" specs.type_specifiers &&
              pointerDepth d == 2 then pure (.ok ())
          else pure (.error s!"data: expected a two-level pointer to struct __user_cap_data_struct, got depth {pointerDepth d}")
      | some _ => pure (.error "data: unexpected declaration form")
  let checkOpaqueResult : Except String Unit ← match (← importAst systemTypedefPath) with
    | .error e => pure (.error e)
    | .ok tu =>
      match findExternal "fp" tu with
      | none => pure (.error "fp: no imported declaration")
      | some (EDecl_decl decl) =>
        match declSpecifiers decl with
        | none => pure (.error "fp: unreadable declaration")
        | some (specs, d) =>
          if hasStructTag "_IO_FILE" specs.type_specifiers && pointerDepth d == 1 then
            pure (.ok ())
          else pure (.error s!"fp: expected a pointer to the opaque struct _IO_FILE, got depth {pointerDepth d}")
      | some _ => pure (.error "fp: unexpected declaration form")
  let checkProjectResult : Except String Unit ← match (← importAst systemTypedefProjectPath) with
    | .error e => pure (.error e)
    | .ok tu =>
      match findExternal "cleanup" tu with
      | none => pure (.error "cleanup: no imported declaration")
      | some (EDecl_decl decl) =>
        match declSpecifiers decl with
        | none => pure (.error "cleanup: unreadable declaration")
        | some (specs, _) =>
          if hasNameSpec "cleanup_function" specs.type_specifiers then pure (.ok ())
          else pure (.error "cleanup: expected the specifier to be TSpec_name cleanup_function")
      | some _ => pure (.error "cleanup: unexpected declaration form")
  pureRow t0 "type-system-typedef"
    (match checkChain with
     | .error e => .error e
     | .ok () =>
       match checkOpaqueResult with
       | .error e => .error e
       | .ok () => checkProjectResult)

/-! ## type-grammar-refusal -/

private def typeGrammarRefusalRow (t0 : Tally) : IO Tally := do
  match (← readFileOr fieldAnonymousPath) with
  | .error e =>
    IO.eprintln s!"setup: {e}"
    pure { t0 with failed := t0.failed + 1 }
  | .ok astText =>
    match (← readFileOr fieldNamedPath) with
    | .error e =>
      IO.eprintln s!"setup: {e}"
      pure { t0 with failed := t0.failed + 1 }
    | .ok twinText =>
      let anonymous :=
        "struct (unnamed struct at /src/lib/prototypes.h:21:9)"
      let expectedPosition : Pos := { file := "/src/lib/prototypes.h", line := 21, col := 36 }
      let check := expectedRefusal (importUnit roots astText "")
        ImportErrorKind.unresolvedType anonymous expectedPosition
      let checkTwin : Except String Unit :=
        match importUnit roots twinText "" with
        | .error e =>
          .error s!"twin refused {repr e.kind} construct={e.construct}: {e.message}"
        | .ok tu =>
          match findRecord "anon_holder" tu with
          | none => .error "twin: no imported anon_holder record"
          | some (Declaration_base _ specs _) =>
            (match specs.type_specifiers with
             | [TSpec _ (TSpec_struct _ (some (Identifier _ "anon_holder")) (some [Struct_declaration _ _ fieldSpecs _ _ _]))] =>
               if hasStructTag "anon_inner" fieldSpecs then .ok ()
               else .error "twin: expected the field type to be struct anon_inner"
             | _ => .error "twin: expected the anon_holder record")
          | some _ => .error "twin: unexpected declaration form"
      pureRow t0 "type-grammar-refusal"
        (match check with
         | .error e => .error e
         | .ok () => checkTwin)

/-! ## typeof-operand -/

private def typeofExprOf (specs : List cabs_type_specifier) :
    Option cabs_expression :=
  match specs with
  | [TSpec _ (TSpec_typeof_expr e)] => some e
  | _ => none

private def isZeroInit (e : cabs_expression) : Bool :=
  match e with
  | CabsExpression _ (CabsEconst (CabsInteger_const ("0", none))) => true
  | _ => false

/-- Check a compound literal of `base` (optionally `const`) holding one zero
entry, which is what each association expression of the printed `_Generic`
macro spells. -/
private def checkCompound (path : String) (e : cabs_expression)
    (base : cabs_type_specifier_) (wantConst : Bool) : Except String Unit :=
  match e with
  | CabsExpression _ (CabsEcompound (Type_name _ specs quals _ _) entries) =>
    if specs != [ts base] then
      throw s!"{path}: compound literal type specifiers differ"
    else if (quals == [Q_const]) != wantConst then
      throw s!"{path}: compound literal qualifiers differ"
    else match entries with
      | [(none, Init_expr v)] =>
        if isZeroInit v then pure ()
        else throw s!"{path}: compound literal entry is not the zero constant"
      | _ => throw s!"{path}: compound literal is not a one-entry list"
  | _ => throw s!"{path}: association expression is not a compound literal"

/-- Check a `_Generic` association's type: `base` (optionally `const`) behind one
pointer, which is what the printed macro spells (`const char *`, `void *`, …). -/
private def checkAssocType (path : String) (tn : type_name)
    (base : cabs_type_specifier_) (wantConst : Bool) : Except String Unit :=
  match tn with
  | Type_name _ specs quals _ abs =>
    if specs != [ts base] then
      throw s!"{path}: association type specifiers differ"
    else if (quals == [Q_const]) != wantConst then
      throw s!"{path}: association type qualifiers differ"
    else match abs with
      | some (AbsDecl_pointer _) => pure ()
      | _ => throw s!"{path}: association type is not a pointer"

private def typeofOperandRow (t0 : Tally) : IO Tally := do
  let check : Except String Unit ← match (← importAst getnumTypeofPath) with
    | .error e => pure (.error e)
    | .ok tu =>
      match findExternal "endp_" tu with
      | none => pure (.error "endp_: no imported declaration")
      | some (EDecl_decl decl) =>
        match declSpecifiers decl with
        | none => pure (.error "endp_: unreadable declaration")
        | some (specs, d) =>
          if pointerDepth d != 2 then
            pure (.error s!"endp_: expected a two-level pointer declarator, got depth {pointerDepth d}")
          else match typeofExprOf specs.type_specifiers with
          | none => pure (.error "endp_: expected the specifier to be TSpec_typeof_expr")
          | some e =>
            match e with
            | CabsExpression _ (CabsEgeneric control assocs) =>
              match control with
              | CabsExpression _ (CabsEident (Identifier _ "gidstr")) =>
                if assocs.length != 4 then
                  pure (.error s!"_Generic: expected 4 associations, got {assocs.length}")
                else match assocs with
                  | [GA_type t1 e1, GA_type t2 e2, GA_type t3 e3, GA_type t4 e4] => do
                    let checks : List (Except String Unit) :=
                      [checkAssocType "_Generic[0].type" t1 TSpec_char true,
                       checkAssocType "_Generic[1].type" t2 TSpec_void true,
                       checkAssocType "_Generic[2].type" t3 TSpec_char false,
                       checkAssocType "_Generic[3].type" t4 TSpec_void false,
                       checkCompound "_Generic[0].expr" e1 TSpec_char true,
                       checkCompound "_Generic[1].expr" e2 TSpec_char true,
                       checkCompound "_Generic[2].expr" e3 TSpec_char false,
                       checkCompound "_Generic[3].expr" e4 TSpec_char false]
                    pure (checks.foldl (fun acc r => match acc, r with
                      | .error _, _ => acc
                      | .ok (), .error e => .error e
                      | .ok (), .ok () => .ok ()) (.ok ()))
                  | _ => pure (.error "_Generic: associations are not the expected four type associations")
              | _ => pure (.error "endp_: the _Generic controlling expression is not the identifier gidstr")
            | _ => pure (.error "endp_: the typeof operand is not a _Generic selection")
      | some _ => pure (.error "endp_: unexpected declaration form")
  let checkTwinResult : Except String Unit ← match (← importAst getnumPlainPath) with
    | .error e => pure (.error e)
    | .ok tu =>
      match findExternal "endp_" tu with
      | none => pure (.error "twin: no imported declaration")
      | some (EDecl_decl decl) =>
        match declSpecifiers decl with
        | none => pure (.error "twin: unreadable declaration")
        | some (specs, _) =>
          match specs.type_specifiers with
          | [TSpec _ TSpec_int] => pure (.ok ())
          | _ => pure (.error "twin: expected the specifier to be TSpec_int")
      | some _ => pure (.error "twin: unexpected declaration form")
  pureRow t0 "typeof-operand"
    (match check with
     | .error e => .error e
     | .ok () => checkTwinResult)

/-! ## decls-tu -/

private def simplePtr (inner : Option pointer_declarator) : pointer_declarator :=
  PDecl u (Attrs []) [] inner

private def fieldOf (name : String) (spec : cabs_type_specifier_)
    (ptr : Nat) : struct_declaration :=
  let rec chain : Nat → Option pointer_declarator
    | 0 => none
    | n + 1 => some (simplePtr (chain n))
  Struct_declaration (Attrs []) (Attrs []) [ts spec] [] []
    [SDecl_simple (Declarator (chain ptr) (DDecl_identifier (Attrs []) (ident name)))]

private def emptySpecifiers : specifiers :=
  { storage_classes := []
    type_specifiers := []
    type_qualifiers := []
    function_specifiers := []
    alignment_specifiers := []
    specifier_attributes := Attrs [] }

private def commonioEntryFields : List struct_declaration :=
  [fieldOf "line" TSpec_char 1,
   fieldOf "eptr" TSpec_void 1,
   fieldOf "prev" (TSpec_struct (Attrs []) (some (ident "commonio_entry")) none) 1,
   fieldOf "next" (TSpec_struct (Attrs []) (some (ident "commonio_entry")) none) 1,
   Struct_declaration (Attrs []) (Attrs []) [ts TSpec_Bool] [] []
     [SDecl_bitfield
       (some (Declarator none (DDecl_identifier (Attrs []) (ident "changed"))))
       (CabsExpression u (CabsEconst (CabsInteger_const ("1", none))))]]

private def commonioEntrySpecs : specifiers :=
  { emptySpecifiers with
    type_specifiers :=
      [ts (TSpec_struct (Attrs []) (some (ident "commonio_entry"))
        (some commonioEntryFields))] }

private def expectedCommonioEntry : translation_unit :=
  TUnit [EDecl_decl (Declaration_base (Attrs []) commonioEntrySpecs [])]

private def enumSpec (tag : String)
    (enumerators : List (identifier × attributes × Option cabs_expression)) :
    cabs_type_specifier :=
  ts (TSpec_enum (Attrs []) (some (ident tag)) (some enumerators))

private def enumerator (name : String) (value : Nat) :
    identifier × attributes × Option cabs_expression :=
  (ident name, Attrs [],
   some (CabsExpression u (CabsEconst (CabsInteger_const (toString value, none)))))

private def expectedSubidEnums : translation_unit :=
  TUnit
    [EDecl_decl (Declaration_base (Attrs [])
      { emptySpecifiers with
        type_specifiers := [enumSpec "subid_type" [enumerator "ID_TYPE_UID" 1,
                                                   enumerator "ID_TYPE_GID" 2]] } []),
     EDecl_decl (Declaration_base (Attrs [])
      { emptySpecifiers with
        type_specifiers := [enumSpec "subid_status"
          [enumerator "SUBID_STATUS_SUCCESS" 0,
           enumerator "SUBID_STATUS_UNKNOWN_USER" 1,
           enumerator "SUBID_STATUS_ERROR_CONN" 2,
           enumerator "SUBID_STATUS_ERROR" 3]] } [])]

private def declsEnumsRow (t0 : Tally) : IO Tally := do
  match (← importAst subidEnumsPath) with
  | .error e => pureRow t0 "decls-enums" (.error e)
  | .ok tu => pureRow t0 "decls-enums" (compareTU tu expectedSubidEnums)

private def declsTuRow (t0 : Tally) : IO Tally := do
  match (← importFixture commonioEntryPath commonioEntryLayoutPath) with
  | .error e => pureRow t0 "decls-tu" (.error e)
  | .ok tu => pureRow t0 "decls-tu" (compareTU tu expectedCommonioEntry)

/-! ## decls mode -/

private def typeofOperandRefusalRow (t0 : Tally) : IO Tally := do
  let check : Except String Unit :=
    match (← readFileOr typeofRefusalPath) with
    | .error e => .error e
    | .ok astText =>
      let construct := "typeof (sizeof (int)) **"
      let position : Pos := { file := "/src/lib/atoi/getnum.h", line := 33, col := 14 }
      expectedRefusal (importUnit roots astText "")
        ImportErrorKind.unresolvedType construct position
  let checkTwin : Except String Unit :=
    match (← readFileOr typeofRefusalTwinPath) with
    | .error e => .error e
    | .ok astText =>
      match importUnit roots astText "" with
      | .error e =>
        .error s!"twin refused {repr e.kind} construct={e.construct}: {e.message}"
      | .ok tu =>
        match findExternal "endp_" tu with
        | none => .error "twin: no imported declaration"
        | some (EDecl_decl decl) =>
          match declSpecifiers decl with
          | none => .error "twin: unreadable declaration"
          | some (specs, d) =>
            match specs.type_specifiers, typeofExprOf specs.type_specifiers with
            | [TSpec _ (TSpec_typeof_expr (CabsExpression _ (CabsEident (Identifier _ "gidstr"))))], some _ =>
              if pointerDepth d == 2 then .ok ()
              else .error s!"twin: expected a two-level pointer declarator, got depth {pointerDepth d}"
            | _, _ => .error "twin: expected TSpec_typeof_expr of the identifier gidstr"
        | some _ => .error "twin: unexpected declaration form"
  pureRow t0 "typeof-operand-refusal"
    (match check with
     | .error e => .error e
     | .ok () => checkTwin)

private def declsFixtures : List String :=
  [mallocarrayPath, prototypesTypedefPath, systemTypedefPath,
   systemTypedefProjectPath, fieldAnonymousPath, fieldNamedPath,
   getnumTypeofPath, getnumPlainPath, typeofRefusalPath, typeofRefusalTwinPath,
   subidEnumsPath, commonioEntryPath, commonioEntryLayoutPath]

private def runDecls (t0 : Tally) : IO (Except UInt32 Tally) := do
  -- A missing fixture is a setup error: no row runs for it.
  for path in declsFixtures do
    match (← readFileOr path) with
    | .error e =>
      IO.eprintln s!"setup: {e}"
      return .error 2
    | .ok _ => pure ()
  let t ← typeExpansionRow t0
    let t ← systemTypedefRow t
    let t ← typeGrammarRefusalRow t
    let t ← typeofOperandRow t
    let t ← typeofOperandRefusalRow t
    let t ← declsEnumsRow t
    let t ← declsTuRow t
    pure (.ok t)

end ImportRun

def main (args : List String) : IO UInt32 := do
  match ImportRun.parseArgs args with
  | .error msg =>
    IO.eprintln msg
    return 2
  | .ok .help =>
    IO.println ImportRun.usage
    return 0
  | .ok (.run modes) =>
    let mut t : ImportRun.Tally := {}
    for mode in modes do
      match mode with
      | .read =>
        match (← ImportRun.runRead t) with
        | .ok t' => t := t'
        | .error code => return code
      | .decls =>
        match (← ImportRun.runDecls t) with
        | .ok t' => t := t'
        | .error code => return code
    IO.println s!"{t.passed} passed, {t.failed} failed"
    return if t.failed = 0 then 0 else 1
