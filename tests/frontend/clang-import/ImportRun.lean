/-
  Driver for the Clang printed-text-AST importer harness.

  usage: ImportRun.lean [--read] [--decls] [--exprs] [--refusals]
    [--corpus --dumps DIR --source DIR --build DIR --reference FILE]
    [--equivalence --dumps DIR] [--help]

  `--read` reads the committed excerpt `fixtures/open-decls.ast.txt` and the
  crafted `fixtures/nested-project.ast.txt` and `fixtures/association.ast.txt`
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

  `--decls` reads the committed declaration excerpts and checks eight rows:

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
  - `decls-enums`           the `subid_type` and `subid_status` enum declarations
                            with their enumerators;
  - `decls-tu`              the `commonio_entry` record's imported translation
                            unit equals the expected Cabs, with the bitfield
                            width from the layout excerpt;
  - `decls-typedef-tu`      the `cleanup_function` function-pointer typedef and
                            the two prototype declarations' imported translation
                            unit equals the expected Cabs.

  `--exprs` reads the expression and statement excerpts and checks seven rows:

  - `exprs-tu`        the `samedev_openat` definition's imported translation
                      unit equals the expected Cabs (a call whose arguments are
                      the bare operands of their implicit casts, a `sizeof`
                      type form, an initializer list and a return), and every
                      literal in the excerpt is bound-checked;
  - `exprs-generic`   a statement expression whose block's last statement is
                      the value, the `_Generic` selection emitted as the
                      selected association only, and its one-entry compound
                      literal;
  - `exprs-members`   an `if` condition, a `->value` member access as
                      `CabsEmemberofptr`, a `(void *)0` C-style cast and a
                      bound-checked string literal;
  - `exprs-gnu-cond`  a GNU `?:` as `CabsEcondGNU` with both opaque children
                      dropped;
  - `exprs-coverage`  the ten expression constructs the slice pins, each
                      claimed by the row that exercises it and that row passing;
  - `predefined-value`  a `PredefinedExpr`'s emitted bytes equal its
                        `StringLiteral` child and `#bytes + 1 == N`;
  - `exprs-for-init`    a `for`-initializer with two declared names is one
                        `FC_decl` whose `Declaration_base` has both `InitDecl`s.

  `--refusals` reads the refusal excerpts and checks the refusal rows and their
  twins:

  - `refuse-recovery` / `twin-recovery`
  - `refuse-atomic` / `twin-atomic`
  - `refuse-unknown` / `twin-unknown`

  `--corpus` imports the 18 units `c/newuidmap/admission/closure.tsv` names
  (`kind = tu`) from `--dumps`, with `--source` and `--build` as the project
  roots, and checks:

  - `corpus-<unit>`     the unit's observed outcome, `ok` or
                        `kind construct file:line:col`;
  - `corpus-derived`    every observed outcome equals the expectation derived
                        from `census.tsv` and the refused-kind table: a unit
                        imports exactly when its census row names no refused
                        kind, and otherwise is refused at the first refused
                        kind node in document order of the projected forest;
  - `census-<unit>`     the reader's per-kind project census equals the pinned
                        `census.tsv` rows for that unit;
  - `census-reference`  the pinned `census.tsv` equals `ast-census.py`'s
                        reading of the same dumps (`--reference`, a file
                        `check.sh` produces from the script);
  - `sig-<unit>`        every imported function definition's name is a word in
                        the project file its presumed location names, or, where
                        a macro produced the name, in the unit's preprocessed
                        text (`--dumps/pp/<unit>.i`); for the `open` unit it
                        also occurs on the presumed line.

  `--equivalence` reads the three committed equivalence dumps
  `--dumps/eq-<stem>.ast.txt` and the matching committed `.i` text, imports and
  parses the same unit by the two routes, translates both, and checks that they
  agree: the two `Program`s are equal when both are accepted, and the refusal
  kind, construct and position are equal when both are refused. Rows:
  `equivalence-signature`, `equivalence-admitted`, `equivalence-refused`.

  `--docs` reads `docs/planning/newuidmap-refinement-importer.md` and
  `census.tsv`, builds the de-duplicated required-token list (every distinct
  census kind plus the driver's fixed vocabulary), and checks one row,
  `docs-page`: each token must occur in the page text. Its in-memory control
  deletes every `TSpec_typeof_expr` from a copy and requires exactly that token
  to be reported missing. The row checks presence, not placement.

  With no argument `--read` runs. Rows are `PASS <row>` or `FAIL <row>:
  <detail>`; the run ends with `N passed, M failed`. Exit status: 0 when every
  row passed, 1 on a row failure, 2 on a usage or setup error.
-/
import Sealean.C.Frontend.ClangImport
import Sealean.C.Frontend.Parser
import Sealean.C.Frontend.Translate
import Sealean.C.Source.Program

open Sealean.C.Frontend.ClangAst
open Sealean.C.Frontend.ClangImport
open Sealean.C.Frontend.Parser
open Sealean.C.Frontend.Translate
open Sealean.C.Source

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

private def openBodyPath : String := fixtures ++ "/open-body.ast.txt"

private def forMultiDeclPath : String := fixtures ++ "/for-multi-decl.ast.txt"

private def getnumGenericPath : String := fixtures ++ "/getnum-generic.ast.txt"

private def exprMembersPath : String := fixtures ++ "/expr-members.ast.txt"

private def gnuCondPath : String := fixtures ++ "/gnu-cond.ast.txt"

private def predefinedPath : String := fixtures ++ "/predefined-value.ast.txt"

private def refusalRecoveryPath : String := fixtures ++ "/refusal-recovery.ast.txt"

private def twinRecoveryPath : String := fixtures ++ "/twin-recovery.ast.txt"

private def refusalAtomicPath : String := fixtures ++ "/refusal-atomic.ast.txt"

private def twinAtomicPath : String := fixtures ++ "/twin-atomic.ast.txt"

private def refusalUnknownPath : String := fixtures ++ "/refusal-unknown.ast.txt"

private def twinUnknownPath : String := fixtures ++ "/twin-unknown.ast.txt"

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
  | exprs
  | refusals
  | corpus
  | equivalence
  | docs
  deriving BEq

/-- The corpus mode's inputs, accumulated from its option arguments. -/
private structure OptAcc where
  dumps : Option String := none
  source : Option String := none
  build : Option String := none
  reference : Option String := none

private inductive Request where
  | help
  | run (modes : List Mode) (opts : OptAcc)

private def usage : String :=
  "usage: ImportRun.lean [--read] [--decls] [--exprs] [--refusals] \
    [--corpus --dumps DIR --source DIR --build DIR --reference FILE] \
    [--equivalence --dumps DIR] [--docs] [--help]"

private def parseArgs (args : List String) : Except String Request :=
  let rec go (modes : List Mode) (acc : OptAcc) :
      List String → Except String Request
    | [] =>
      if modes.isEmpty then .error usage else .ok (.run modes.reverse acc)
    | "--read" :: rest => go (.read :: modes) acc rest
    | "--decls" :: rest => go (.decls :: modes) acc rest
    | "--exprs" :: rest => go (.exprs :: modes) acc rest
    | "--refusals" :: rest => go (.refusals :: modes) acc rest
    | "--corpus" :: rest => go (.corpus :: modes) acc rest
    | "--equivalence" :: rest => go (.equivalence :: modes) acc rest
    | "--docs" :: rest => go (.docs :: modes) acc rest
    | "--dumps" :: v :: rest => go modes { acc with dumps := some v } rest
    | "--source" :: v :: rest => go modes { acc with source := some v } rest
    | "--build" :: v :: rest => go modes { acc with build := some v } rest
    | "--reference" :: v :: rest =>
      go modes { acc with reference := some v } rest
    | _ => .error usage
  match args with
  | [] => .ok (.run [.read] {})
  | ["--help"] => .ok .help
  | _ => go [] {} args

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
  | CabsEcall af aa aattr, CabsEcall ef ea eattr => do
    cmpExpr (path ++ ".callee") af ef
    cmpList (path ++ ".args") cmpExpr 0 aa ea
    match aattr, eattr with
    | none, none => pure ()
    | some a, some e => cmpAttrs (path ++ ".attrs") a e
    | _, _ => throw s!"{path}: call attribute presence differs"
  | CabsEmemberof ab ai, CabsEmemberof eb ei => do
    cmpExpr (path ++ ".base") ab eb
    cmpIdent (path ++ ".name") ai ei
  | CabsEmemberofptr ab ai, CabsEmemberofptr eb ei => do
    cmpExpr (path ++ ".base") ab eb
    cmpIdent (path ++ ".name") ai ei
  | CabsEsubscript ab ai, CabsEsubscript eb ei => do
    cmpExpr (path ++ ".base") ab eb
    cmpExpr (path ++ ".index") ai ei
  | CabsEcond ac athen ae, CabsEcond ec ethen ee => do
    cmpExpr (path ++ ".cond") ac ec
    cmpExpr (path ++ ".then") athen ethen
    cmpExpr (path ++ ".else") ae ee
  | CabsEcondGNU ac af, CabsEcondGNU ec ef => do
    cmpExpr (path ++ ".control") ac ec
    cmpExpr (path ++ ".false") af ef
  | CabsEpreincr ae, CabsEpreincr ee => cmpExpr (path ++ ".expr") ae ee
  | CabsEpostincr ae, CabsEpostincr ee => cmpExpr (path ++ ".expr") ae ee
  | CabsEpredecr ae, CabsEpredecr ee => cmpExpr (path ++ ".expr") ae ee
  | CabsEpostdecr ae, CabsEpostdecr ee => cmpExpr (path ++ ".expr") ae ee
  | CabsEgcc_statement as_, CabsEgcc_statement es_ =>
    cmpList (path ++ ".statements") cmpStatement 0 as_ es_
  | CabsEva_arg ae aty, CabsEva_arg ee ety => do
    cmpExpr (path ++ ".expr") ae ee
    cmpTypeName (path ++ ".type") aty ety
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

private partial def cmpForClause (path : String) (actual expected : for_clause) :
    Except String Unit :=
  match actual, expected with
  | FC_expr a, FC_expr e => cmpExpr (path ++ ".expr") a e
  | FC_decl _ a, FC_decl _ e => cmpDeclaration (path ++ ".decl") a e
  | _, _ => throw s!"{path}: for-clause constructors differ"

private partial def cmpStatement (path : String) (actual expected : cabs_statement) :
    Except String Unit :=
  match actual, expected with
  | CabsStatement _ aa as_, CabsStatement _ ea es_ => do
    cmpAttrs (path ++ ".attrs") aa ea
    cmpStatement_ path as_ es_

private partial def cmpStatement_ (path : String) (actual expected : cabs_statement_) :
    Except String Unit :=
  match actual, expected with
  | CabsSblock a, CabsSblock e => cmpList (path ++ ".statements") cmpStatement 0 a e
  | CabsSdecl a, CabsSdecl e => cmpDeclaration (path ++ ".decl") a e
  | CabsSexpr a, CabsSexpr e => cmpExpr (path ++ ".expr") a e
  | CabsSif ac athen ae, CabsSif ec ethen ee => do
    cmpExpr (path ++ ".cond") ac ec
    cmpStatement (path ++ ".then") athen ethen
    match ae, ee with
    | none, none => pure ()
    | some a, some e => cmpStatement (path ++ ".else") a e
    | _, _ => throw s!"{path}: if-statement else presence differs"
  | CabsSswitch ac ab, CabsSswitch ec eb => do
    cmpExpr (path ++ ".cond") ac ec
    cmpStatement (path ++ ".body") ab eb
  | CabsSwhile ac ab, CabsSwhile ec eb => do
    cmpExpr (path ++ ".cond") ac ec
    cmpStatement (path ++ ".body") ab eb
  | CabsSdo ac ab, CabsSdo ec eb => do
    cmpExpr (path ++ ".cond") ac ec
    cmpStatement (path ++ ".body") ab eb
  | CabsSfor ai ac au ab, CabsSfor ei ec eu eb => do
    match ai, ei with
    | none, none => pure ()
    | some a, some e => cmpForClause (path ++ ".init") a e
    | _, _ => throw s!"{path}: for-clause initializer presence differs"
    match ac, ec with
    | none, none => pure ()
    | some a, some e => cmpExpr (path ++ ".cond") a e
    | _, _ => throw s!"{path}: for-clause condition presence differs"
    match au, eu with
    | none, none => pure ()
    | some a, some e => cmpExpr (path ++ ".update") a e
    | _, _ => throw s!"{path}: for-clause update presence differs"
    cmpStatement (path ++ ".body") ab eb
  | CabsScase av ab, CabsScase ev eb => do
    cmpExpr (path ++ ".value") av ev
    cmpStatement (path ++ ".body") ab eb
  | CabsSdefault ab, CabsSdefault eb => cmpStatement (path ++ ".body") ab eb
  | CabsSlabel ai ab, CabsSlabel ei eb => do
    cmpIdent (path ++ ".label") ai ei
    cmpStatement (path ++ ".body") ab eb
  | CabsSgoto ai, CabsSgoto ei => cmpIdent (path ++ ".label") ai ei
  | CabsSbreak, CabsSbreak => pure ()
  | CabsScontinue, CabsScontinue => pure ()
  | CabsSreturn ae, CabsSreturn ee => do
    match ae, ee with
    | none, none => pure ()
    | some a, some e => cmpExpr (path ++ ".expr") a e
    | _, _ => throw s!"{path}: return operand presence differs"
  | CabsSnull, CabsSnull => pure ()
  | CabsScaseGNU al ah ab, CabsScaseGNU el eh eb => do
    cmpExpr (path ++ ".low") al el
    cmpExpr (path ++ ".high") ah eh
    cmpStatement (path ++ ".body") ab eb
  | _, _ => throw s!"{path}: statement constructors differ"

private partial def cmpFunctionDef (path : String) (actual expected : function_definition) :
    Except String Unit :=
  match actual, expected with
  | FunDef _ aa asp ad ab, FunDef _ ea esp ed eb => do
    cmpAttrs (path ++ ".attrs") aa ea
    cmpSpecifiers (path ++ ".specifiers") asp esp
    cmpDeclarator (path ++ ".declarator") ad ed
    cmpStatement (path ++ ".body") ab eb

private partial def cmpExternal (path : String) (actual expected : external_declaration) :
    Except String Unit :=
  match actual, expected with
  | EDecl_decl a, EDecl_decl e => cmpDeclaration (path ++ ".decl") a e
  | EDecl_func a, EDecl_func e => cmpFunctionDef (path ++ ".func") a e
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

/-! ## expr and statement rows (slice S3) -/

private def specsFor (types : List cabs_type_specifier_)
    (quals : List cabs_type_qualifier) : specifiers :=
  { emptySpecifiers with type_specifiers := types.map ts, type_qualifiers := quals }

private def identDecl (name : String) : declarator :=
  Declarator none (DDecl_identifier (Attrs []) (ident name))

private def ptrDecl (name : String) : declarator :=
  Declarator (some (PDecl u (Attrs []) [] none)) (DDecl_identifier (Attrs []) (ident name))

private def tnOf (types : List cabs_type_specifier_)
    (quals : List cabs_type_qualifier) (abs : Option abstract_declarator) : type_name :=
  Type_name (Attrs []) (types.map ts) quals [] abs

private def paramOf (name : String) (types : List cabs_type_specifier_)
    (quals : List cabs_type_qualifier) (ptr : Bool) : parameter_declaration :=
  PDeclaration_decl (Attrs []) (specsFor types quals)
    (if ptr then ptrDecl name else identDecl name)

private def openHowType : type_name :=
  tnOf [TSpec_struct (Attrs []) (some (ident "open_how")) none] [] none

private def lit (n : Nat) : cabs_expression :=
  CabsExpression u (CabsEconst (CabsInteger_const (toString n, none)))

private def openBodyExpected : translation_unit :=
  let params := [paramOf "dirfd" [TSpec_int] [] false,
                 paramOf "path" [TSpec_char] [Q_const] true,
                 paramOf "flags" [TSpec_int] [] false]
  let decl := Declarator none
    (DDecl_function (DDecl_identifier (Attrs []) (ident "samedev_openat"))
      (Params params false (Attrs [])))
  let initList : initializer_ :=
    Init_list u
      [(none, Init_expr (CabsExpression u (CabsEident (ident "flags")))),
       (none, Init_expr (CabsExpression u (CabsEconst (CabsInteger_const ("0", none))))),
       (none, Init_expr (CabsExpression u
         (CabsEbinary CabsBor
           (CabsExpression u (CabsEbinary CabsBor (lit 1) (lit 4))) (lit 2))))]
  let varDecl := Declaration_base (Attrs [])
    (specsFor [TSpec_struct (Attrs []) (some (ident "open_how")) none] [])
    [InitDecl u (identDecl "how") (some initList)]
  let args := [CabsExpression u (CabsEident (ident "dirfd")),
               CabsExpression u (CabsEident (ident "path")),
               CabsExpression u
                 (CabsEunary CabsAddress (CabsExpression u (CabsEident (ident "how")))),
               CabsExpression u (CabsEsizeof_type openHowType)]
  let call := CabsExpression u
    (CabsEcall (CabsExpression u (CabsEident (ident "my_openat2__"))) args
      (some (Attrs [])))
  let body := CabsStatement u (Attrs []) (CabsSblock
    [CabsStatement u (Attrs []) (CabsSdecl varDecl),
     CabsStatement u (Attrs []) (CabsSreturn (some call))])
  TUnit [EDecl_func (FunDef u (Attrs []) (specsFor [TSpec_int] []) decl body)]

private def expectedPrototypesTypedef : translation_unit :=
  let fnPtrParam : parameter_declaration :=
    PDeclaration_abs_decl (Attrs []) (specsFor [TSpec_void] [])
      (some (AbsDecl_pointer (PDecl u (Attrs []) [] none)))
  let cleanupDecl : declarator :=
    Declarator none
      (DDecl_function
        (DDecl_declarator
          (Declarator (some (PDecl u (Attrs []) [] none))
            (DDecl_identifier (Attrs []) (ident "cleanup_function"))))
        (Params [fnPtrParam] false (Attrs [])))
  let typedefDecl : external_declaration :=
    EDecl_decl (Declaration_base (Attrs [])
      { emptySpecifiers with
        storage_classes := [SC_typedef]
        type_specifiers := [ts TSpec_void] }
      [InitDecl u cleanupDecl none])
  let addCleanup : external_declaration :=
    EDecl_decl (Declaration_base (Attrs []) (specsFor [TSpec_void] [])
      [InitDecl u
        (Declarator none
          (DDecl_function (DDecl_identifier (Attrs []) (ident "add_cleanup"))
            (Params [paramOf "pcf" [TSpec_name (ident "cleanup_function")] [] false,
                     paramOf "arg" [TSpec_void] [] true] false (Attrs []))))
        none])
  let delCleanup : external_declaration :=
    EDecl_decl (Declaration_base (Attrs []) (specsFor [TSpec_void] [])
      [InitDecl u
        (Declarator none
          (DDecl_function (DDecl_identifier (Attrs []) (ident "del_cleanup"))
            (Params [paramOf "pcf" [TSpec_name (ident "cleanup_function")] [] false]
              false (Attrs []))))
        none])
  TUnit [typedefDecl, addCleanup, delCleanup]

private def declsTypedefTuRow (t0 : Tally) : IO Tally := do
  match (← importAst prototypesTypedefPath) with
  | .error e => pureRow t0 "decls-typedef-tu" (.error e)
  | .ok tu => pureRow t0 "decls-typedef-tu" (compareTU tu expectedPrototypesTypedef)

/-! ### Literal bounds, read from the dump -/

private def firstSingleQuoted (line : String) : Option String :=
  match line.splitOn "'" with
  | _ :: q :: _ => some q
  | _ => none

private def firstDoubleQuoted (line : String) : Option String :=
  match line.splitOn "\"" with
  | _ :: q :: _ => some q
  | _ => none

private def natOfDigits (s : String) : Option Nat :=
  if s.isEmpty || !s.toList.all (fun c => '0' ≤ c && c ≤ '9') then none
  else some (s.toList.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0)

private partial def splitEscapes : List Char → List String
  | [] => []
  | '\\' :: c :: rest =>
    let esc := String.ofList ['\\', c]
    match c with
    | 'x' =>
      let hex := rest.takeWhile (fun x =>
        ('0' ≤ x && x ≤ '9') || ('a' ≤ x && x ≤ 'f') || ('A' ≤ x && x ≤ 'F'))
      ("\\x" ++ String.ofList hex) :: splitEscapes (rest.drop hex.length)
    | 'u' => ("\\u" ++ String.ofList (rest.take 4)) :: splitEscapes (rest.drop 4)
    | 'U' => ("\\U" ++ String.ofList (rest.take 8)) :: splitEscapes (rest.drop 8)
    | _ => esc :: splitEscapes rest
  | c :: rest => String.singleton c :: splitEscapes rest

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

private def hexValue (s : String) : Option Nat :=
  s.toList.foldl (fun acc c =>
    match acc, hexDigit c with
    | some v, some d => some (v * 16 + d)
    | _, _ => none) (some 0)

private def utf8Len (cp : Nat) : Nat :=
  if cp < 0x80 then 1 else if cp < 0x800 then 2 else if cp < 0x10000 then 3 else 4

private def decodedBytes (text : String) : Nat :=
  (splitEscapes text.toList).foldl (fun acc e =>
    acc + match e.toList with
    | '\\' :: 'x' :: _ => 1
    | '\\' :: 'u' :: rest => utf8Len ((hexValue (String.ofList (rest.take 4))).getD 0)
    | '\\' :: 'U' :: rest => utf8Len ((hexValue (String.ofList (rest.take 8))).getD 0)
    | '\\' :: _ :: _ => 1
    | c :: _ => utf8Len c.toNat
    | [] => 0) 0

private partial def arrayBoundOf (cs : List Char) : Option Nat :=
  match cs with
  | '[' :: rest =>
    let digits := rest.takeWhile (fun c => '0' ≤ c && c ≤ '9')
    if digits.isEmpty then arrayBoundOf rest
    else
      match rest.drop digits.length with
      | ']' :: _ => natOfDigits (String.ofList digits)
      | _ => arrayBoundOf rest
  | _ :: rest => arrayBoundOf rest
  | [] => none

private partial def collectAstNodes : List Node → List Node
  | [] => []
  | n :: rest => n :: (collectAstNodes n.children ++ collectAstNodes rest)

private def dumpPosition (n : Node) : String :=
  match n.loc with
  | some p => showPos p
  | none => "<no location>"

/-- Every StringLiteral in a dump is checked against the array bound its printed
type carries: decoded bytes + NUL equals the bound. -/
private def checkDumpLiterals (dump : Dump) : Except String Unit :=
  let lits := (collectAstNodes dump.nodes).filter (fun n => n.kind == "StringLiteral")
  let rec go : List Node → Except String Unit
    | [] => pure ()
    | n :: rest =>
      match firstSingleQuoted n.text, firstDoubleQuoted n.text with
      | some sugar, some text =>
        match arrayBoundOf sugar.toList with
        | none => throw s!"string literal at {dumpPosition n} has no array bound: {sugar}"
        | some bound =>
          let bytes := decodedBytes text
          if bytes + 1 == bound then go rest
          else throw s!"string literal at {dumpPosition n}: {bytes} decoded bytes + NUL is not the printed bound {bound}"
      | _, _ => throw s!"StringLiteral at {dumpPosition n} has no printed type or value"
  go lits

/-! ### Cabs traversal -/

mutual

private partial def initExprsOf (i : initializer_) : List cabs_expression :=
  match i with
  | Init_expr e => [e]
  | Init_list _ es => es.flatMap (fun (_, j) => initExprsOf j)

private partial def declExprsOf (d : cabs_declaration) : List cabs_expression :=
  match d with
  | Declaration_base _ _ ids =>
    ids.flatMap (fun (InitDecl _ _ i) => match i with
      | some x => initExprsOf x
      | none => [])
  | Declaration_static_assert (Static_assert c _) => [c]
  | Declaration_attribute _ => []

private partial def collectExpressions (e : cabs_expression) : List cabs_expression :=
  e :: (match e with
  | CabsExpression _ e_ =>
    match e_ with
    | CabsEgeneric c as => collectExpressions c ++ as.flatMap (fun a => match a with
      | GA_type _ x => collectExpressions x
      | GA_default x => collectExpressions x)
    | CabsEsubscript a b => collectExpressions a ++ collectExpressions b
    | CabsEcall f args _ => collectExpressions f ++ args.flatMap collectExpressions
    | CabsEmemberof b _ | CabsEmemberofptr b _ => collectExpressions b
    | CabsEpostincr a | CabsEpostdecr a | CabsEpreincr a | CabsEpredecr a =>
      collectExpressions a
    | CabsEcompound _ es => es.flatMap (fun (_, i) => initExprsOf i) |>.flatMap collectExpressions
    | CabsEunary _ a | CabsEsizeof_expr a | CabsEcast _ a => collectExpressions a
    | CabsEbinary _ a b | CabsEcomma a b | CabsEcondGNU a b => collectExpressions a ++ collectExpressions b
    | CabsEcond a b c => collectExpressions a ++ collectExpressions b ++ collectExpressions c
    | CabsEassign _ a b => collectExpressions a ++ collectExpressions b
    | CabsEva_arg a _ => collectExpressions a
    | CabsEgcc_statement ss => ss.flatMap stmtExprsOf |>.flatMap collectExpressions
    | _ => [])

private partial def listOfOptStmt : Option cabs_statement → List cabs_statement
  | some x => [x]
  | none => []

private partial def listOfOptExpr : Option cabs_expression → List cabs_expression
  | some e => [e]
  | none => []

private partial def forInitExprList : Option for_clause → List cabs_expression
  | some (FC_expr e) => [e]
  | _ => []

private partial def stmtChildrenOf (s : cabs_statement) : List cabs_statement :=
  match s with
  | CabsStatement _ _ s_ =>
    match s_ with
    | CabsSblock ss => ss
    | CabsSif _ t e => [t] ++ listOfOptStmt e
    | CabsSswitch _ b | CabsSwhile _ b | CabsSdo _ b | CabsSfor _ _ _ b => [b]
    | CabsScase _ b | CabsSdefault b | CabsSlabel _ b | CabsScaseGNU _ _ b => [b]
    | CabsSmarker b => [b]
    | CabsSpar ss => ss
    | _ => []

private partial def subStatements (s : cabs_statement) : List cabs_statement :=
  stmtChildrenOf s ++ (stmtChildrenOf s).flatMap subStatements

private partial def stmtExprsOf (s : cabs_statement) : List cabs_expression :=
  match s with
  | CabsStatement _ _ s_ =>
    match s_ with
    | CabsSexpr e => [e]
    | CabsSreturn (some e) => [e]
    | CabsSif c _ _ => [c]
    | CabsSswitch c _ | CabsSwhile c _ | CabsSdo c _ => [c]
    | CabsSfor i c u _ =>
      forInitExprList i ++ listOfOptExpr c ++ listOfOptExpr u
    | CabsScase v _ => [v]
    | CabsScaseGNU l h _ => [l, h]
    | CabsSdecl d => declExprsOf d
    | _ => []

end

private def tuFunctionBodies (tu : translation_unit) : List cabs_statement :=
  match tu with
  | TUnit ds => ds.filterMap (fun d => match d with
    | EDecl_func (FunDef _ _ _ _ b) => some b
    | _ => none)

private def tuStatements (tu : translation_unit) : List cabs_statement :=
  (tuFunctionBodies tu).flatMap (fun b => b :: subStatements b)

private def tuExpressions (tu : translation_unit) : List cabs_expression :=
  (tuStatements tu).flatMap stmtExprsOf |>.flatMap collectExpressions

private def tuInitExpressions (tu : translation_unit) : List cabs_expression :=
  (tuDecls tu).flatMap (fun d => match d with
    | EDecl_decl (Declaration_base _ _ ids) =>
      ids.flatMap (fun (InitDecl _ _ i) => match i with
        | some x => initExprsOf x
        | none => [])
    | _ => []) |>.flatMap collectExpressions

private def isIdentName (name : String) (e : cabs_expression) : Bool :=
  match e with
  | CabsExpression _ (CabsEident (Identifier _ n)) => n == name
  | _ => false

private def exprHead (e : cabs_expression) : String :=
  match e with
  | CabsExpression _ e_ =>
    match e_ with
    | CabsEident (Identifier _ n) => "ident " ++ n
    | CabsEconst (CabsInteger_const (t, _)) => "int " ++ t
    | CabsEcast _ _ => "cast"
    | CabsEunary _ _ => "unary"
    | CabsEcall _ _ _ => "call"
    | CabsEmemberofptr _ _ => "memberptr"
    | CabsEstring _ => "string"
    | _ => "other"

private def isIntOne (e : cabs_expression) : Bool :=
  match e with
  | CabsExpression _ (CabsEconst (CabsInteger_const ("1", _))) => true
  | _ => false

private def isZeroLiteral (e : cabs_expression) : Bool :=
  match e with
  | CabsExpression _ (CabsEconst (CabsInteger_const ("0", _))) => true
  | _ => false

private def isVoidPtrType (tn : type_name) : Bool :=
  match tn with
  | Type_name _ specs _ _ abs =>
    specs.length == 1 &&
      (match specs.head? with
       | some (TSpec _ TSpec_void) => true
       | _ => false) &&
      (match abs with
       | some (AbsDecl_pointer _) => true
       | _ => false)

private def isVoidPtrCast (e : cabs_expression) : Bool :=
  match e with
  | CabsExpression _ (CabsEcast tn operand) => isVoidPtrType tn && isZeroLiteral operand
  | _ => false

private def tuAllExpressions (tu : translation_unit) : List cabs_expression :=
  tuExpressions tu ++ tuInitExpressions tu

private def exprIsGeneric (e : cabs_expression) : Bool :=
  match e with
  | CabsExpression _ (CabsEgeneric _ _) => true
  | _ => false

private def exprIsMemberOf (e : cabs_expression) : Bool :=
  match e with
  | CabsExpression _ (CabsEmemberof _ _) => true
  | _ => false

private def exprIsMemberOfPtrValue (e : cabs_expression) : Bool :=
  match e with
  | CabsExpression _ (CabsEmemberofptr _ (Identifier _ "value")) => true
  | _ => false

private def exprIsPlainCond (e : cabs_expression) : Bool :=
  match e with
  | CabsExpression _ (CabsEcond _ _ _) => true
  | _ => false

private def gnuCondParts (e : cabs_expression) :
    Option (cabs_expression × cabs_expression) :=
  match e with
  | CabsExpression _ (CabsEcondGNU c f) => some (c, f)
  | _ => none

private def isNotDefLoaded (e : cabs_expression) : Bool :=
  match e with
  | CabsExpression _ (CabsEunary CabsNot (CabsExpression _ (CabsEident (Identifier _ "def_loaded")))) =>
    true
  | _ => false

private def statementIsIfNot (s : cabs_statement) : Bool :=
  match s with
  | CabsStatement _ _ (CabsSif c _ _) => isNotDefLoaded c
  | _ => false

private def stringExprParts (e : cabs_expression) : Option (List String) :=
  match e with
  | CabsExpression _ (CabsEstring (none, parts)) => some (parts.flatMap (fun (_, cs) => cs))
  | _ => none

private def exprIsYes (e : cabs_expression) : Bool :=
  match stringExprParts e with
  | some parts => joinWith "" parts == "yes"
  | none => false

/-! ### Rows -/

private def exprsTuRow (t0 : Tally) : IO Tally := do
  match (← readFileOr openBodyPath) with
  | .error e => pureRow t0 "exprs-tu" (.error e)
  | .ok text =>
    let litCheck : Except String Unit :=
      match parseDump text with
      | .ok dump => checkDumpLiterals dump
      | .error e => .error s!"cannot parse open-body: {e.message}"
    match importUnit roots text "" with
    | .error e => pureRow t0 "exprs-tu" (.error s!"refused {repr e.kind} construct={e.construct} at {showPos e.position}: {e.message}")
    | .ok tu =>
      match litCheck with
      | .error e => pureRow t0 "exprs-tu" (.error e)
      | .ok () => pureRow t0 "exprs-tu" (compareTU tu openBodyExpected)

private def exprsGenericRow (t0 : Tally) : IO Tally := do
  match (← importAst getnumGenericPath) with
  | .error e => pureRow t0 "exprs-generic" (.error e)
  | .ok tu =>
    let exprs := tuAllExpressions tu
    let gccBlocks := exprs.filterMap (fun e => match e with
      | CabsExpression _ (CabsEgcc_statement ss) => some ss
      | _ => none)
    let isValueStatement (s : cabs_statement) : Bool :=
      match s with
      | CabsStatement _ _ (CabsSexpr (CabsExpression _ (CabsEcompound _ entries))) =>
        entries.length == 1
      | _ => false
    let okGcc := gccBlocks.any (fun ss => match ss.reverse.head? with
      | some last => isValueStatement last
      | none => false)
    let okSelectedOnly := !(exprs.any exprIsGeneric)
    let okCompound := exprs.any (fun e => match e with
      | CabsExpression _ (CabsEcompound _ entries) => entries.length == 1
      | _ => false)
    let check : Except String Unit :=
      if okGcc then
        if okSelectedOnly then
          if okCompound then .ok ()
          else .error "no one-entry CabsEcompound from the selected association path"
        else .error "a CabsEgeneric was emitted; the node path emits the selected association only"
      else .error "no CabsEgcc_statement whose block's last statement is the compound-literal value"
    pureRow t0 "exprs-generic" check

private def exprsMembersRow (t0 : Tally) : IO Tally := do
  match (← importAst exprMembersPath) with
  | .error e => pureRow t0 "exprs-members" (.error e)
  | .ok tu =>
    let exprs := tuAllExpressions tu
    let stmts := tuStatements tu
    let checks : List (String × Bool) :=
      [("an if whose condition is `!def_loaded`", stmts.any statementIsIfNot),
       ("a `->value` member access as CabsEmemberofptr",
         exprs.any exprIsMemberOfPtrValue),
       ("no CabsEmemberof for the indirect access", !(exprs.any exprIsMemberOf)),
       ("a `(void *)0` C-style cast", exprs.any isVoidPtrCast),
       ("the \"yes\" string literal", exprs.any exprIsYes)]
    let firstFailure := checks.findSome? (fun (what, ok) => if ok then none else some what)
    match firstFailure with
    | some what => pureRow t0 "exprs-members" (.error s!"missing or wrong: {what}")
    | none =>
      match (← readFileOr exprMembersPath) with
      | .error e => pureRow t0 "exprs-members" (.error e)
      | .ok text =>
        match parseDump text with
        | .error e => pureRow t0 "exprs-members" (.error e.message)
        | .ok dump => pureRow t0 "exprs-members" (checkDumpLiterals dump)

private def exprsGnuCondRow (t0 : Tally) : IO Tally := do
  match (← importAst gnuCondPath) with
  | .error e => pureRow t0 "exprs-gnu-cond" (.error e)
  | .ok tu =>
    let exprs := tuAllExpressions tu
    let conds := exprs.filterMap gnuCondParts
    let okEach := conds.all (fun (c, f) =>
      (isIdentName "nmemb" c || isIdentName "size" c) && isIntOne f)
    let check : Except String Unit :=
      if conds.length < 2 then
        .error s!"expected two GNU ?: nodes, found {conds.length}"
      else if !okEach then
        .error s!"a GNU ?: does not have the expected operands: {conds.map (fun (c, f) => s!"({exprHead c}, {exprHead f})")}"
      else if exprs.any exprIsPlainCond then
        .error "a GNU ?: was emitted as a plain CabsEcond"
      else .ok ()
    pureRow t0 "exprs-gnu-cond" check

private def predefinedValueRow (t0 : Tally) : IO Tally := do
  match (← readFileOr predefinedPath) with
  | .error e => pureRow t0 "predefined-value" (.error e)
  | .ok text =>
    let expected := "int write_all(const struct commonio_db *)"
    let litCheck : Except String Unit :=
      match parseDump text with
      | .ok dump => checkDumpLiterals dump
      | .error e => .error s!"cannot parse predefined-value: {e.message}"
    match importUnit roots text "" with
    | .error e => pureRow t0 "predefined-value" (.error s!"refused {repr e.kind} construct={e.construct} at {showPos e.position}: {e.message}")
    | .ok tu =>
      match litCheck with
      | .error e => pureRow t0 "predefined-value" (.error e)
      | .ok () =>
        let exprs := tuInitExpressions tu
        let emitted := exprs.any (fun e => match stringExprParts e with
          | some parts => joinWith "" parts == expected
          | none => false)
        let check : Except String Unit :=
          if !emitted then
            .error "no CabsEstring carries the child StringLiteral's bytes"
          else if decodedBytes expected + 1 != 42 then
            .error s!"{decodedBytes expected} bytes + NUL is not the printed bound 42"
          else .ok ()
        pureRow t0 "predefined-value" check

private def initIntValue (want : String) : Option initializer_ → Bool
  | some (Init_expr (CabsExpression _ (CabsEconst (CabsInteger_const (v, _))))) =>
    v == want
  | _ => false

private def forInitDecls (tu : translation_unit) : List (List init_declarator) :=
  (tuStatements tu).filterMap (fun s => match s with
    | CabsStatement _ _ (CabsSfor init _ _ _) =>
      match init with
      | some (FC_decl _ (Declaration_base _ _ ids)) => some ids
      | _ => none
    | _ => none)

private def forInitDetail (ids : List init_declarator) : Except String Unit :=
  match ids with
  | [InitDecl _ di i, InitDecl _ dj j] =>
    let names := [(declName? di).getD "?", (declName? dj).getD "?"]
    if names != ["i", "j"] then
      .error s!"expected declarators i and j, found {names}"
    else if !initIntValue "0" i || !initIntValue "1" j then
      .error "expected integer initializers 0 and 1 on i and j"
    else .ok ()
  | _ =>
    let names := ids.map (fun (InitDecl _ d _) => (declName? d).getD "?")
    .error s!"expected two InitDecl entries, found {ids.length}: {names}"

private def forInitCheck (tu : translation_unit) : Except String Unit :=
  match (forInitDecls tu) with
  | [] => .error "no CabsSfor with an FC_decl initializer in the imported unit"
  | ids :: _ => forInitDetail ids

private def exprsForInitRow (t0 : Tally) : IO Tally := do
  match (← importAst forMultiDeclPath) with
  | .error e => pureRow t0 "exprs-for-init" (.error e)
  | .ok tu => pureRow t0 "exprs-for-init" (forInitCheck tu)

/-! ### Refusal rows -/

private def refusalRow (t0 : Tally) (row path : String) (kind : ImportErrorKind)
    (construct : String) (position : Pos) : IO Tally := do
  match (← readFileOr path) with
  | .error e => pureRow t0 row (.error e)
  | .ok text =>
    match importUnit roots text "" with
    | .ok _ => pureRow t0 row (.error "expected a refusal, the import succeeded")
    | .error e =>
      let check : Except String Unit := do
        if e.kind != kind then
          throw s!"expected kind {repr kind}, got {repr e.kind} ({e.construct}: {e.message})"
        if e.construct != construct then
          throw s!"expected construct \"{construct}\", got \"{e.construct}\""
        if e.position != position then
          throw s!"expected position {showPos position}, got {showPos e.position}"
      pureRow t0 row check

private def twinFunctionRow (t0 : Tally) (row path name : String) : IO Tally := do
  match (← importAst path) with
  | .error e => pureRow t0 row (.error e)
  | .ok tu =>
    let found := match tu with
      | TUnit ds => ds.any (fun d => match d with
        | EDecl_func (FunDef _ _ _ (Declarator _ dd) _) => directName? dd == some name
        | _ => false)
    if found then passRow t0 row
    else pureRow t0 row (.error s!"no imported definition named {name}")

/-! ### Coverage -/

private def requiredConstructs : List String :=
  ["call", "member access", "c-style cast", "string literal", "sizeof type form",
   "initializer list", "statement expression", "generic selection",
   "gnu conditional", "if"]

private def coverageTable : List (String × String) :=
  [("call", "exprs-tu"),
   ("member access", "exprs-members"),
   ("c-style cast", "exprs-members"),
   ("string literal", "exprs-members"),
   ("sizeof type form", "exprs-tu"),
   ("initializer list", "exprs-tu"),
   ("statement expression", "exprs-generic"),
   ("generic selection", "exprs-generic"),
   ("gnu conditional", "exprs-gnu-cond"),
   ("if", "exprs-members")]

private def exprsCoverageRow (t0 : Tally) (outcomes : List (String × Bool)) :
    IO Tally := do
  let rowPassed (row : String) : Bool :=
    outcomes.any (fun (name, ok) => name == row && ok)
  let rec go : List String → Except String Unit
    | [] => pure ()
    | c :: rest =>
      match coverageTable.filter (fun (c', _) => c' == c) with
      | [(_, row)] =>
        if rowPassed row then go rest
        else throw s!"{c} is claimed by {row}, which did not pass"
      | [] => throw s!"{c} is unclaimed by the coverage table"
      | _ => throw s!"{c} is claimed more than once"
  let extra := coverageTable.findSome? (fun (c, _) =>
    if requiredConstructs.contains c then none else some c)
  let check : Except String Unit :=
    match extra with
    | some c => .error s!"the coverage table names an unknown construct: {c}"
    | none =>
      match go requiredConstructs with
      | .ok () => .ok ()
      | .error e => .error e
  pureRow t0 "exprs-coverage" check

/-! ### expr and refusal modes -/

private def exprsFixtures : List String :=
  [openBodyPath, getnumGenericPath, exprMembersPath, gnuCondPath,
   predefinedPath, forMultiDeclPath]

private def refusalFixtures_ : List String :=
  [refusalRecoveryPath, twinRecoveryPath, refusalAtomicPath,
   twinAtomicPath, refusalUnknownPath, twinUnknownPath]

private def runExprs (t0 : Tally) : IO (Except UInt32 Tally) := do
  for path in exprsFixtures do
    match (← readFileOr path) with
    | .error e =>
      IO.eprintln s!"setup: {e}"
      return .error 2
    | .ok _ => pure ()
  let t1 ← exprsTuRow t0
  let ok1 := t1.failed == t0.failed
  let t2 ← exprsGenericRow t1
  let ok2 := t2.failed == t1.failed
  let t3 ← exprsMembersRow t2
  let ok3 := t3.failed == t2.failed
  let t4 ← exprsGnuCondRow t3
  let ok4 := t4.failed == t3.failed
  let t5 ← exprsForInitRow t4
  let t6 ← exprsCoverageRow t5
    [("exprs-tu", ok1), ("exprs-generic", ok2), ("exprs-members", ok3),
     ("exprs-gnu-cond", ok4)]
  let t7 ← predefinedValueRow t6
  pure (.ok t7)

private def runRefusals (t0 : Tally) : IO (Except UInt32 Tally) := do
  for path in refusalFixtures_ do
    match (← readFileOr path) with
    | .error e =>
      IO.eprintln s!"setup: {e}"
      return .error 2
    | .ok _ => pure ()
  let t1 ← refusalRow t0 "refuse-recovery" refusalRecoveryPath
    ImportErrorKind.unsupportedNode "RecoveryExpr"
    { file := "/src/lib/nss.c", line := 41, col := 71 }
  let t2 ← twinFunctionRow t1 "twin-recovery" twinRecoveryPath "recovery_holder"
  let t3 ← refusalRow t2 "refuse-atomic" refusalAtomicPath
    ImportErrorKind.unsupportedNode "AtomicExpr"
    { file := "/src/lib/nss.c", line := 61, col := 5 }
  let t4 ← twinFunctionRow t3 "twin-atomic" twinAtomicPath "atomic_holder"
  let t5 ← refusalRow t4 "refuse-unknown" refusalUnknownPath
    ImportErrorKind.unsupportedNode "FloatingLiteral"
    { file := "/src/lib/xtest.c", line := 6, col := 10 }
  let t6 ← twinFunctionRow t5 "twin-unknown" twinUnknownPath "unknown_holder"
  pure (.ok t6)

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
    let t ← declsTypedefTuRow t
    pure (.ok t)

/-! ## Corpus mode: the 18 pinned units, their census and their signatures

  `--corpus` imports every translation unit R0's `closure.tsv` names, checks the
  reader's project census against the pinned `census.tsv` and against the
  independent `ast-census.py` reading of the same dumps, and checks each
  imported function definition's name against the project source text it was
  read from. The derived expectation is computed, not pinned: a unit imports
  exactly when its census row names no refused kind, and otherwise it is refused
  at the first refused-kind node in document order of the projected forest. -/

private structure CorpusOpts where
  dumps : String
  source : String
  build : String
  reference : String

private def closurePath : String := "c/newuidmap/admission/closure.tsv"

private def censusPath : String := "tests/frontend/clang-import/census.tsv"

private def passRowDetail (t : Tally) (row detail : String) : IO Tally := do
  IO.println s!"PASS {row}: {detail}"
  pure { t with passed := t.passed + 1 }

private def importKindName : ImportErrorKind → String
  | .unresolvedType => "unresolvedType"
  | .unsupportedNode => "unsupportedNode"
  | .malformedDump => "malformedDump"

private def observedText (r : Except ImportError translation_unit) : String :=
  match r with
  | .ok _ => "ok"
  | .error e => s!"{importKindName e.kind} {e.construct} {showPos e.position}"

/-! ### The census table -/

private structure CensusRow where
  unit : String
  kind : String
  count : Nat

private def censusHeader : String := "unit\tkind\tcount"

private def tsvLines (text : String) : List String :=
  (text.splitOn "\n").filter (fun l => !l.isEmpty)

private def parseCensusTsv (name text : String) : Except String (List CensusRow) :=
  match tsvLines text with
  | [] => .error s!"{name}: empty census table"
  | header :: rows =>
    if header != censusHeader then
      .error s!"{name}: expected the header {censusHeader}, got '{header}'"
    else
      rows.mapM fun line =>
        match line.splitOn "\t" with
        | [unit, kind, count] =>
          match count.toNat? with
          | some n => .ok { unit := unit, kind := kind, count := n }
          | none => .error s!"{name}: unreadable count '{count}' in '{line}'"
        | _ => .error s!"{name}: expected three tab-separated fields in '{line}'"

private def censusRowsFor (rows : List CensusRow) (unit : String) :
    List (String × Nat) :=
  (rows.filter (fun r => r.unit == unit)).map (fun r => (r.kind, r.count))

private def censusUnitPresent (rows : List CensusRow) (unit : String) : Bool :=
  rows.any (fun r => r.unit == unit)

private def censusTotal (rows : List (String × Nat)) : Nat :=
  rows.foldl (fun acc p => acc + p.2) 0

private def distinct (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

private def compareCensus (unit : String) (expected observed : List (String × Nat)) :
    Except String Unit :=
  let exp := expected.filter (fun p => p.2 != 0)
  let obs := observed.filter (fun p => p.2 != 0)
  let rec go : List (String × Nat) → List (String × Nat) → Except String Unit
    | [], [] => pure ()
    | (k, n) :: es, (k', n') :: os =>
      if k == k' then
        if n == n' then go es os
        else throw s!"{unit}: kind {k}: expected {n}, got {n'}"
      else if k < k' then
        throw s!"{unit}: kind {k}: expected {n}, no such project node"
      else
        throw s!"{unit}: kind {k'}: unexpected {n'} project node(s)"
    | (k, n) :: _, [] =>
      throw s!"{unit}: kind {k}: expected {n}, no such project node"
    | [], (k', n') :: _ =>
      throw s!"{unit}: kind {k'}: unexpected {n'} project node(s)"
  go exp obs

private def compareCensusTables (committed reference : List CensusRow) :
    Except String Unit := do
  for r in committed do
    match reference.find? (fun x => x.unit == r.unit && x.kind == r.kind) with
    | some x =>
      if x.count != r.count then
        throw s!"unit {r.unit} kind {r.kind}: census.tsv {r.count}, ast-census.py {x.count}"
    | none =>
      throw s!"unit {r.unit} kind {r.kind}: absent from ast-census.py's table"
  for x in reference do
    match committed.find? (fun r => r.unit == x.unit && r.kind == x.kind) with
    | some _ => pure ()
    | none =>
      throw s!"unit {x.unit} kind {x.kind}: absent from census.tsv"

/-! ### The unit list -/

private def corpusUnits (text : String) : Except String (List String) := do
  let units := (tsvLines text).filterMap fun line =>
    match line.splitOn "\t" with
    | "tu" :: unit :: _ => some unit
    | _ => none
  if units.isEmpty then throw "closure.tsv: no kind = tu rows"
  else pure units

/-! ### The derived expectation

  A kind census cannot entail a refused *type string*, so the derivation covers
  node-kind refusals only. A unit that refuses on a type string is reported as
  `derived imports, observed unresolvedType ...` by the `corpus-derived` row:
  that mismatch is the grammar-gap finding, not a reason to weaken the row. -/

private def refusedKinds : List String := ["AtomicExpr", "RecoveryExpr"]

private inductive Derived where
  | imports
  | refuses (construct : String) (pos : Pos)

private partial def firstRefused (hits : List String) : List Node → Option Node
  | [] => none
  | n :: rest =>
    if n.loc.isSome && hits.contains n.kind then some n
    else
      match firstRefused hits n.children with
      | some found => some found
      | none => firstRefused hits rest

private def deriveOutcome (roots : Roots) (dump : Dump) (kinds : List String) :
    Except String Derived :=
  let hits := refusedKinds.filter (fun k => kinds.contains k)
  if hits.isEmpty then pure .imports
  else
    match firstRefused hits (projectNodes roots.source roots.build dump).nodes with
    | some n =>
      match n.loc with
      | some p => pure (.refuses n.kind p)
      | none => .error "the first refused-kind node carries no location"
    | none =>
      .error s!"census.tsv names refused kinds {hits} but the projection holds no such node"

private def compareDerived (unit : String)
    (observed : Except ImportError translation_unit) (derived : Derived) :
    Except String Unit :=
  match observed, derived with
  | .ok _, .imports => pure ()
  | .error e, .refuses kind pos =>
    if e.kind != .unsupportedNode then
      throw s!"{unit}: derived a refusal at {kind} {showPos pos}, observed {importKindName e.kind} {e.construct} {showPos e.position}"
    else if e.construct != kind then
      throw s!"{unit}: derived {kind} {showPos pos}, observed {importKindName e.kind} {e.construct} {showPos e.position}"
    else if e.position != pos then
      throw s!"{unit}: derived {kind} at {showPos pos}, observed it at {showPos e.position}"
    else pure ()
  | .ok _, .refuses kind pos =>
    throw s!"{unit}: derived a refusal at {kind} {showPos pos}, the unit imported"
  | .error e, .imports =>
    throw s!"{unit}: derived an import, observed {importKindName e.kind} {e.construct} {showPos e.position}"

/-! ### The source-text check -/

private def importedDefSites : translation_unit → List (Option String × CerbLocation.Loc)
  | TUnit ds => ds.filterMap fun d =>
    match d with
    | EDecl_func (FunDef loc _ _ (Declarator _ dd) _) => some (directName? dd, loc)
    | _ => none

private def isWordChar (c : Char) : Bool := c.isAlpha || c.isDigit || c = '_'

private partial def isPrefixOf : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefixOf as bs

/-- `name` occurs in `text` as a whole identifier: the character before and the
character after the match are not identifier characters. -/
private def wordOccurs (text name : String) : Bool :=
  let nameChars := name.toList
  if nameChars.isEmpty then false
  else
    let rec go (prev : Option Char) : List Char → Bool
      | [] => false
      | c :: cs =>
        (isPrefixOf nameChars (c :: cs) &&
          (match prev with
            | some p => !isWordChar p
            | none => true) &&
          (match (c :: cs).drop nameChars.length with
            | next :: _ => !isWordChar next
            | [] => true))
        || go (some c) cs
    go none text.toList

private def lineAt (text : String) (n : Nat) : Option String :=
  if n == 0 then none else (text.splitOn "\n")[n - 1]?

/-- Check each imported definition's name against the project source: the
presumed file, or the unit's preprocessed text where a macro produced the name.
The count of preprocessed-text matches is reported so a row that silently
stopped testing the presumed files is visible. -/
private def sigCheck (unit : String) (ppText : String)
    (defs : List (Option String × CerbLocation.Loc)) :
    IO (Except String (Nat × Nat)) := do
  let lineUnit := unit == "open"
  let rec go (total ppMatches : Nat) :
      List (Option String × CerbLocation.Loc) → IO (Except String (Nat × Nat))
    | [] => pure (.ok (total, ppMatches))
    | (name?, loc) :: rest =>
      match name?, loc with
      | some name, .point p => do
        match (← readFileOr p.file) with
        | .error e => pure (.error s!"the definition {name}: {e}")
        | .ok text =>
          let fromPp := !wordOccurs text name
          if fromPp && !wordOccurs ppText name then
            pure (.error s!"the definition {name} is not a word in {p.file} or in the unit's preprocessed text")
          else if lineUnit then
            match lineAt text p.line with
            | none =>
              pure (.error s!"the definition {name}: {p.file} has no line {p.line}")
            | some line =>
              if wordOccurs line name then
                go (total + 1) (if fromPp then ppMatches + 1 else ppMatches) rest
              else pure (.error s!"the definition {name} is not on {p.file}:{p.line}")
          else
            go (total + 1) (if fromPp then ppMatches + 1 else ppMatches) rest
      | some name, _ =>
        pure (.error s!"the definition {name} carries no presumed location")
      | none, _ => pure (.error "an imported definition has no declarator name")
  go 0 0 defs

/-! ### The corpus run -/

private structure ParsedUnit where
  unit : String
  astText : String
  layoutText : String
  ppText : String
  dump : Dump

private structure UnitRun where
  unit : String
  astText : String
  layoutText : String
  ppText : String
  dump : Dump
  derived : Except String Derived
  observed : Except ImportError translation_unit

private def parseUnitDumps (units : List String) (texts : List String) :
    Except String (List ParsedUnit) := do
  let rec go (us : List String) (ts : List String) (acc : List ParsedUnit) :
      Except String (List ParsedUnit) :=
    match us, ts with
    | [], [] => pure acc.reverse
    | u :: us', ast :: layout :: pp :: rest => do
      match parseDump ast with
      | .error e => throw s!"{u}: {e.message} (line {e.line})"
      | .ok dump =>
        go us' rest
          ({ unit := u, astText := ast, layoutText := layout,
             ppText := pp, dump := dump } :: acc)
    | _, _ => throw "the corpus dump list does not match the unit list"
  go units texts []

private def runCorpus (t0 : Tally) (o : CorpusOpts) : IO (Except UInt32 Tally) := do
  match (← readAll [closurePath, censusPath, o.reference]) with
  | .error e =>
    IO.eprintln s!"setup: {e}"
    pure (.error 2)
  | .ok [closureText, censusText, referenceText] =>
    match corpusUnits closureText, parseCensusTsv censusPath censusText,
        parseCensusTsv "ast-census.py" referenceText with
    | .ok units, .ok censusRows, .ok referenceRows => do
      let unitPaths := units.flatMap (fun u =>
        [s!"{o.dumps}/ast/{u}.ast.txt", s!"{o.dumps}/layout/{u}.layout.txt",
         s!"{o.dumps}/pp/{u}.i"])
      match (← readAll unitPaths) with
      | .error e =>
        IO.eprintln s!"setup: {e}"
        pure (.error 2)
      | .ok texts =>
        match parseUnitDumps units texts with
        | .error e =>
          IO.eprintln s!"setup: {e}"
          pure (.error 2)
        | .ok parsed => do
          let roots : Roots := { source := o.source, build := o.build }
          let runs : List UnitRun := parsed.map fun p =>
            let kinds := (censusRowsFor censusRows p.unit)
              |>.filter (fun q => q.2 != 0) |>.map (fun q => q.1)
            { unit := p.unit
              astText := p.astText
              layoutText := p.layoutText
              ppText := p.ppText
              dump := p.dump
              derived :=
                if censusUnitPresent censusRows p.unit then
                  deriveOutcome roots p.dump kinds
                else .error s!"census.tsv has no rows for {p.unit}"
              observed := importUnit roots p.astText p.layoutText }
          let mut t := t0
          for r in runs do
            t ← passRowDetail t s!"corpus-{r.unit}" (observedText r.observed)
          let derivedCheck : Except String Unit := do
            for r in runs do
              let derived ← r.derived
              compareDerived r.unit r.observed derived
          let derivedOks :=
            (runs.filter (fun r => match r.derived with
              | .ok .imports => true
              | _ => false)).length
          let derivedRefusals := runs.filterMap fun r =>
            match r.derived with
            | .ok (.refuses kind pos) => some s!"{r.unit} {kind} {showPos pos}"
            | _ => none
          -- A kind census cannot derive a refused type string, so a unit that
          -- derives `imports` and refuses one is a grammar gap. The report says
          -- whether that signal was exercised, rather than implying the printed
          -- grammar is complete.
          let typeGaps := runs.filter fun r =>
            match r.derived, r.observed with
            | .ok .imports, .error e => e.kind == .unresolvedType
            | _, _ => false
          let typeSignal :=
            if typeGaps.isEmpty then "; refused type strings unexercised"
            else s!"; {typeGaps.length} refused type string(s)"
          let derivedDetail :=
            (if derivedRefusals.isEmpty then s!"{derivedOks} ok, 0 refused"
             else s!"{derivedOks} ok, {derivedRefusals.length} refused ({(String.intercalate ", " derivedRefusals)})")
            ++ typeSignal
          match derivedCheck with
          | .ok () => t ← passRowDetail t "corpus-derived" derivedDetail
          | .error e => t ← failRow t "corpus-derived" e
          for r in runs do
            let expected := censusRowsFor censusRows r.unit
            let observed := census (projectNodes o.source o.build r.dump).nodes
            let detail :=
              s!"{censusTotal observed} project nodes, {observed.length} kinds"
            if !censusUnitPresent censusRows r.unit then
              t ← failRow t s!"census-{r.unit}"
                s!"census.tsv has no rows for {r.unit}"
            else
              match compareCensus r.unit expected observed with
              | .ok () => t ← passRowDetail t s!"census-{r.unit}" detail
              | .error e => t ← failRow t s!"census-{r.unit}" e
          match compareCensusTables censusRows referenceRows with
          | .ok () =>
            let nUnits := (distinct (censusRows.map (fun r => r.unit))).length
            let nKinds := (distinct (censusRows.map (fun r => r.kind))).length
            t ← passRowDetail t "census-reference"
              s!"{nUnits} units x {nKinds} kinds, {censusTotal (censusRows.map (fun r => (r.unit, r.count)))} project nodes"
          | .error e => t ← failRow t "census-reference" e
          for r in runs do
            match r.observed with
            | .ok tu =>
              let defs := importedDefSites tu
              if defs.isEmpty then
                t ← failRow t s!"sig-{r.unit}"
                  "expected at least one definition, found 0"
              else
                match (← sigCheck r.unit r.ppText defs) with
                | .error detail => t ← failRow t s!"sig-{r.unit}" detail
                | .ok (total, ppMatches) =>
                  let extra :=
                    if ppMatches == 0 then ""
                    else s!", {ppMatches} matched in the preprocessed text"
                  t ← passRowDetail t s!"sig-{r.unit}"
                    s!"{total} function definitions{extra}"
            | .error _ =>
              t ← passRowDetail t s!"sig-{r.unit}"
                "the unit is refused; it imports no definition"
          pure (.ok t)
    | .ok _, .error e, _ | .ok _, _, .error e =>
      IO.eprintln s!"setup: {e}"
      pure (.error 2)
    | .error e, _, _ =>
      IO.eprintln s!"setup: {e}"
      pure (.error 2)
  | .ok _ =>
    IO.eprintln "setup: unexpected file list"
    pure (.error 2)

/-! ## Equivalence rows (slice S5) -/

private structure EquivFixture where
  stem : String
  sourcePath : String
  presumed : String
  accepted : Bool

private def equivalenceFixtures : List EquivFixture :=
  [ { stem := "signature"
      sourcePath := "tests/frontend/units/signature.c.i"
      presumed := "/src/signature.c"
      accepted := true },
    { stem := "admitted"
      sourcePath := fixtures ++ "/eq-admitted.c.i"
      presumed := "/src/admitted.c"
      accepted := true },
    { stem := "refused"
      sourcePath := fixtures ++ "/eq-refused.c.i"
      presumed := "/src/eq-refused.c"
      accepted := false } ]

private def translateKindName : TranslateErrorKind → String
  | .unsupportedConstruct => "unsupportedConstruct"
  | .typeError => "typeError"
  | .malformedUnit => "malformedUnit"

private def parseKindName : Sealean.C.Frontend.Lexer.ParseErrorKind → String
  | .lexical => "lexical"
  | .unsupportedConstruct => "unsupportedConstruct"

private def showTranslateError (e : TranslateError) : String :=
  s!"{translateKindName e.kind} {e.construct} at {e.file}:{e.line}:{e.col}"

private def firstDifferingFunction (a b : Program) : Option String :=
  let rec go : List SFunc → List SFunc → Option String
    | f :: fs, g :: gs => if f.name != g.name then some f.name else go fs gs
    | f :: _, [] => some f.name
    | [], g :: _ => some g.name
    | [], [] => none
  go a.funcs b.funcs

/-- The hand parser is the reference route: its refusal is the expected one. -/
private def compareTranslateErrors (importErr parserErr : TranslateError) :
    Except String Unit := do
  if parserErr.kind != importErr.kind then
    throw s!"kind: expected {translateKindName parserErr.kind}, got {translateKindName importErr.kind}"
  if parserErr.construct != importErr.construct then
    throw s!"construct: expected {parserErr.construct}, got {importErr.construct}"
  if parserErr.file != importErr.file || parserErr.line != importErr.line
      || parserErr.col != importErr.col then
    throw s!"position: expected {parserErr.file}:{parserErr.line}:{parserErr.col}, got {importErr.file}:{importErr.line}:{importErr.col}"

private def equivalenceRow (f : EquivFixture) (dumpText sourceText : String) :
    Except String Unit := do
  match (importUnit roots dumpText ""), (parseUnit f.presumed sourceText) with
  | .error e, _ =>
    throw s!"{f.stem}: the import route refused {importKindName e.kind} {e.construct} at {showPos e.position}"
  | .ok _, .error e =>
    throw s!"{f.stem}: the parser route refused {parseKindName e.kind} {e.construct} at {e.file}:{e.line}:{e.col}"
  | .ok imported, .ok parsed =>
    match translateUnit imported, translateUnit parsed with
    | .ok importProgram, .ok parserProgram =>
      if f.accepted then
        if importProgram == parserProgram then pure ()
        else
          let suffix :=
            match firstDifferingFunction importProgram parserProgram with
            | some name => s!", first differing function: {name}"
            | none => ""
          throw s!"the two routes produced different programs{suffix}"
      else
        throw s!"{f.stem}: both routes accepted; expected both routes to refuse"
    | .error importError, .ok _ =>
      throw s!"{f.stem}: the parser route accepted, the import route refused {showTranslateError importError}"
    | .ok _, .error parserError =>
      throw s!"{f.stem}: the import route accepted, the parser route refused {showTranslateError parserError}"
    | .error importError, .error parserError =>
      if f.accepted then
        throw s!"{f.stem}: both routes refused; the import route refused {showTranslateError importError}"
      else
        compareTranslateErrors importError parserError

private def runEquivalence (t0 : Tally) (dumps : String) :
    IO (Except UInt32 Tally) := do
  let paths := equivalenceFixtures.flatMap fun f =>
    [f.sourcePath, s!"{dumps}/eq-{f.stem}.ast.txt"]
  match (← readAll paths) with
  | .error e =>
    IO.eprintln s!"setup: {e}"
    pure (.error 2)
  | .ok texts =>
    let rec go (t : Tally) (fs : List EquivFixture) (ts : List String) :
        IO (Except UInt32 Tally) :=
      match fs, ts with
      | [], [] => pure (.ok t)
      | f :: fs', sourceText :: dumpText :: rest => do
        let t ← pureRow t s!"equivalence-{f.stem}"
          (equivalenceRow f dumpText sourceText)
        go t fs' rest
      | _, _ => do
        IO.eprintln "setup: unexpected equivalence file list"
        pure (.error 2)
    go t0 equivalenceFixtures texts

/-! ## docs row (slice S6) -/

private def docsPagePath : String :=
  "docs/planning/newuidmap-refinement-importer.md"

private def docsFixedTokens : List String :=
  [ "--read", "--decls", "--exprs", "--refusals", "--corpus", "--equivalence",
    "--docs",
    "unresolvedType", "unsupportedNode", "malformedDump",
    "OffsetOfExpr", "GCCAsmStmt", "DesignatedInitExpr",
    "RecoveryExpr", "AtomicExpr",
    "drop", "refuse",
    "CabsEgeneric", "TSpec_typeof_expr", "TSpec_typeof_type", "R2/R4",
    "Sealean/C/Frontend/Translate.lean:366",
    "Sealean/C/Frontend/Translate.lean:812",
    "55 project kinds", "92 kinds", "990", "28,725 project nodes",
    "18 units", "17 ok", "1 refused" ]

/-- The distinct `kind` column of `census.tsv`, in first-occurrence order. -/
private def censusKinds (text : String) : Except String (List String) :=
  match tsvLines text with
  | [] => .error "census.tsv: empty table"
  | header :: rows =>
    if header != censusHeader then
      .error s!"census.tsv: expected the header {censusHeader}, got '{header}'"
    else
      let rec go (acc : List String) :
          List String → Except String (List String)
        | [] => pure acc.reverse
        | line :: rest =>
          match line.splitOn "\t" with
          | [_, kind, _] =>
            if acc.contains kind then go acc rest
            else go (kind :: acc) rest
          | _ =>
            .error s!"census.tsv: expected three tab-separated fields in '{line}'"
      go [] rows

private def containsToken (text token : String) : Bool :=
  (text.splitOn token).length > 1

private def firstMissingToken (text : String) (tokens : List String) :
    Option String :=
  tokens.find? fun token => !containsToken text token

private def missingTokens (text : String) (tokens : List String) :
    List String :=
  tokens.filter fun token => !containsToken text token

private def runDocs (t0 : Tally) : IO (Except UInt32 Tally) := do
  match (← readAll [docsPagePath, censusPath]) with
  | .error e =>
    IO.eprintln s!"setup: {e}"
    pure (.error 2)
  | .ok [pageText, censusText] =>
    match censusKinds censusText with
    | .error e =>
      IO.eprintln s!"setup: {e}"
      pure (.error 2)
    | .ok kinds =>
      let tokens := distinct (kinds ++ docsFixedTokens)
      match firstMissingToken pageText tokens with
      | some token =>
        let t ← failRow t0 "docs-page" s!"missing page token: {token}"
        pure (.ok t)
      | none =>
        let mutated := pageText.replace "TSpec_typeof_expr" ""
        let missing := missingTokens mutated tokens
        if missing != ["TSpec_typeof_expr"] then
          let t ← failRow t0 "docs-page"
            "the in-memory deletion of TSpec_typeof_expr was not reported missing"
          pure (.ok t)
        else do
          let t ← passRowDetail t0 "docs-page"
            s!"{tokens.length} tokens present"
          pure (.ok t)
  | .ok _ =>
    IO.eprintln "setup: unexpected file list"
    pure (.error 2)

end ImportRun

def main (args : List String) : IO UInt32 := do
  match ImportRun.parseArgs args with
  | .error msg =>
    IO.eprintln msg
    return 2
  | .ok .help =>
    IO.println ImportRun.usage
    return 0
  | .ok (.run modes opts) =>
    let corpus : Option ImportRun.CorpusOpts :=
      match opts.dumps, opts.source, opts.build, opts.reference with
      | some dumps, some source, some build, some reference =>
        some { dumps := dumps, source := source, build := build, reference := reference }
      | _, _, _, _ => none
    let equivalence := modes.contains .equivalence
    let hasOpts := opts.dumps.isSome || opts.source.isSome || opts.build.isSome
      || opts.reference.isSome
    if modes.contains .corpus && corpus.isNone then
      IO.eprintln ImportRun.usage
      return 2
    if equivalence && opts.dumps.isNone then
      IO.eprintln ImportRun.usage
      return 2
    if !modes.contains .corpus && !equivalence && hasOpts then
      IO.eprintln ImportRun.usage
      return 2
    if !modes.contains .corpus
        && (opts.source.isSome || opts.build.isSome || opts.reference.isSome) then
      IO.eprintln ImportRun.usage
      return 2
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
      | .exprs =>
        match (← ImportRun.runExprs t) with
        | .ok t' => t := t'
        | .error code => return code
      | .refusals =>
        match (← ImportRun.runRefusals t) with
        | .ok t' => t := t'
        | .error code => return code
      | .corpus =>
        match corpus with
        | some o =>
          match (← ImportRun.runCorpus t o) with
          | .ok t' => t := t'
          | .error code => return code
        | none =>
          IO.eprintln ImportRun.usage
          return 2
      | .equivalence =>
        match opts.dumps with
        | some dumps =>
          match (← ImportRun.runEquivalence t dumps) with
          | .ok t' => t := t'
          | .error code => return code
        | none =>
          IO.eprintln ImportRun.usage
          return 2
      | .docs =>
        match (← ImportRun.runDocs t) with
        | .ok t' => t := t'
        | .error code => return code
    IO.println s!"{t.passed} passed, {t.failed} failed"
    return if t.failed = 0 then 0 else 1
