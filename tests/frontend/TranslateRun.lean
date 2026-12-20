/-
  Driver for the Cabs-to-source translation.

  usage: TranslateRun.lean [--admit | --unit | --refusals | --controls | --subset | --structural | --docs | --directives | --help]

  `--admit` parses `units/signature.c.i` and `units/admitted.c.i`, translates
  them, and checks the emitted functions' names, return types and parameter
  types, the expected program of `admitted.c.i`, and the source checker.
  `--unit` checks the pinned `units/json_parser.c.i` against the decoded
  `oracle/json_parser.cabs.json`: the two Cabs agree, both translate to the
  same program, that program equals the kernel value of the shipped program,
  it passes the source checker, its signatures and node histogram match the
  pinned values, and the checked-in fixture bytes stay unchanged.
  `--refusals` reads `refusal/manifest.tsv` and requires each snippet to be
  refused with the manifest's kind, constructor and position, and each twin
  to parse, translate, pass the source checker and define its named function.
  `--controls` perturbs the decoded oracle Cabs's first decimal integer
  literal and requires the perturbed unit to translate to a different program
  that the source checker accepts, requires the program checker to refuse a
  literal annotated with the wrong type, and requires the structural
  comparator to reject the perturbed unit.
  `--subset` reads `subset/manifest.tsv` and runs each listed fixture: an
  admitted fixture parses, translates to its expected program and passes the
  source checker, and a refused fixture parses and has its translation refused
  at the manifest's kind, constructor and position.
  `--structural` checks the stable named diagnostics of the excluded
  structural forms: the exact detail of the struct-definition, anonymous-struct,
  dot-member and pointer-depth refusals, the preserved unknown-tag and
  by-value struct details, the parser's `_Atomic` qualifier and type refusals,
  and the direct-construction `Q_Atomic`/`TSpec_Atomic` translation refusals.
  `--docs` reads `refusal/manifest.tsv` and `docs/planning/c-frontend.md` and
  requires the page to state every distinct manifest construct, every admitted
  C spelling, and every `STy` constructor name the adapter uses; a control
  deletes the first required token in memory and requires the same check to
  report exactly that token missing.
  `--directives` reads `directive/positive.c.i`, `directive/provenance.c.i`,
  `directive/provenance-no-file.c.i` and `directive/refusals.tsv`, checks the
  accepted pragma and line-marker forms through `Parser.parseUnit` and
  `Translate.translateUnit`, and requires each manifest refusal to carry its
  manifest kind, construct and mapped position.

  With no argument all eight groups run. Rows are `PASS <row>` or
  `FAIL <row>: <detail>`; the run ends with `N passed, M failed`. Exit status:
  0 when every row passed, 1 on a row failure, 2 on a usage or setup error.
-/
import Sealean.C.Frontend.Parser
import Sealean.C.Frontend.Translate
import Sealean.C.Source.Program
import CabsDiff

open Sealean.C.Source
open Sealean.C.Frontend.Parser
open Sealean.C.Frontend.Lexer
open Sealean.C.Frontend.Translate
open CabsDiff

namespace TranslateRun

/-! ## The shipped program's kernel value

`shippedProgram` is added by the `sourceProgram` command with `addDecl` and no
compiler IR, so an executable test cannot reference it directly: the generated
code has no definition to call. This command reads the definition's value from
the environment and adds the unchanged kernel value as a compiled definition,
`Sealean.C.Frontend.Check.shippedProgramValue`. The value is the environment's
term verbatim, not a re-elaboration or a paraphrase. -/

open Lean Elab Command in
elab "addShippedProgramValue" : command => do
  let env ← getEnv
  match env.find? ``Sealean.C.Source.shippedProgram with
  | some (.defnInfo d) =>
    liftCoreM <| Lean.addAndCompile (.defnDecl
      { name := `Sealean.C.Frontend.Check.shippedProgramValue,
        levelParams := [],
        type := mkConst ``Sealean.C.Source.Program,
        value := d.value,
        hints := .abbrev,
        safety := .safe })
  | _ => throwError "shippedProgram is missing"

addShippedProgramValue

/-! ## Command line -/

private inductive Mode where
  | admit
  | unit
  | refusals
  | controls
  | subset
  | structural
  | docs
  | directives

private inductive Request where
  | help
  | run (modes : List Mode)

private def usage : String :=
  "usage: TranslateRun.lean [--admit | --unit | --refusals | --controls | --subset | --structural | --docs | --directives | --help]"

private def parseArgs : List String → Except String Request
  | [] => .ok (.run [.admit, .unit, .refusals, .controls, .subset, .structural, .docs, .directives])
  | ["--admit"] => .ok (.run [.admit])
  | ["--unit"] => .ok (.run [.unit])
  | ["--refusals"] => .ok (.run [.refusals])
  | ["--controls"] => .ok (.run [.controls])
  | ["--subset"] => .ok (.run [.subset])
  | ["--structural"] => .ok (.run [.structural])
  | ["--docs"] => .ok (.run [.docs])
  | ["--directives"] => .ok (.run [.directives])
  | ["--help"] => .ok .help
  | _ => .error usage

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

/-! ## admit-signature -/

/-- The expected signature of `units/signature.c.i`, in declaration order. -/
private def expectedSignatures : List (String × STy × List (String × STy)) :=
  [ ("f", .void, []),
    ("g", .u64, [("p", .ptr .u8), ("n", .u64)]) ]

/-- Check the translated signatures and the source checker over the program. -/
private def checkSignatures (p : Program) : Except String Unit := do
  if p.funcs.length != expectedSignatures.length then
    throw s!"expected {expectedSignatures.length} functions, found {p.funcs.length}"
  if p.funcs.map (fun f => f.name) != expectedSignatures.map (fun e => e.1) then
    throw s!"function names differ: {repr (p.funcs.map (fun f => f.name))}"
  if p.funcs.map (fun f => f.ret) != expectedSignatures.map (fun e => e.2.1) then
    throw s!"return types differ: {repr (p.funcs.map (fun f => f.ret))}"
  if p.funcs.map (fun f => f.params) != expectedSignatures.map (fun e => e.2.2) then
    throw s!"parameter lists differ: {repr (p.funcs.map (fun f => f.params))}"
  if !checkProgram p then
    throw "checkProgram is false"

private def admitSignatureRow (src : String) : Except String Unit := do
  let tu ←
    match parseUnit "admitted/signature.c" src with
    | .ok tu => pure tu
    | .error e =>
      throw s!"parse {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
  let p ←
    match translateUnit tu with
    | .ok p => pure p
    | .error e =>
      throw s!"translate {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"
  checkSignatures p

/-! ## admit-admitted -/

/-- The right-nested sequence the source uses for a statement list. -/
private def chain : List SStmt → SStmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (chain rest)

/-- The body of the `do`/`while` statement of `admitted.c.i`. -/
private def admittedDoBody : SStmt :=
  .assign (.var "i" .int)
    (.arith .sub (.var "i" .int) (.num 1 .int) .int)

/-- The condition of the `do`/`while` statement of `admitted.c.i`. -/
private def admittedDoCond : SExpr :=
  .cmp .gt (.var "i" .int) (.num 0 .int)

/-- The expected program of `units/admitted.c.i`: the three functions, with the
typed term each admitted form denotes. -/
private def expectedAdmitted : Program where
  funcs :=
    [ { name := "sink", ret := .void, params := [("n", .u64)],
        body := .ret none },
      { name := "id", ret := .u64, params := [("n", .u64)],
        body := .ret (some (.var "n" .u64)) },
      { name := "f", ret := .u64, params := [("a", .ptr .u64), ("n", .u64)],
        body := chain
          [ .decl "x" .u64 (.undef .u64),
            .decl "p" (.ptr .u64)
              (.addrOfIndex (.var "a" (.ptr .u64)) (.num 1 .int) (.ptr .u64)),
            .decl "u" .u32 (.hexNum 255 .int),
            .decl "i" .int (.un .neg (.num 1 .int) .int),
            .decl "b" .u8 (.num 0 .int),
            .decl "l" .long (.num 2 .int),
            .assign (.var "x" .u64) (.num 0 .int),
            .assign (.var "x" .u64)
              (.arith .add (.var "x" .u64) (.var "u" .u32) .u64),
            .assign (.var "x" .u64)
              (.index (.var "a" (.ptr .u64)) (.var "i" .int) .u64),
            .assign (.index (.var "a" (.ptr .u64)) (.var "i" .int) .u64)
              (.var "n" .u64),
            .assign (.var "x" .u64) (.cast (.var "i" .int) .u64),
            .assign (.var "x" .u64) (.var "n" .u64),
            .assign (.var "x" .u64) (.un .neg (.var "l" .long) .long),
            .assign (.var "x" .u64) (.un .not (.var "b" .u8) .int),
            .assign (.var "x" .u64)
              (.shift .shl (.var "n" .u64) (.num 1 .int) .u64),
            .assign (.var "x" .u64)
              (.shift .shr (.var "n" .u64) (.num 1 .int) .u64),
            .assign (.var "x" .u64)
              (.arith .mul (.var "n" .u64) (.var "l" .long) .u64),
            .assign (.var "x" .u64)
              (.arith .div (.var "n" .u64) (.num 2 .int) .u64),
            .assign (.var "x" .u64)
              (.arith .mod (.var "n" .u64) (.num 3 .int) .u64),
            .assign (.var "x" .u64)
              (.arith .add (.var "n" .u64) (.num 1 .int) .u64),
            .assign (.var "x" .u64)
              (.arith .sub (.var "n" .u64) (.num 1 .int) .u64),
            .assign (.var "x" .u64)
              (.arith .band (.var "n" .u64) (.var "u" .u32) .u64),
            .assign (.var "x" .u64)
              (.arith .bxor (.var "n" .u64) (.var "u" .u32) .u64),
            .assign (.var "x" .u64)
              (.arith .bor (.var "n" .u64) (.var "u" .u32) .u64),
            .assign (.var "x" .u64) (.land (.var "n" .u64) (.var "b" .u8)),
            .assign (.var "x" .u64) (.lor (.var "n" .u64) (.var "b" .u8)),
            .assign (.var "x" .u64) (.cmp .lt (.var "n" .u64) (.num 3 .int)),
            .assign (.var "x" .u64) (.cmp .gt (.var "n" .u64) (.num 3 .int)),
            .assign (.var "x" .u64) (.cmp .le (.var "n" .u64) (.num 3 .int)),
            .assign (.var "x" .u64) (.cmp .ge (.var "n" .u64) (.num 3 .int)),
            .assign (.var "x" .u64) (.cmp .eq (.var "n" .u64) (.num 3 .int)),
            .assign (.var "x" .u64) (.cmp .ne (.var "n" .u64) (.num 3 .int)),
            .assign (.var "x" .u64)
              (.cond (.var "n" .u64) (.num 1 .int) (.num 2 .int) .int),
            .ite (.cmp .gt (.var "n" .u64) (.num 0 .int))
              (.assign (.var "x" .u64) (.num 1 .int))
              (.assign (.var "x" .u64) (.num 2 .int)),
            .loop (.cmp .lt (.var "i" .int) (.num 10 .int))
              (.assign (.var "i" .int)
                (.arith .add (.var "i" .int) (.num 1 .int) .int)),
            .seq admittedDoBody (.loop admittedDoCond admittedDoBody),
            .call "id" [.var "n" .u64] (some ("x", .u64)),
            .call "sink" [.var "n" .u64] none,
            .ret (some (.var "x" .u64)) ] } ]

private def admitAdmittedRow (src : String) : Except String Unit := do
  let tu ←
    match parseUnit "admitted/admitted.c" src with
    | .ok tu => pure tu
    | .error e =>
      throw s!"parse {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
  let p ←
    match translateUnit tu with
    | .ok p => pure p
    | .error e =>
      throw s!"translate {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"
  if !checkProgram p then
    throw "checkProgram is false"
  if p != expectedAdmitted then
    throw s!"translated program differs from the expected program: {repr p}"

private def runAdmit (t0 : Tally) : IO (Except UInt32 Tally) := do
  let sigR ← readFileOr "tests/frontend/units/signature.c.i"
  let admR ← readFileOr "tests/frontend/units/admitted.c.i"
  match sigR, admR with
  | .ok sigSrc, .ok admSrc =>
    let mut t := t0
    t ← pureRow t "admit-signature" (admitSignatureRow sigSrc)
    t ← pureRow t "admit-admitted" (admitAdmittedRow admSrc)
    pure (.ok t)
  | .error e, _ => IO.eprintln s!"setup: {e}"; pure (.error 2)
  | _, .error e => IO.eprintln s!"setup: {e}"; pure (.error 2)

/-! ## refusal rows -/

private structure RefusalRow where
  row : String
  kind : String
  construct : String
  file : String
  line : Nat
  col : Nat
  twin : String
  twinTag : String

private def refusalManifestPath : String :=
  "tests/frontend/refusal/manifest.tsv"

private def parseRefusalRow (text : String) : Except String RefusalRow :=
  match text.splitOn "\t" with
  | [row, kind, construct, file, lineNo, colNo, twin, twinTag] =>
    match lineNo.toNat?, colNo.toNat? with
    | some line, some col =>
      .ok { row, kind, construct, file, line, col, twin, twinTag }
    | _, _ => .error s!"malformed position in row {row}"
  | _ => .error s!"malformed manifest row: {text}"

private def errorKindName : TranslateErrorKind → String
  | .unsupportedConstruct => "unsupportedConstruct"
  | .typeError => "typeError"
  | .malformedUnit => "malformedUnit"

private def checkTwin (row : RefusalRow) : IO (Except String Unit) := do
  let path := "tests/frontend/refusal/twin/" ++ row.twin ++ ".c.i"
  match (← readFileOr path) with
  | .error e => pure (.error e)
  | .ok src =>
    match parseUnit path src with
    | .error e =>
      pure (.error s!"twin parse {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}")
    | .ok tu =>
      match translateUnit tu with
      | .error e =>
        pure (.error s!"twin translate {errorKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}")
      | .ok p =>
        if !checkProgram p then
          pure (.error s!"twin {row.twin} does not pass checkProgram")
        else if !p.funcs.any (fun f => f.name = row.twinTag) then
          pure (.error s!"twin {row.twin} does not define {row.twinTag}")
        else pure (.ok ())

private def checkRefusal (row : RefusalRow) : IO (Except String Unit) := do
  let snippet := "tests/frontend/" ++ row.file ++ ".i"
  match (← readFileOr snippet) with
  | .error e => pure (.error e)
  | .ok src =>
    match parseUnit row.file src with
    | .error e =>
      pure (.error s!"parse {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}")
    | .ok tu =>
      match translateUnit tu with
      | .ok _ => pure (.error "snippet translated instead of refusing")
      | .error e =>
        let observed :=
          s!"{errorKindName e.kind} {e.construct} at {e.file}:{e.line}:{e.col}"
        let wanted :=
          s!"{row.kind} {row.construct} at {row.file}:{row.line}:{row.col}"
        if errorKindName e.kind != row.kind then
          pure (.error s!"kind: observed {observed}, wanted {wanted}")
        else if e.construct != row.construct then
          pure (.error s!"construct: observed {observed}, wanted {wanted}")
        else if e.file != row.file || e.line != row.line || e.col != row.col then
          pure (.error s!"position: observed {observed}, wanted {wanted}")
        else if e.detail.isEmpty then
          pure (.error "refusal detail is empty")
        else checkTwin row

private def runRefusals (t0 : Tally) : IO (Except UInt32 Tally) := do
  match (← readFileOr refusalManifestPath) with
  | .error e => IO.eprintln s!"setup: {e}"; pure (.error 2)
  | .ok text =>
    let data := (text.splitOn "\n").drop 1 |>.filter (fun l => !l.isEmpty)
    if data.isEmpty then
      let t ← failRow t0 "refuse manifest"
        "no rows in tests/frontend/refusal/manifest.tsv"
      pure (.ok t)
    else do
      let mut t := t0
      for line in data do
        match parseRefusalRow line with
        | .error e => t ← failRow t "refuse manifest" e
        | .ok row =>
          t ← pureRow t ("refuse " ++ row.row) (← checkRefusal row)
      pure (.ok t)

/-! ## unit rows -/

private def unitPath : String := "tests/frontend/units/json_parser.c.i"
private def oraclePath : String := "tests/frontend/oracle/json_parser.cabs.json"
private def cPath : String := "c/json_parser.c"

/-- The checked-in fixture bytes, embedded so the runtime read is compared
against the bytes the driver was built from. -/
private def embeddedUnitSource : String := include_str "units/json_parser.c.i"
private def embeddedUnitOracle : String := include_str "oracle/json_parser.cabs.json"

private def parserTuOf (src : String) : Except String translation_unit :=
  match parseUnit "repo/c/json_parser.c" src with
  | .ok tu => .ok tu
  | .error e =>
    .error s!"parser {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"

private def parserProgramOf (src : String) : Except String Program := do
  let tu ← parserTuOf src
  match translateUnit tu with
  | .ok p => pure p
  | .error e =>
    throw s!"translate {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"

private def oracleTuOf (orc : String) : Except String translation_unit := do
  match CabsImport.parseJson orc with
  | .ok (_, tu) => pure tu
  | .error e => throw s!"oracle decode: {e}"

private def unitCabsRow (src orc : String) : Except String Unit := do
  let pu ← parserTuOf src
  let ou ← oracleTuOf orc
  compareTranslationUnit pu ou

private def unitTranslateRow (src orc : String) : Except String Unit := do
  let pu ← parserTuOf src
  let ou ← oracleTuOf orc
  let pp ←
    match translateUnit pu with
    | .ok p => pure p
    | .error e =>
      throw s!"translate(parser) {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"
  let op ←
    match translateUnit ou with
    | .ok p => pure p
    | .error e =>
      throw s!"translate(oracle) {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"
  if pp != op then
    throw "the two translated programs differ"

private def unitShippedRow (src : String) : Except String Unit := do
  let p ← parserProgramOf src
  if p != Sealean.C.Frontend.Check.shippedProgramValue then
    throw "the translated program differs from the kernel value of shippedProgram"

private def unitCheckRow (src : String) : Except String Unit := do
  let p ← parserProgramOf src
  if !checkProgram p then
    throw "checkProgram is false"

/-- The nine function signatures of the pinned unit, in definition order. -/
private def pinnedUnitSignatures : List (String × STy × List (String × STy)) :=
  [ ("scan_string", .u64, [("p", .ptr .u8), ("start", .u64), ("n", .u64)]),
    ("literal", .u64, [("p", .ptr .u8), ("i", .u64), ("n", .u64)]),
    ("scan_number", .u64, [("data", .ptr .u8), ("n", .u64), ("i", .u64)]),
    ("rfc_number", .u64, [("data", .ptr .u8), ("i", .u64), ("n", .u64)]),
    ("scan_token", .u64, [("p", .ptr .u8), ("i", .u64), ("n", .u64)]),
    ("grammar_step", .u64, [("st", .u64), ("tag", .u64)]),
    ("json_lex", .u64,
      [("data", .ptr .u8), ("n", .u64), ("tape", .ptr .u64), ("cap", .u64)]),
    ("json_machine", .u64, [("tape", .ptr .u64), ("count", .u64)]),
    ("json_parse", .u64,
      [("data", .ptr .u8), ("n", .u64), ("tape", .ptr .u64), ("cap", .u64)]) ]

private def cSpelling : STy → String
  | .void => "void"
  | .u8 => "uint8_t"
  | .u32 => "uint32_t"
  | .u64 => "uint64_t"
  | .int => "int"
  | .long => "long"
  | .ptr t => cSpelling t ++ " *"
  | .array t _ => cSpelling t
  | .struct name _ _ => name

private def paramFragment (p : String × STy) : String :=
  match p.2 with
  | .ptr _ => cSpelling p.2 ++ p.1
  | _ => cSpelling p.2 ++ " " ++ p.1

/-- Whether `line` is the definition of `(name, ret, params)` in the C source:
the return spelling and name at the start, and every parameter's spelling and
name on the same line. `static ` and the dropped `const` qualifier are the
only differences from the pinned signature. -/
private def isCLine (sig : String × STy × List (String × STy)) (line : String) : Bool :=
  let stripped :=
    if line.startsWith "static " then (line.drop 7).toString else line
  stripped.startsWith (cSpelling sig.2.1 ++ " " ++ sig.1 ++ "(") &&
    sig.2.2.all (fun p => stripped.contains (paramFragment p))

private def unitSignaturesRow (src csrc : String) : Except String Unit := do
  let p ← parserProgramOf src
  let got := p.funcs.map (fun f => (f.name, f.ret, f.params))
  if got != pinnedUnitSignatures then
    throw s!"signatures differ: {repr got}"
  let lines := csrc.splitOn "\n"
  let missing :=
    pinnedUnitSignatures.filter (fun s => !lines.any (isCLine s))
  if !missing.isEmpty then
    throw s!"C source lacks declarations for: {repr (missing.map (·.1))}"

/-! ## Node histogram -/

private def exprTags : SExpr → List String
  | .num _ _ => ["num"]
  | .hexNum _ _ => ["hexNum"]
  | .var _ _ => ["var"]
  | .index a i _ => "index" :: exprTags a ++ exprTags i
  | .un _ a _ => "un" :: exprTags a
  | .arith _ a b _ => "arith" :: exprTags a ++ exprTags b
  | .cmp _ a b => "cmp" :: exprTags a ++ exprTags b
  | .ptrCmp _ a b => "ptrCmp" :: exprTags a ++ exprTags b
  | .land a b => "land" :: exprTags a ++ exprTags b
  | .lor a b => "lor" :: exprTags a ++ exprTags b
  | .cond c a b _ => "cond" :: exprTags c ++ exprTags a ++ exprTags b
  | .shift _ a b _ => "shift" :: exprTags a ++ exprTags b
  | .cast a _ => "cast" :: exprTags a
  | .addrOfIndex a i _ => "addrOfIndex" :: exprTags a ++ exprTags i
  | .fieldLoad b _ _ _ => "fieldLoad" :: exprTags b
  | .addrOfField b _ _ _ => "addrOfField" :: exprTags b
  | .decay b _ _ _ => "decay" :: exprTags b
  | .memcmp a b _ => "memcmp" :: exprTags a ++ exprTags b
  | .bswap32 a => "bswap32" :: exprTags a
  | .sizeofType _ => ["sizeofType"]
  | .sizeofExpr a => "sizeofExpr" :: exprTags a
  | .alignofType _ => ["alignofType"]
  | .offsetofField _ _ _ => ["offsetofField"]
  | .undef _ => ["undef"]

private def lvalueTags : SLValue → List String
  | .var _ _ => ["var"]
  | .index a i _ => "index" :: exprTags a ++ exprTags i

private def stmtTags : SStmt → List String
  | .skip => ["skip"]
  | .seq a b => "seq" :: stmtTags a ++ stmtTags b
  | .decl _ _ e => "decl" :: exprTags e
  | .declCell _ _ => ["declCell"]
  | .declArray _ _ _ init =>
      "declArray" :: (match init with
        | none => []
        | some xs => xs.flatMap exprTags)
  | .block b => "block" :: stmtTags b
  | .assign lv e => "assign" :: lvalueTags lv ++ exprTags e
  | .ite c a b => "ite" :: exprTags c ++ stmtTags a ++ stmtTags b
  | .loop c b => "loop" :: exprTags c ++ stmtTags b
  | .ret none => ["ret"]
  | .ret (some e) => "ret" :: exprTags e
  | .call _ args _ => "call" :: args.flatMap exprTags
  | .externCall _ args _ => "externCall" :: args.flatMap exprTags

private def bump (acc : List (String × Nat)) (tag : String) :
    List (String × Nat) :=
  match acc with
  | [] => [(tag, 1)]
  | (t, n) :: rest => if t = tag then (t, n + 1) :: rest else (t, n) :: bump rest tag

private def histogram (tags : List String) : List (String × Nat) :=
  tags.foldl bump []

private def programTags (p : Program) : List String :=
  p.funcs.flatMap (fun f => stmtTags f.body)

/-- The pinned constructor histogram of the pinned unit's translated program,
in first-appearance order. -/
private def pinnedUnitCensus : List (String × Nat) :=
  [("seq", 72), ("decl", 17), ("arith", 206), ("var", 554), ("num", 450),
   ("loop", 5), ("land", 90), ("cmp", 218), ("ite", 82), ("index", 134),
   ("assign", 80), ("lor", 38), ("ret", 23), ("skip", 33), ("un", 3),
   ("call", 10), ("cond", 1)]

private def unitCensusRow (src : String) : Except String Unit := do
  let p ← parserProgramOf src
  let h := histogram (programTags p)
  if h != pinnedUnitCensus then
    throw s!"census differs: {repr h}"

private def runUnit (t0 : Tally) : IO (Except UInt32 Tally) := do
  let srcR ← readFileOr unitPath
  let orcR ← readFileOr oraclePath
  let cR ← readFileOr cPath
  match srcR, orcR, cR with
  | .ok src, .ok orc, .ok csrc =>
    let initial := src == embeddedUnitSource && orc == embeddedUnitOracle
    let mut t := t0
    t ← pureRow t "unit-cabs" (unitCabsRow src orc)
    t ← pureRow t "unit-translate" (unitTranslateRow src orc)
    t ← pureRow t "unit-shipped" (unitShippedRow src)
    t ← pureRow t "unit-check" (unitCheckRow src)
    t ← pureRow t "unit-signatures" (unitSignaturesRow src csrc)
    t ← pureRow t "unit-census" (unitCensusRow src)
    let src2R ← readFileOr unitPath
    let orc2R ← readFileOr oraclePath
    let after :=
      match src2R, orc2R with
      | .ok a, .ok b => a == src && b == orc
      | _, _ => false
    if initial && after then
      t ← passRow t "fixtures-readonly"
    else
      t ← failRow t "fixtures-readonly"
        (if !initial then
          "checked-in bytes differ from the embedded bytes before the rows"
        else
          "checked-in bytes changed during the run or could not be re-read")
    pure (.ok t)
  | .error e, _, _ => IO.eprintln s!"setup: {e}"; pure (.error 2)
  | _, .error e, _ => IO.eprintln s!"setup: {e}"; pure (.error 2)
  | _, _, .error e => IO.eprintln s!"setup: {e}"; pure (.error 2)

/-! ## Mutation controls

The controls read the decoded oracle Cabs rather than the pinned fixture. The
traversal below rewrites the first decimal integer constant it meets and
nothing else: it descends every statement, declaration, initializer and
expression constructor that can carry an expression, rebuilding each ancestor
unchanged. It returns the original literal text so the caller can show that the
perturbation took effect. -/

private def isDecimalDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def isDecimalText (s : String) : Bool :=
  !s.isEmpty && s.toList.all isDecimalDigit

/-- The successor of a decimal digit, with `9` wrapping to `0`. -/
private def bumpDigit (c : Char) : Char :=
  if c = '9' then '0' else Char.ofNat (c.toNat + 1)

/-- Increment the last digit of a decimal literal, changing nothing else. -/
private def bumpLastDigit (s : String) : String :=
  match s.toList.reverse with
  | [] => s
  | c :: rest => String.ofList ((bumpDigit c :: rest).reverse)

/-- Apply `f` to one child and rebuild through `k`; `none` means "no change
here", so the caller can try the next child. -/
private def onFirst {α β : Type} (f : α → Option (α × String)) (x : α)
    (k : α → β) : Option (β × String) :=
  match f x with
  | some (x', text) => some (k x', text)
  | none => none

private def perturbOption {α : Type} (f : α → Option (α × String)) :
    Option α → Option (Option α × String)
  | none => none
  | some x =>
    match f x with
    | some (x', text) => some (some x', text)
    | none => none

private def perturbListWith {α : Type} (f : α → Option (α × String)) :
    List α → Option (List α × String)
  | [] => none
  | x :: xs =>
    match f x with
    | some (x', text) => some (x' :: xs, text)
    | none =>
      match perturbListWith f xs with
      | some (xs', text) => some (x :: xs', text)
      | none => none

mutual

private partial def perturbExpr (e : cabs_expression) :
    Option (cabs_expression × String) :=
  match e with
  | .CabsExpression loc node =>
    onFirst perturbExprNode node (fun node' => .CabsExpression loc node')

private partial def perturbExprNode :
    cabs_expression_ → Option (cabs_expression_ × String)
  | .CabsEident _ => none
  | .CabsEconst (.CabsInteger_const (text, none)) =>
    if isDecimalText text then
      some (.CabsEconst (.CabsInteger_const (bumpLastDigit text, none)), text)
    else none
  | .CabsEconst _ => none
  | .CabsEstring _ => none
  | .CabsEgeneric e assocs =>
    onFirst perturbExpr e (fun e' => .CabsEgeneric e' assocs) <|>
      onFirst (perturbListWith perturbAssoc) assocs
        (fun assocs' => .CabsEgeneric e assocs')
  | .CabsEsubscript a b =>
    onFirst perturbExpr a (fun a' => .CabsEsubscript a' b) <|>
      onFirst perturbExpr b (fun b' => .CabsEsubscript a b')
  | .CabsEcall fn args attrs =>
    onFirst perturbExpr fn (fun fn' => .CabsEcall fn' args attrs) <|>
      onFirst (perturbListWith perturbExpr) args
        (fun args' => .CabsEcall fn args' attrs)
  | .CabsEmemberof e id =>
    onFirst perturbExpr e (fun e' => .CabsEmemberof e' id)
  | .CabsEmemberofptr e id =>
    onFirst perturbExpr e (fun e' => .CabsEmemberofptr e' id)
  | .CabsEpostincr e => onFirst perturbExpr e (fun e' => .CabsEpostincr e')
  | .CabsEpostdecr e => onFirst perturbExpr e (fun e' => .CabsEpostdecr e')
  | .CabsEcompound t inits =>
    onFirst perturbTypeName t (fun t' => .CabsEcompound t' inits) <|>
      onFirst perturbInitPairList inits (fun inits' => .CabsEcompound t inits')
  | .CabsEpreincr e => onFirst perturbExpr e (fun e' => .CabsEpreincr e')
  | .CabsEpredecr e => onFirst perturbExpr e (fun e' => .CabsEpredecr e')
  | .CabsEunary op e =>
    onFirst perturbExpr e (fun e' => .CabsEunary op e')
  | .CabsEsizeof_expr e =>
    onFirst perturbExpr e (fun e' => .CabsEsizeof_expr e')
  | .CabsEsizeof_type t =>
    onFirst perturbTypeName t (fun t' => .CabsEsizeof_type t')
  | .CabsEalignof t =>
    onFirst perturbTypeName t (fun t' => .CabsEalignof t')
  | .CabsEcast t e =>
    onFirst perturbTypeName t (fun t' => .CabsEcast t' e) <|>
      onFirst perturbExpr e (fun e' => .CabsEcast t e')
  | .CabsEbinary op a b =>
    onFirst perturbExpr a (fun a' => .CabsEbinary op a' b) <|>
      onFirst perturbExpr b (fun b' => .CabsEbinary op a b')
  | .CabsEcond c a b =>
    onFirst perturbExpr c (fun c' => .CabsEcond c' a b) <|>
      onFirst perturbExpr a (fun a' => .CabsEcond c a' b) <|>
      onFirst perturbExpr b (fun b' => .CabsEcond c a b')
  | .CabsEassign op a b =>
    onFirst perturbExpr a (fun a' => .CabsEassign op a' b) <|>
      onFirst perturbExpr b (fun b' => .CabsEassign op a b')
  | .CabsEcomma a b =>
    onFirst perturbExpr a (fun a' => .CabsEcomma a' b) <|>
      onFirst perturbExpr b (fun b' => .CabsEcomma a b')
  | .CabsEassert e => onFirst perturbExpr e (fun e' => .CabsEassert e')
  | .CabsEoffsetof t id =>
    onFirst perturbTypeName t (fun t' => .CabsEoffsetof t' id)
  | .CabsEva_start e id =>
    onFirst perturbExpr e (fun e' => .CabsEva_start e' id)
  | .CabsEva_copy a b =>
    onFirst perturbExpr a (fun a' => .CabsEva_copy a' b) <|>
      onFirst perturbExpr b (fun b' => .CabsEva_copy a b')
  | .CabsEva_arg e t =>
    onFirst perturbExpr e (fun e' => .CabsEva_arg e' t) <|>
      onFirst perturbTypeName t (fun t' => .CabsEva_arg e t')
  | .CabsEva_end e => onFirst perturbExpr e (fun e' => .CabsEva_end e')
  | .CabsEprint_type e => onFirst perturbExpr e (fun e' => .CabsEprint_type e')
  | .CabsEbmc_assume e => onFirst perturbExpr e (fun e' => .CabsEbmc_assume e')
  | .CabsElabel_addressGNU _ => none
  | .CabsEgcc_statement ss =>
    onFirst (perturbListWith perturbStatement) ss
      (fun ss' => .CabsEgcc_statement ss')
  | .CabsEcondGNU a b =>
    onFirst perturbExpr a (fun a' => .CabsEcondGNU a' b) <|>
      onFirst perturbExpr b (fun b' => .CabsEcondGNU a b')
  | .CabsEbuiltinGNU g =>
    onFirst perturbGnu g (fun g' => .CabsEbuiltinGNU g')

private partial def perturbAssoc (a : cabs_generic_association) :
    Option (cabs_generic_association × String) :=
  match a with
  | .GA_type t e =>
    onFirst perturbTypeName t (fun t' => .GA_type t' e) <|>
      onFirst perturbExpr e (fun e' => .GA_type t e')
  | .GA_default e => onFirst perturbExpr e (fun e' => .GA_default e')

private partial def perturbGnu (g : gnu_builtin_function) :
    Option (gnu_builtin_function × String) :=
  match g with
  | .GNUbuiltin_types_compatible_p t u =>
    onFirst perturbTypeName t (fun t' => .GNUbuiltin_types_compatible_p t' u) <|>
      onFirst perturbTypeName u (fun u' => .GNUbuiltin_types_compatible_p t u')
  | .GNUbuiltin_choose_expr a b c =>
    onFirst perturbExpr a (fun a' => .GNUbuiltin_choose_expr a' b c) <|>
      onFirst perturbExpr b (fun b' => .GNUbuiltin_choose_expr a b' c) <|>
      onFirst perturbExpr c (fun c' => .GNUbuiltin_choose_expr a b c')

private partial def perturbTypeName (t : type_name) :
    Option (type_name × String) :=
  match t with
  | .Type_name attrs specs quals aligns abs =>
    onFirst (perturbListWith perturbTypeSpec) specs
        (fun specs' => .Type_name attrs specs' quals aligns abs) <|>
      onFirst (perturbListWith perturbAlignmentSpecifier) aligns
        (fun aligns' => .Type_name attrs specs quals aligns' abs) <|>
      onFirst (perturbOption perturbAbstractDeclarator) abs
        (fun abs' => .Type_name attrs specs quals aligns abs')

private partial def perturbTypeSpec (t : cabs_type_specifier) :
    Option (cabs_type_specifier × String) :=
  match t with
  | .TSpec loc node =>
    onFirst perturbTypeSpecNode node (fun node' => .TSpec loc node')

private partial def perturbTypeSpecNode :
    cabs_type_specifier_ → Option (cabs_type_specifier_ × String)
  | .TSpec_void | .TSpec_char | .TSpec_short | .TSpec_int | .TSpec_long
  | .TSpec_float | .TSpec_double | .TSpec_signed | .TSpec_unsigned
  | .TSpec_Bool | .TSpec_Complex => none
  | .TSpec_Atomic t =>
    onFirst perturbTypeName t (fun t' => .TSpec_Atomic t')
  | .TSpec_struct attrs id ods =>
    onFirst (perturbOption (perturbListWith perturbStructDecl)) ods
      (fun ods' => .TSpec_struct attrs id ods')
  | .TSpec_union attrs id ods =>
    onFirst (perturbOption (perturbListWith perturbStructDecl)) ods
      (fun ods' => .TSpec_union attrs id ods')
  | .TSpec_enum attrs id ovals =>
    onFirst (perturbOption perturbEnumValues) ovals
      (fun ovals' => .TSpec_enum attrs id ovals')
  | .TSpec_name _ => none
  | .TSpec_typeof_expr e =>
    onFirst perturbExpr e (fun e' => .TSpec_typeof_expr e')
  | .TSpec_typeof_type t =>
    onFirst perturbTypeName t (fun t' => .TSpec_typeof_type t')

private partial def perturbEnumValues :
    List (identifier × attributes × Option cabs_expression) →
      Option (List (identifier × attributes × Option cabs_expression) × String)
  | [] => none
  | (id, attrs, ov) :: rest =>
    match perturbOption perturbExpr ov with
    | some (ov', text) => some ((id, attrs, ov') :: rest, text)
    | none =>
      match perturbEnumValues rest with
      | some (rest', text) => some ((id, attrs, ov) :: rest', text)
      | none => none

private partial def perturbStructDecl (d : struct_declaration) :
    Option (struct_declaration × String) :=
  match d with
  | .Struct_declaration attrs attrs' specs quals aligns decls =>
    onFirst (perturbListWith perturbTypeSpec) specs
        (fun specs' => .Struct_declaration attrs attrs' specs' quals aligns decls) <|>
      onFirst (perturbListWith perturbAlignmentSpecifier) aligns
        (fun aligns' => .Struct_declaration attrs attrs' specs quals aligns' decls) <|>
      onFirst (perturbListWith perturbStructDeclarator) decls
        (fun decls' => .Struct_declaration attrs attrs' specs quals aligns decls')
  | .Struct_assert sa =>
    onFirst perturbStaticAssert sa (fun sa' => .Struct_assert sa')

private partial def perturbStructDeclarator (d : struct_declarator) :
    Option (struct_declarator × String) :=
  match d with
  | .SDecl_simple d =>
    onFirst perturbDeclarator d (fun d' => .SDecl_simple d')
  | .SDecl_bitfield od e =>
    onFirst (perturbOption perturbDeclarator) od
        (fun od' => .SDecl_bitfield od' e) <|>
      onFirst perturbExpr e (fun e' => .SDecl_bitfield od e')

private partial def perturbStaticAssert (s : static_assert_declaration) :
    Option (static_assert_declaration × String) :=
  match s with
  | .Static_assert e str =>
    onFirst perturbExpr e (fun e' => .Static_assert e' str)

private partial def perturbAlignmentSpecifier (a : alignment_specifier) :
    Option (alignment_specifier × String) :=
  match a with
  | .AS_type t => onFirst perturbTypeName t (fun t' => .AS_type t')
  | .AS_expr e => onFirst perturbExpr e (fun e' => .AS_expr e')

private partial def perturbDeclarator (d : declarator) :
    Option (declarator × String) :=
  match d with
  | .Declarator p dd =>
    onFirst perturbDirectDeclarator dd (fun dd' => .Declarator p dd')

private partial def perturbDirectDeclarator (d : direct_declarator) :
    Option (direct_declarator × String) :=
  match d with
  | .DDecl_identifier _ _ => none
  | .DDecl_declarator d =>
    onFirst perturbDeclarator d (fun d' => .DDecl_declarator d')
  | .DDecl_array dd arr =>
    onFirst perturbDirectDeclarator dd (fun dd' => .DDecl_array dd' arr) <|>
      onFirst perturbArrayDeclarator arr (fun arr' => .DDecl_array dd arr')
  | .DDecl_function dd ptl =>
    onFirst perturbDirectDeclarator dd (fun dd' => .DDecl_function dd' ptl) <|>
      onFirst perturbParamTypeList ptl (fun ptl' => .DDecl_function dd ptl')

private partial def perturbArrayDeclarator (a : array_declarator) :
    Option (array_declarator × String) :=
  match a with
  | .ADecl loc attrs quals isStatic osize =>
    onFirst (perturbOption perturbArraySize) osize
      (fun osize' => .ADecl loc attrs quals isStatic osize')

private partial def perturbArraySize (s : array_declarator_size) :
    Option (array_declarator_size × String) :=
  match s with
  | .ADeclSize_expression e =>
    onFirst perturbExpr e (fun e' => .ADeclSize_expression e')
  | .ADeclSize_asterisk => none

private partial def perturbParamTypeList (p : parameter_type_list) :
    Option (parameter_type_list × String) :=
  match p with
  | .Params params variadic attrs =>
    onFirst (perturbListWith perturbParameterDeclaration) params
      (fun params' => .Params params' variadic attrs)

private partial def perturbParameterDeclaration (d : parameter_declaration) :
    Option (parameter_declaration × String) :=
  match d with
  | .PDeclaration_decl attrs specs d =>
    onFirst perturbSpecifiers specs
        (fun specs' => .PDeclaration_decl attrs specs' d) <|>
      onFirst perturbDeclarator d (fun d' => .PDeclaration_decl attrs specs d')
  | .PDeclaration_abs_decl attrs specs oabs =>
    onFirst perturbSpecifiers specs
        (fun specs' => .PDeclaration_abs_decl attrs specs' oabs) <|>
      onFirst (perturbOption perturbAbstractDeclarator) oabs
        (fun oabs' => .PDeclaration_abs_decl attrs specs oabs')

private partial def perturbAbstractDeclarator (d : abstract_declarator) :
    Option (abstract_declarator × String) :=
  match d with
  | .AbsDecl_pointer _ => none
  | .AbsDecl_direct op dad =>
    onFirst perturbDirectAbstractDeclarator dad
      (fun dad' => .AbsDecl_direct op dad')

private partial def perturbDirectAbstractDeclarator
    (d : direct_abstract_declarator) :
    Option (direct_abstract_declarator × String) :=
  match d with
  | .DAbs_abs_declarator a =>
    onFirst perturbAbstractDeclarator a (fun a' => .DAbs_abs_declarator a')
  | .DAbs_array odad arr =>
    onFirst (perturbOption perturbDirectAbstractDeclarator) odad
        (fun odad' => .DAbs_array odad' arr) <|>
      onFirst perturbArrayDeclarator arr (fun arr' => .DAbs_array odad arr')
  | .DAbs_function odad ptl =>
    onFirst (perturbOption perturbDirectAbstractDeclarator) odad
        (fun odad' => .DAbs_function odad' ptl) <|>
      onFirst perturbParamTypeList ptl (fun ptl' => .DAbs_function odad ptl')

private partial def perturbSpecifiers (s : specifiers) :
    Option (specifiers × String) :=
  onFirst (perturbListWith perturbTypeSpec) s.type_specifiers
      (fun ts => { s with type_specifiers := ts }) <|>
    onFirst (perturbListWith perturbAlignmentSpecifier) s.alignment_specifiers
      (fun aligns => { s with alignment_specifiers := aligns })

private partial def perturbInitDeclarator (d : init_declarator) :
    Option (init_declarator × String) :=
  match d with
  | .InitDecl loc d oinit =>
    onFirst perturbDeclarator d (fun d' => .InitDecl loc d' oinit) <|>
      onFirst (perturbOption perturbInitializer) oinit
        (fun oinit' => .InitDecl loc d oinit')

private partial def perturbInitializer (i : initializer_) :
    Option (initializer_ × String) :=
  match i with
  | .Init_expr e => onFirst perturbExpr e (fun e' => .Init_expr e')
  | .Init_list loc pairs =>
    onFirst perturbInitPairList pairs (fun pairs' => .Init_list loc pairs')

private partial def perturbInitPairList :
    List (Option (List designator) × initializer_) →
      Option (List (Option (List designator) × initializer_) × String)
  | [] => none
  | (odesig, init) :: rest =>
    onFirst (perturbOption (perturbListWith perturbDesignator)) odesig
        (fun odesig' => (odesig', init) :: rest) <|>
      onFirst perturbInitializer init
        (fun init' => (odesig, init') :: rest) <|>
      onFirst perturbInitPairList rest
        (fun rest' => (odesig, init) :: rest')

private partial def perturbDesignator (d : designator) :
    Option (designator × String) :=
  match d with
  | .Desig_array e => onFirst perturbExpr e (fun e' => .Desig_array e')
  | .Desig_member _ => none

private partial def perturbDeclaration (d : cabs_declaration) :
    Option (cabs_declaration × String) :=
  match d with
  | .Declaration_base attrs specs inits =>
    onFirst perturbSpecifiers specs
        (fun specs' => .Declaration_base attrs specs' inits) <|>
      onFirst (perturbListWith perturbInitDeclarator) inits
        (fun inits' => .Declaration_base attrs specs inits')
  | .Declaration_static_assert sa =>
    onFirst perturbStaticAssert sa (fun sa' => .Declaration_static_assert sa')
  | .Declaration_attribute _ => none

private partial def perturbStatement (s : cabs_statement) :
    Option (cabs_statement × String) :=
  match s with
  | .CabsStatement loc attrs node =>
    onFirst perturbStatementNode node (fun node' => .CabsStatement loc attrs node')

private partial def perturbStatementNode :
    cabs_statement_ → Option (cabs_statement_ × String)
  | .CabsSlabel id s =>
    onFirst perturbStatement s (fun s' => .CabsSlabel id s')
  | .CabsScase e s =>
    onFirst perturbExpr e (fun e' => .CabsScase e' s) <|>
      onFirst perturbStatement s (fun s' => .CabsScase e s')
  | .CabsSdefault s =>
    onFirst perturbStatement s (fun s' => .CabsSdefault s')
  | .CabsSblock ss =>
    onFirst (perturbListWith perturbStatement) ss
      (fun ss' => .CabsSblock ss')
  | .CabsSdecl d =>
    onFirst perturbDeclaration d (fun d' => .CabsSdecl d')
  | .CabsSnull => none
  | .CabsSexpr e => onFirst perturbExpr e (fun e' => .CabsSexpr e')
  | .CabsSif e s os =>
    onFirst perturbExpr e (fun e' => .CabsSif e' s os) <|>
      onFirst perturbStatement s (fun s' => .CabsSif e s' os) <|>
      onFirst (perturbOption perturbStatement) os
        (fun os' => .CabsSif e s os')
  | .CabsSswitch e s =>
    onFirst perturbExpr e (fun e' => .CabsSswitch e' s) <|>
      onFirst perturbStatement s (fun s' => .CabsSswitch e s')
  | .CabsSwhile e s =>
    onFirst perturbExpr e (fun e' => .CabsSwhile e' s) <|>
      onFirst perturbStatement s (fun s' => .CabsSwhile e s')
  | .CabsSdo e s =>
    onFirst perturbExpr e (fun e' => .CabsSdo e' s) <|>
      onFirst perturbStatement s (fun s' => .CabsSdo e s')
  | .CabsSfor ofc oe1 oe2 s =>
    onFirst (perturbOption perturbForClause) ofc
        (fun ofc' => .CabsSfor ofc' oe1 oe2 s) <|>
      onFirst (perturbOption perturbExpr) oe1
        (fun oe1' => .CabsSfor ofc oe1' oe2 s) <|>
      onFirst (perturbOption perturbExpr) oe2
        (fun oe2' => .CabsSfor ofc oe1 oe2' s) <|>
      onFirst perturbStatement s (fun s' => .CabsSfor ofc oe1 oe2 s')
  | .CabsSgoto _ => none
  | .CabsScontinue => none
  | .CabsSbreak => none
  | .CabsSreturn oe =>
    onFirst (perturbOption perturbExpr) oe (fun oe' => .CabsSreturn oe')
  | .CabsSpar ss =>
    onFirst (perturbListWith perturbStatement) ss (fun ss' => .CabsSpar ss')
  | .CabsSasm _ _ _ => none
  | .CabsScaseGNU e1 e2 s =>
    onFirst perturbExpr e1 (fun e1' => .CabsScaseGNU e1' e2 s) <|>
      onFirst perturbExpr e2 (fun e2' => .CabsScaseGNU e1 e2' s) <|>
      onFirst perturbStatement s (fun s' => .CabsScaseGNU e1 e2 s')
  | .CabsSmarker s =>
    onFirst perturbStatement s (fun s' => .CabsSmarker s')

private partial def perturbForClause (c : for_clause) :
    Option (for_clause × String) :=
  match c with
  | .FC_expr e => onFirst perturbExpr e (fun e' => .FC_expr e')
  | .FC_decl loc d =>
    onFirst perturbDeclaration d (fun d' => .FC_decl loc d')

private partial def perturbFunctionDefinition (f : function_definition) :
    Option (function_definition × String) :=
  match f with
  | .FunDef loc attrs specs d body =>
    onFirst perturbSpecifiers specs
        (fun specs' => .FunDef loc attrs specs' d body) <|>
      onFirst perturbDeclarator d
        (fun d' => .FunDef loc attrs specs d' body) <|>
      onFirst perturbStatement body
        (fun body' => .FunDef loc attrs specs d body')

private partial def perturbExternal (d : external_declaration) :
    Option (external_declaration × String) :=
  match d with
  | .EDecl_func f =>
    onFirst perturbFunctionDefinition f (fun f' => .EDecl_func f')
  | .EDecl_decl d =>
    onFirst perturbDeclaration d (fun d' => .EDecl_decl d')
  | .EDecl_magic _ => none
  -- The CN declaration forms carry no `cabs_expression`.
  | .EDecl_funcCN _ => none
  | .EDecl_lemmaCN _ => none
  | .EDecl_predCN _ => none
  | .EDecl_datatypeCN _ => none
  | .EDecl_type_synCN _ => none
  | .EDecl_fun_specCN _ => none

end

private structure Perturbation where
  original : String
  perturbed : String
  unit : translation_unit

/-- Rewrite the first decimal integer constant of the unit. -/
private def perturbFirstDecimal (tu : translation_unit) : Option Perturbation :=
  match tu with
  | .TUnit decls =>
    match perturbListWith perturbExternal decls with
    | some (decls', text) =>
      some { original := text, perturbed := bumpLastDigit text,
             unit := .TUnit decls' }
    | none => none

/-! ## control rows -/

/-- The perturbed unit translates to a different, checkable program. -/
private def negativeLiteralRow (orc : String) : Except String Unit := do
  let tu ← oracleTuOf orc
  let p ←
    match perturbFirstDecimal tu with
    | some p => pure p
    | none => throw "the decoded oracle has no decimal integer constant"
  if p.perturbed = p.original then
    throw s!"the perturbation left the literal unchanged: {p.original}"
  let prog ←
    match translateUnit p.unit with
    | .ok prog => pure prog
    | .error e =>
      throw s!"translate(perturbed) {errorKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"
  if !checkProgram prog then
    throw s!"the perturbed unit's program fails checkProgram ({p.original} -> {p.perturbed})"
  if prog = Sealean.C.Frontend.Check.shippedProgramValue then
    throw s!"the perturbed unit's program equals the shipped program ({p.original} -> {p.perturbed})"

/-- A literal annotated with a type its value does not have is refused. -/
private def negativeAnnotationRow : Except String Unit := do
  let prog : Program :=
    { funcs :=
      [ { name := "f", ret := .long, params := [],
          body := .ret (some (.num 0 .long)) } ] }
  if checkProgram prog then
    throw "checkProgram accepted a literal 0 annotated long, though numTy 0 is int"

/-- The structural comparator rejects the perturbed unit. -/
private def negativeComparatorRow (orc : String) : Except String Unit := do
  let tu ← oracleTuOf orc
  let p ←
    match perturbFirstDecimal tu with
    | some p => pure p
    | none => throw "the decoded oracle has no decimal integer constant"
  match compareTranslationUnit p.unit tu with
  | .ok () =>
    throw s!"the comparator accepted the perturbed unit ({p.original} -> {p.perturbed})"
  | .error detail =>
    if detail.isEmpty then
      throw "the comparator rejected the perturbed unit with an empty message"
    else pure ()

private def runControls (t0 : Tally) : IO (Except UInt32 Tally) := do
  match (← readFileOr oraclePath) with
  | .error e => IO.eprintln s!"setup: {e}"; pure (.error 2)
  | .ok orc =>
    let mut t := t0
    t ← pureRow t "negative-literal" (negativeLiteralRow orc)
    t ← pureRow t "negative-annotation" negativeAnnotationRow
    t ← pureRow t "negative-comparator" (negativeComparatorRow orc)
    pure (.ok t)

/-! ## docs row

The page's type section is the reader-facing record of what the adapter
admits. This row reads it and the manifest together: every construct the
manifest refuses, every admitted C spelling, and every `STy` constructor name
the adapter uses must occur literally in the page. A control deletes the first
required token's first occurrence in memory and runs the same check, so a page
that has been truncated back to a partial table is not accepted merely because
the checker's token list moved with it. -/

private def docsPagePath : String := "docs/planning/c-frontend.md"

/-- The admitted C spellings the page's reference list carries. -/
private def admittedCSpellings : List String :=
  ["void", "unsigned char", "int", "signed", "signed int", "unsigned",
   "unsigned int", "long", "long int", "signed long", "signed long int",
   "long long", "long long int", "signed long long", "signed long long int",
   "unsigned long", "unsigned long int", "unsigned long long",
   "unsigned long long int", "uint8_t", "uint32_t", "uint64_t", "int32_t",
   "int64_t", "int8_t", "int16_t", "uint16_t"]

/-- The `STy` constructor names the page's type table carries. -/
private def styNames : List String :=
  [".void", ".u8", ".u32", ".u64", ".int", ".long", ".ptr", ".array", ".struct"]

/-- The distinct `construct` values of the manifest's data rows, in order. -/
private def manifestConstructs (text : String) : List String :=
  ((text.splitOn "\n").drop 1).filterMap fun line =>
    match line.splitOn "\t" with
    | _ :: _ :: construct :: _ => some construct
    | _ => none

private def dedup (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- The required tokens: manifest constructs, admitted spellings, `STy` names. -/
private def requiredDocsTokens (manifest : String) : List String :=
  dedup (manifestConstructs manifest ++ admittedCSpellings ++ styNames)

/-- The required tokens that do not occur literally in `page`. -/
private def missingTokens (page : String) (tokens : List String) : List String :=
  tokens.filter fun t => !page.contains t

private def joinWith (sep : String) : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ sep ++ joinWith sep rest

/-- `s` with the first occurrence of `sub` deleted and every later occurrence
left in place. -/
private def removeFirstSubstring (s sub : String) : String :=
  match s.splitOn sub with
  | [] => s
  | first :: rest => first ++ joinWith sub rest

private def docsPageRow (tokens : List String) (page : String) :
    Except String Unit := do
  let missing := missingTokens page tokens
  if !missing.isEmpty then
    throw s!"page lacks {missing.length} required tokens: {repr missing}"
  let first ←
    match tokens with
    | [] => throw "no required tokens"
    | t :: _ => pure t
  let mutated := removeFirstSubstring page first
  if mutated == page then
    throw s!"control: {repr first} does not occur in the page"
  let controlMissing := missingTokens mutated tokens
  if controlMissing != [first] then
    throw s!"control: deleting {repr first} made the check report {repr controlMissing}"

private def runDocs (t0 : Tally) : IO (Except UInt32 Tally) := do
  match (← readFileOr refusalManifestPath) with
  | .error e => IO.eprintln s!"setup: {e}"; pure (.error 2)
  | .ok manifest =>
    match (← readFileOr docsPagePath) with
    | .error e => IO.eprintln s!"setup: {e}"; pure (.error 2)
    | .ok page =>
      let t ← pureRow t0 "docs-page"
        (docsPageRow (requiredDocsTokens manifest) page)
      pure (.ok t)

/-! ## directive rows

The directive rows cover the accepted inert directives and the refused
directive forms at the `parseUnit` boundary. The positive fixture checks the
translated program and its function bindings; the provenance fixtures check
the mapped file, line and column of a refused construct after accepted
markers; the manifest rows check the lexical refusal spelling and mapped
position of each refused directive. -/

private def parseKindName : ParseErrorKind → String
  | .lexical => "lexical"
  | .unsupportedConstruct => "unsupportedConstruct"

private def directivePositiveRow (src : String) : Except String Unit := do
  let tu ←
    match parseUnit "directive/positive.c" src with
    | .ok tu => pure tu
    | .error e =>
      throw s!"parse {parseKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
  let p ←
    match translateUnit tu with
    | .ok p => pure p
    | .error e =>
      throw s!"translate {errorKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"
  if !checkProgram p then
    throw "checkProgram is false"
  let names := p.funcs.map (fun f => f.name)
  if names != ["f", "g"] then
    throw s!"function names differ: {repr names}"
  let rets := p.funcs.map (fun f => f.ret)
  if rets != [.void, .int] then
    throw s!"return types differ: {repr rets}"
  let params := p.funcs.map (fun f => f.params)
  if params != [[], [("x", .int)]] then
    throw s!"parameter lists differ: {repr params}"

private def directiveProvenanceRow (src inputPath wantFile : String)
    (wantLine : Nat) : Except String Unit := do
  match parseUnit inputPath src with
  | .error e =>
    throw s!"parse {parseKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
  | .ok tu =>
    match translateUnit tu with
    | .ok _ => throw "unit translated instead of refusing"
    | .error e =>
      let observed :=
        s!"{errorKindName e.kind} {e.construct} at {e.file}:{e.line}:{e.col}"
      let wanted :=
        s!"unsupportedConstruct CabsSbreak at {wantFile}:{wantLine}:16"
      if errorKindName e.kind != "unsupportedConstruct" then
        throw s!"kind: observed {observed}, wanted {wanted}"
      else if e.construct != "CabsSbreak" then
        throw s!"construct: observed {observed}, wanted {wanted}"
      else if e.file != wantFile || e.line != wantLine || e.col != 16 then
        throw s!"position: observed {observed}, wanted {wanted}"
      else pure ()

private structure DirectiveRefusalRow where
  row : String
  fixture : String
  inputPath : String
  kind : String
  construct : String
  file : String
  line : Nat
  col : Nat

private def directiveManifestPath : String :=
  "tests/frontend/directive/refusals.tsv"

private def parseDirectiveRefusalRow (text : String) :
    Except String DirectiveRefusalRow :=
  match text.splitOn "\t" with
  | [row, fixture, inputPath, kind, construct, file, lineNo, colNo] =>
    match lineNo.toNat?, colNo.toNat? with
    | some line, some col =>
      if row.isEmpty || fixture.isEmpty || inputPath.isEmpty || kind.isEmpty ||
          construct.isEmpty || file.isEmpty || line == 0 || col == 0 then
        .error s!"malformed directive refusal row {row}"
      else
        .ok { row, fixture, inputPath, kind, construct, file, line, col }
    | _, _ => .error s!"malformed position in row {row}"
  | _ => .error s!"malformed manifest row: {text}"

private def checkDirectiveRefusal (row : DirectiveRefusalRow) :
    IO (Except String Unit) := do
  let fixture := "tests/frontend/directive/" ++ row.fixture
  match (← readFileOr fixture) with
  | .error e => pure (.error e)
  | .ok src =>
    match parseUnit row.inputPath src with
    | .ok _ => pure (.error "fixture parsed instead of refusing")
    | .error e =>
      let observed :=
        s!"{parseKindName e.kind} {e.construct} at {e.file}:{e.line}:{e.col}"
      let wanted :=
        s!"{row.kind} {row.construct} at {row.file}:{row.line}:{row.col}"
      if parseKindName e.kind != row.kind then
        pure (.error s!"kind: observed {observed}, wanted {wanted}")
      else if e.construct != row.construct then
        pure (.error s!"construct: observed {observed}, wanted {wanted}")
      else if e.file != row.file || e.line != row.line || e.col != row.col then
        pure (.error s!"position: observed {observed}, wanted {wanted}")
      else pure (.ok ())

private def runDirectives (t0 : Tally) : IO (Except UInt32 Tally) := do
  let posR ← readFileOr "tests/frontend/directive/positive.c.i"
  let provR ← readFileOr "tests/frontend/directive/provenance.c.i"
  let noFileR ← readFileOr "tests/frontend/directive/provenance-no-file.c.i"
  let manR ← readFileOr directiveManifestPath
  match posR, provR, noFileR, manR with
  | .ok posSrc, .ok provSrc, .ok noFileSrc, .ok text =>
    let mut t := t0
    t ← pureRow t "directive-positive" (directivePositiveRow posSrc)
    t ← pureRow t "directive-provenance"
      (directiveProvenanceRow provSrc "directive/provenance.c"
        "directive/moved.c" 51)
    t ← pureRow t "directive-provenance-no-file"
      (directiveProvenanceRow noFileSrc
        "directive/provenance-no-file.c" "directive/base.c" 8)
    let data := (text.splitOn "\n").drop 1 |>.filter (fun l => !l.isEmpty)
    if data.isEmpty then
      t ← failRow t "directive manifest"
        "no rows in tests/frontend/directive/refusals.tsv"
    else
      for line in data do
        match parseDirectiveRefusalRow line with
        | .error e => t ← failRow t "directive manifest" e
        | .ok row =>
          t ← pureRow t ("directive-refuse-" ++ row.row)
            (← checkDirectiveRefusal row)
    pure (.ok t)
  | .error e, _, _, _ => IO.eprintln s!"setup: {e}"; pure (.error 2)
  | _, .error e, _, _ => IO.eprintln s!"setup: {e}"; pure (.error 2)
  | _, _, .error e, _ => IO.eprintln s!"setup: {e}"; pure (.error 2)
  | _, _, _, .error e => IO.eprintln s!"setup: {e}"; pure (.error 2)

/-! ## subset rows

The subset fixtures exercise the admitted forms and the typing-enforced
refusals the adapter's source subset promises. Each row is named in
`subset/manifest.tsv`: an `admit` row must parse, translate to its expected
program and pass the source checker; a `refuse` row must parse and have its
translation refused at the manifest's kind, constructor and position. -/

private structure SubsetRow where
  row : String
  fixture : String
  expect : String
  kind : String
  construct : String
  file : String
  line : Nat
  col : Nat

private def subsetManifestPath : String :=
  "tests/frontend/subset/manifest.tsv"

private def parseSubsetRow (text : String) : Except String SubsetRow :=
  match text.splitOn "\t" with
  | [row, fixture, expect, kind, construct, file, lineNo, colNo] =>
    if expect == "admit" then
      if kind == "-" && construct == "-" && file == "-" &&
          lineNo == "-" && colNo == "-" then
        .ok { row, fixture, expect, kind := "", construct := "",
              file := "", line := 0, col := 0 }
      else
        .error s!"admit row {row} has non-placeholder refusal fields"
    else if expect == "refuse" then
      match lineNo.toNat?, colNo.toNat? with
      | some line, some col =>
        if row.isEmpty || fixture.isEmpty || kind.isEmpty ||
            construct.isEmpty || file.isEmpty || line == 0 || col == 0 then
          .error s!"malformed subset row {row}"
        else
          .ok { row, fixture, expect, kind, construct, file, line, col }
      | _, _ => .error s!"malformed position in subset row {row}"
    else
      .error s!"unknown subset expectation {expect} in row {row}"
  | _ => .error s!"malformed subset row: {text}"

/-- The expected program of the admitted subset fixtures, by row name. -/
private def expectedSubsetProgram : String → Option Program
  | "string-arg" =>
    some
      { funcs :=
        [ { name := "log_msg", ret := .void,
            params := [("msg", .ptr .u8)],
            body := .ret none },
          { name := "notify", ret := .void, params := [],
            body := .seq
              (.block (.seq
                (.declArray "@str:2:29" .u8 3
                  (some [.num 104 .int, .num 105 .int, .num 0 .int]))
                (.call "log_msg"
                  [.addrOfIndex (.var "@str:2:29" (.array .u8 3))
                    (.num 0 .int) (.ptr .u8)]
                  none)))
              (.ret none) } ] }
  | "return-call" =>
    some
      { funcs :=
        [ { name := "id", ret := .int, params := [("x", .int)],
            body := .ret (some (.var "x" .int)) },
          { name := "f", ret := .int, params := [("x", .int)],
            body := .block (.seq
              (.decl "@ret:id:2:25" .int (.undef .int))
              (.seq
                (.call "id" [.var "x" .int] (some ("@ret:id:2:25", .int)))
                (.ret (some (.var "@ret:id:2:25" .int))))) } ] }
  | "return-call-extern" =>
    some
      { funcs :=
        [ { name := "check", ret := .u8,
            params := [("p", .ptr .u8), ("lo", .u64), ("count", .u64)],
            body := .block (.seq
              (.decl "@ret:have_sub_uids:1:92" .u8 (.undef .u8))
              (.seq
                (.externCall "have_sub_uids"
                  [.var "p" (.ptr .u8), .var "lo" .u64, .var "count" .u64]
                  (some ("@ret:have_sub_uids:1:92", .u8)))
                (.ret (some (.var "@ret:have_sub_uids:1:92" .u8))))) } ] }
  | "return-call-malloc" =>
    some
      { funcs :=
        [ { name := "alloc", ret := .ptr .u8,
            params := [("n", .u64)],
            body := .block (.seq
              (.decl "@ret:malloc:1:54" (.ptr .void) (.undef (.ptr .void)))
              (.seq
                (.externCall "malloc" [.var "n" .u64]
                  (some ("@ret:malloc:1:54", .ptr .void)))
                (.ret (some (.var "@ret:malloc:1:54" (.ptr .void)))))) } ] }
  | "return-call-void" =>
    some
      { funcs :=
        [ { name := "log_msg", ret := .void, params := [("msg", .ptr .u8)],
            body := .ret none },
          { name := "notify", ret := .void, params := [("msg", .ptr .u8)],
            body := .block (.seq
              (.call "log_msg" [.var "msg" (.ptr .u8)] none)
              (.ret none)) } ] }
  | "return-call-string" =>
    some
      { funcs :=
        [ { name := "log_msg", ret := .void, params := [("msg", .ptr .u8)],
            body := .ret none },
          { name := "notify", ret := .void, params := [],
            body := .block (.seq
              (.declArray "@str:2:36" .u8 3
                (some [.num 104 .int, .num 105 .int, .num 0 .int]))
              (.seq
                (.call "log_msg"
                  [.addrOfIndex (.var "@str:2:36" (.array .u8 3))
                    (.num 0 .int) (.ptr .u8)]
                  none)
                (.ret none))) } ] }
  | "postincr-assign" =>
    some
      { funcs :=
        [ { name := "f", ret := .void, params := [],
            body :=
              .seq
                (.seq (.decl "x" .int (.undef .int))
                  (.seq (.decl "y" .int (.undef .int))
                    (.block (.seq
                      (.decl "@post:1:35" .int (.var "y" .int))
                      (.seq
                        (.assign (.var "y" .int)
                          (.arith .add (.var "y" .int) (.num 1 .int) .int))
                        (.assign (.var "x" .int)
                          (.var "@post:1:35" .int)))))))
                (.ret none) } ] }
  | "postincr-decl" =>
    some
      { funcs :=
        [ { name := "f", ret := .void, params := [],
            body :=
              .seq
                (.seq (.decl "y" .int (.undef .int))
                  (.seq
                    (.seq
                      (.decl "@post:1:32" .int (.var "y" .int))
                      (.assign (.var "y" .int)
                        (.arith .add (.var "y" .int) (.num 1 .int) .int)))
                    (.decl "x" .int (.var "@post:1:32" .int))))
                (.ret none) } ] }
  | "postincr-if" =>
    some
      { funcs :=
        [ { name := "f", ret := .void, params := [("n", .int)],
            body :=
              .seq
                (.seq (.decl "i" .int (.undef .int))
                  (.block (.seq
                    (.decl "@post:1:29" .int (.var "i" .int))
                    (.seq
                      (.assign (.var "i" .int)
                        (.arith .add (.var "i" .int) (.num 1 .int) .int))
                      (.ite
                        (.cmp .lt (.var "@post:1:29" .int) (.var "n" .int))
                        (.assign (.var "i" .int) (.num 0 .int))
                        .skip)))))
                (.ret none) } ] }
  | "postincr-index" =>
    some
      { funcs :=
        [ { name := "f", ret := .void, params := [],
            body :=
              .seq
                (.seq (.declArray "a" .u8 2 none)
                  (.seq (.decl "i" .int (.undef .int))
                    (.seq (.decl "v" .int (.undef .int))
                      (.block (.seq
                        (.decl "@post:1:53" .int (.var "i" .int))
                        (.seq
                          (.assign (.var "i" .int)
                            (.arith .add (.var "i" .int) (.num 1 .int) .int))
                          (.assign
                            (.index (.var "a" (.array .u8 2))
                              (.var "@post:1:53" .int) .u8)
                            (.var "v" .int))))))))
                (.ret none) } ] }
  | "postincr-return" =>
    some
      { funcs :=
        [ { name := "f", ret := .int, params := [],
            body :=
              .seq (.decl "y" .int (.undef .int))
                (.block (.seq
                  (.decl "@post:1:30" .int (.var "y" .int))
                  (.seq
                    (.assign (.var "y" .int)
                      (.arith .add (.var "y" .int) (.num 1 .int) .int))
                    (.ret (some (.var "@post:1:30" .int)))))) } ] }
  | "postincr-pointer" =>
    some
      { funcs :=
        [ { name := "f", ret := .ptr .u8, params := [("p", .ptr .u8)],
            body :=
              .block (.seq
                (.decl "@post:1:46" (.ptr .u8) (.var "p" (.ptr .u8)))
                (.seq
                  (.assign (.var "p" (.ptr .u8))
                    (.addrOfIndex (.var "p" (.ptr .u8)) (.num 1 .int)
                      (.ptr .u8)))
                  (.ret (some (.var "@post:1:46" (.ptr .u8)))))) } ] }
  | "postincr-field" =>
    some
      { funcs :=
        [ { name := "f", ret := .u64,
            params := [("m", .ptr (.struct "map_range" 24 8))],
            body :=
              .block (.seq
                (.decl "@post:1:55" .u64
                  (.fieldLoad (.var "m" (.ptr (.struct "map_range" 24 8)))
                    "upper" 0 .u64))
                (.seq
                  (.assign
                    (.index
                      (.addrOfField
                        (.var "m" (.ptr (.struct "map_range" 24 8)))
                        "upper" 0 (.ptr .u64))
                      (.num 0 .int) .u64)
                    (.arith .add
                      (.index
                        (.addrOfField
                          (.var "m" (.ptr (.struct "map_range" 24 8)))
                          "upper" 0 (.ptr .u64))
                        (.num 0 .int) .u64)
                      (.num 1 .int) .u64))
                  (.ret (some (.var "@post:1:55" .u64))))) } ] }
  | "null-ptr" =>
    some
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
  | "null-cmp" =>
    some
      { funcs :=
        [ { name := "f", ret := .int, params := [("p", .ptr .u64)],
            body :=
              .seq
                (.decl "a" .int
                  (.un .not (.var "p" (.ptr .u64)) .int))
                (.seq
                  (.decl "b" .int
                    (.un .not (.un .not (.var "p" (.ptr .u64)) .int) .int))
                  (.seq
                    (.decl "c" .int
                      (.un .not (.var "p" (.ptr .u64)) .int))
                    (.ret (some
                      (.arith .add
                        (.arith .add (.var "a" .int) (.var "b" .int) .int)
                        (.var "c" .int) .int))))) } ] }
  | "null-cond" =>
    some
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
  | "null-arg" =>
    some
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
  | "null-return" =>
    some
      { funcs :=
        [ { name := "empty", ret := .ptr .u8, params := [],
            body := .ret (some
              (.cast (.num 0 .int) (.ptr .u8))) } ] }
  | "helper" =>
    some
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
  | _ => none

private def subsetAdmitRow (row : SubsetRow) (src : String) :
    Except String Unit := do
  let tu ←
    match parseUnit row.fixture src with
    | .ok tu => pure tu
    | .error e =>
      throw s!"parse {parseKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
  let p ←
    match translateUnit tu with
    | .ok p => pure p
    | .error e =>
      throw s!"translate {errorKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"
  if !checkProgram p then
    throw "checkProgram is false"
  match expectedSubsetProgram row.row with
  | some expected =>
    if p != expected then
      throw s!"translated program differs from the expected program: {repr p}"
    else pure ()
  | none => throw s!"no expected program defined for subset row {row.row}"

private def subsetRefuseRow (row : SubsetRow) (src : String) :
    Except String Unit := do
  match parseUnit row.fixture src with
  | .error e =>
    throw s!"parse {parseKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
  | .ok tu =>
    match translateUnit tu with
    | .ok _ => throw "snippet translated instead of refusing"
    | .error e =>
      let observed :=
        s!"{errorKindName e.kind} {e.construct} at {e.file}:{e.line}:{e.col}"
      let wanted :=
        s!"{row.kind} {row.construct} at {row.file}:{row.line}:{row.col}"
      if errorKindName e.kind != row.kind then
        throw s!"kind: observed {observed}, wanted {wanted}"
      else if e.construct != row.construct then
        throw s!"construct: observed {observed}, wanted {wanted}"
      else if e.file != row.file || e.line != row.line || e.col != row.col then
        throw s!"position: observed {observed}, wanted {wanted}"
      else if e.detail.isEmpty then
        throw "refusal detail is empty"
      else pure ()

private def checkSubsetRow (row : SubsetRow) : IO (Except String Unit) := do
  let path := "tests/frontend/" ++ row.fixture ++ ".i"
  match (← readFileOr path) with
  | .error e => pure (.error e)
  | .ok src =>
    pure (if row.expect == "admit" then subsetAdmitRow row src
          else subsetRefuseRow row src)

private def runSubset (t0 : Tally) : IO (Except UInt32 Tally) := do
  match (← readFileOr subsetManifestPath) with
  | .error e => IO.eprintln s!"setup: {e}"; pure (.error 2)
  | .ok text =>
    let data := (text.splitOn "\n").drop 1 |>.filter (fun l => !l.isEmpty)
    if data.isEmpty then
      let t ← failRow t0 "subset manifest"
        "no rows in tests/frontend/subset/manifest.tsv"
      pure (.ok t)
    else do
      let mut t := t0
      for line in data do
        match parseSubsetRow line with
        | .error e => t ← failRow t "subset manifest" e
        | .ok row =>
          t ← pureRow t ("subset-" ++ row.row) (← checkSubsetRow row)
      pure (.ok t)

/-! ## structural rows

The structural rows pin the stable named diagnostics of the excluded
structural forms: the exact detail strings for the struct-definition,
anonymous-struct, dot-member and pointer-depth refusals, the preserved
unknown-tag and by-value struct details, the parser's `_Atomic` qualifier and
type refusals, and the `Q_Atomic`/`TSpec_Atomic` translation refusals reached by
injecting the qualifier or specifier into a parsed empty function. -/

private structure StructuralRow where
  row : String
  path : String
  inputPath : String
  /-- `"parse"` for a parser refusal, `"translate"` for a translation refusal. -/
  stage : String
  kind : String
  construct : String
  file : String
  line : Nat
  col : Nat
  /-- The exact translation detail, or `none` to require a non-empty detail. -/
  detail : Option String
  /-- The `_Atomic` form injected into the parsed unit, if any. -/
  inject : String := ""

private def structuralRows : List StructuralRow :=
  [ { row := "struct-definition",
      path := "tests/frontend/refusal/struct-definition.c.i",
      inputPath := "refusal/struct-definition.c", stage := "translate",
      kind := "unsupportedConstruct", construct := "TSpec_struct",
      file := "refusal/struct-definition.c", line := 1, col := 16,
      detail := some "struct definition is outside the admitted source subset" },
    { row := "anonymous-struct",
      path := "tests/frontend/refusal/anonymous-struct.c.i",
      inputPath := "refusal/anonymous-struct.c", stage := "translate",
      kind := "unsupportedConstruct", construct := "TSpec_struct",
      file := "refusal/anonymous-struct.c", line := 1, col := 16,
      detail := some "anonymous struct is outside the admitted source subset" },
    { row := "memberof-statement",
      path := "tests/frontend/refusal/memberof.c.i",
      inputPath := "refusal/memberof.c", stage := "translate",
      kind := "unsupportedConstruct", construct := "CabsEmemberof",
      file := "refusal/memberof.c", line := 1, col := 24,
      detail := some "dot member access is outside the admitted source subset" },
    { row := "memberof-address",
      path := "tests/frontend/structural/dot-member-address.c.i",
      inputPath := "structural/dot-member-address.c", stage := "translate",
      kind := "unsupportedConstruct", construct := "CabsEmemberof",
      file := "structural/dot-member-address.c", line := 1, col := 25,
      detail := some "dot member access is outside the admitted source subset" },
    { row := "memberof-postincr",
      path := "tests/frontend/structural/dot-member-postincr.c.i",
      inputPath := "structural/dot-member-postincr.c", stage := "translate",
      kind := "unsupportedConstruct", construct := "CabsEmemberof",
      file := "structural/dot-member-postincr.c", line := 1, col := 24,
      detail := some "dot member access is outside the admitted source subset" },
    { row := "pointer-depth",
      path := "tests/frontend/refusal/ptr-depth2.c.i",
      inputPath := "refusal/ptr-depth2.c", stage := "translate",
      kind := "unsupportedConstruct", construct := "PDecl",
      file := "refusal/ptr-depth2.c", line := 1, col := 21,
      detail := some "pointer depth two or more" },
    { row := "struct-tag-unknown",
      path := "tests/frontend/refusal/struct-type.c.i",
      inputPath := "refusal/struct-type.c", stage := "translate",
      kind := "unsupportedConstruct", construct := "TSpec_struct",
      file := "refusal/struct-type.c", line := 1, col := 16,
      detail := some "struct tag S is outside the layout registry" },
    { row := "struct-object",
      path := "tests/frontend/structural/struct-object.c.i",
      inputPath := "structural/struct-object.c", stage := "translate",
      kind := "unsupportedConstruct", construct := "Declaration_base",
      file := "structural/struct-object.c", line := 1, col := 27,
      detail := some "a struct-typed object declaration" },
    { row := "atomic-qual-parse",
      path := "tests/parser/refusal/atomic-qual.c.i",
      inputPath := "refusal/atomic-qual.c", stage := "parse",
      kind := "unsupportedConstruct", construct := "Q_Atomic",
      file := "refusal/atomic-qual.c", line := 1, col := 1, detail := none },
    { row := "atomic-type-parse",
      path := "tests/parser/refusal/atomic-type.c.i",
      inputPath := "refusal/atomic-type.c", stage := "parse",
      kind := "unsupportedConstruct", construct := "TSpec_Atomic",
      file := "refusal/atomic-type.c", line := 1, col := 1, detail := none },
    { row := "atomic-qual-translate",
      path := "tests/frontend/structural/atomic-base.c.i",
      inputPath := "structural/atomic-base.c", stage := "translate",
      kind := "unsupportedConstruct", construct := "Q_Atomic",
      file := "structural/atomic-base.c", line := 1, col := 1,
      detail := none, inject := "qual" },
    { row := "atomic-type-translate",
      path := "tests/frontend/structural/atomic-base.c.i",
      inputPath := "structural/atomic-base.c", stage := "translate",
      kind := "unsupportedConstruct", construct := "TSpec_Atomic",
      file := "structural/atomic-base.c", line := 1, col := 1,
      detail := none, inject := "type" } ]

/-- Inject an `_Atomic` qualifier or specifier into the parsed empty function's
declaration specifiers, so the translation refusal path for a directly
constructed Cabs node is exercised. -/
private def injectAtomic (which : String) : translation_unit → translation_unit
  | .TUnit [.EDecl_func (.FunDef loc attrs specs dcl body)] =>
    match which with
    | "qual" =>
      .TUnit [.EDecl_func (.FunDef loc attrs
        { specs with type_qualifiers := specs.type_qualifiers ++ [.Q_Atomic] }
        dcl body)]
    | "type" =>
      let tn : type_name := .Type_name (.Attrs []) [] [] [] none
      .TUnit [.EDecl_func (.FunDef loc attrs
        { specs with type_specifiers :=
            specs.type_specifiers ++ [.TSpec loc (.TSpec_Atomic tn)] }
        dcl body)]
    | _ =>
      .TUnit [.EDecl_func (.FunDef loc attrs specs dcl body)]
  | tu => tu

private def checkStructuralRow (row : StructuralRow) (src : String) :
    Except String Unit :=
  if row.stage == "parse" then
    match parseUnit row.inputPath src with
    | .ok _ => .error "snippet parsed instead of refusing"
    | .error e =>
      let observed :=
        s!"{parseKindName e.kind} {e.construct} at {e.file}:{e.line}:{e.col}"
      let wanted :=
        s!"{row.kind} {row.construct} at {row.file}:{row.line}:{row.col}"
      if parseKindName e.kind != row.kind then
        .error s!"kind: observed {observed}, wanted {wanted}"
      else if e.construct != row.construct then
        .error s!"construct: observed {observed}, wanted {wanted}"
      else if e.file != row.file || e.line != row.line || e.col != row.col then
        .error s!"position: observed {observed}, wanted {wanted}"
      else .ok ()
  else do
    let tu ←
      match parseUnit row.inputPath src with
      | .ok tu => pure tu
      | .error e =>
        throw s!"parse {parseKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
    match translateUnit (injectAtomic row.inject tu) with
    | .ok _ => throw "snippet translated instead of refusing"
    | .error e =>
      let observed :=
        s!"{errorKindName e.kind} {e.construct} at {e.file}:{e.line}:{e.col}"
      let wanted :=
        s!"{row.kind} {row.construct} at {row.file}:{row.line}:{row.col}"
      if errorKindName e.kind != row.kind then
        throw s!"kind: observed {observed}, wanted {wanted}"
      else if e.construct != row.construct then
        throw s!"construct: observed {observed}, wanted {wanted}"
      else if e.file != row.file || e.line != row.line || e.col != row.col then
        throw s!"position: observed {observed}, wanted {wanted}"
      else
        match row.detail with
        | some detail =>
          if e.detail != detail then
            throw s!"detail: observed {repr e.detail}, wanted {repr detail}"
          else pure ()
        | none =>
          if e.detail.isEmpty then
            throw "refusal detail is empty"
          else pure ()

private def runStructural (t0 : Tally) : IO (Except UInt32 Tally) := do
  let mut t := t0
  let mut setupError := false
  for row in structuralRows do
    match (← readFileOr row.path) with
    | .error e => IO.eprintln s!"setup: {e}"; setupError := true
    | .ok src => t ← pureRow t ("structural-" ++ row.row) (checkStructuralRow row src)
  if setupError then pure (.error 2) else pure (.ok t)

end TranslateRun

def main (args : List String) : IO UInt32 := do
  match TranslateRun.parseArgs args with
  | .error msg =>
    IO.eprintln msg
    return 2
  | .ok .help =>
    IO.println TranslateRun.usage
    return 0
  | .ok (.run modes) =>
    let mut t : TranslateRun.Tally := {}
    for mode in modes do
      match mode with
      | .admit =>
        match (← TranslateRun.runAdmit t) with
        | .ok t' => t := t'
        | .error code => return code
      | .unit =>
        match (← TranslateRun.runUnit t) with
        | .ok t' => t := t'
        | .error code => return code
      | .refusals =>
        match (← TranslateRun.runRefusals t) with
        | .ok t' => t := t'
        | .error code => return code
      | .controls =>
        match (← TranslateRun.runControls t) with
        | .ok t' => t := t'
        | .error code => return code
      | .subset =>
        match (← TranslateRun.runSubset t) with
        | .ok t' => t := t'
        | .error code => return code
      | .structural =>
        match (← TranslateRun.runStructural t) with
        | .ok t' => t := t'
        | .error code => return code
      | .docs =>
        match (← TranslateRun.runDocs t) with
        | .ok t' => t := t'
        | .error code => return code
      | .directives =>
        match (← TranslateRun.runDirectives t) with
        | .ok t' => t := t'
        | .error code => return code
    IO.println s!"{t.passed} passed, {t.failed} failed"
    return if t.failed = 0 then 0 else 1
