/-
  Driver for the Cabs-to-source translation.

  usage: TranslateRun.lean [--admit | --unit | --refusals | --help]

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

  With no argument all three groups run. Rows are `PASS <row>` or
  `FAIL <row>: <detail>`; the run ends with `N passed, M failed`. Exit status:
  0 when every row passed, 1 on a row failure, 2 on a usage or setup error.
-/
import Sealean.C.Frontend.Parser
import Sealean.C.Frontend.Translate
import Sealean.C.Source.Program
import CabsDiff

open Sealean.C.Source
open Sealean.C.Frontend.Parser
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

private inductive Request where
  | help
  | run (modes : List Mode)

private def usage : String :=
  "usage: TranslateRun.lean [--admit | --unit | --refusals | --help]"

private def parseArgs : List String → Except String Request
  | [] => .ok (.run [.admit, .unit, .refusals])
  | ["--admit"] => .ok (.run [.admit])
  | ["--unit"] => .ok (.run [.unit])
  | ["--refusals"] => .ok (.run [.refusals])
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
        body := .skip },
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
  | .undef _ => ["undef"]

private def lvalueTags : SLValue → List String
  | .var _ _ => ["var"]
  | .index a i _ => "index" :: exprTags a ++ exprTags i

private def stmtTags : SStmt → List String
  | .skip => ["skip"]
  | .seq a b => "seq" :: stmtTags a ++ stmtTags b
  | .decl _ _ e => "decl" :: exprTags e
  | .declCell _ _ => ["declCell"]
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
    IO.println s!"{t.passed} passed, {t.failed} failed"
    return if t.failed = 0 then 0 else 1
