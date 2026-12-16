/-
  Differential driver for the Lean C frontend.

  usage: CabsRun.lean <jobs.tsv> [--negative] [--refusals DIR] [--focused DIR]

  A jobs file has one tab-separated line per unit:
  `unit <inputPath> <preprocessedFile> <fixtureFile>`. Each job parses the
  preprocessed text, decodes the oracle fixture with the vendored
  `CabsImport.parseJson`, compares the two translation units structurally
  (locations ignored) and prints the pinned rows:

    unit <name> decls=<n> constructs=<n> origin_unit=<n> origin_prelude=<n> status=pass
    construct <tag> fixture=<n> parser=<n> status=pass
    position <unit> <index> file=<f> line=<n> lexingLine=<n> status=pass

  `constructs` is the sum of the non-location constructor-tag histogram.
  `--focused DIR` parses each `<stem>.c.i` and compares it against the expected
  term carried here. `--refusals DIR` reads `<DIR>/manifest.tsv` and requires
  each snippet to be refused with its manifest kind/construct at
  `refusal/<row>.c:1`, and each twin to parse with its `twin_tag` present.
  `--negative` additionally perturbs a decoded unit and requires the comparator
  to report a mismatch (`PASS negative-comparator`).

  Rows are stdout; failures are `FAIL <row>: <detail>` on stderr. Exit status:
  0 when every selected row passed, 1 on a row failure, 2 on a usage error.
-/
import Sealean.C.Frontend.Parser
import CabsDiff

open Sealean.C.Frontend
open CabsDiff

namespace CabsRun

/-! ## Job and option shapes -/

structure Job where
  unit : String
  inputPath : String
  src : String
  fixture : String
  deriving Inhabited

structure Opts where
  jobs : Option String := none
  negative : Bool := false
  refusals : Option String := none
  focused : Option String := none

private def parseJobLine (line : String) : Option Job :=
  match line.splitOn "\t" with
  | [unit, inputPath, src, fixture] => some { unit, inputPath, src, fixture }
  | _ => none

private def parseArgsWithJobs (args : List String) : Except String Opts :=
  let rec go : List String → Opts → Except String Opts
    | [], o => .ok o
    | a :: rest, o =>
      if a.startsWith "--" then
        match a with
        | "--negative" => go rest { o with negative := true }
        | "--refusals" =>
          match rest with
          | dir :: rest' => go rest' { o with refusals := some dir }
          | [] => .error "missing value for --refusals"
        | "--focused" =>
          match rest with
          | dir :: rest' => go rest' { o with focused := some dir }
          | [] => .error "missing value for --focused"
        | _ => .error s!"unknown option: {a}"
      else
        match o.jobs with
        | none => go rest { o with jobs := some a }
        | some _ => .error "more than one jobs file"
  go args {}

/-! ## Small AST and position helpers -/

private def decls : translation_unit → List external_declaration
  | .TUnit ds => ds

private def isDigest (s : String) : Bool :=
  s.length == 32 && s.toList.all (fun c =>
    c.isDigit || (0x61 ≤ c.toNat && c.toNat ≤ 0x66))

private def stripDot (s : String) : String :=
  if s.startsWith "./" then (s.drop 2).toString else s

private def beginPos : CerbLocation.Loc → Option CerbLocation.Pos
  | .point p => some p
  | .region b _ _ => some b
  | .regions ((b, _) :: _) _ => some b
  | .unknown => none
  | .other _ => none
  | .regions [] _ => none

private def declBegin : external_declaration → Option CerbLocation.Pos
  | .EDecl_func (.FunDef l _ _ _ _) => beginPos l
  | .EDecl_decl (.Declaration_base _ _ (i :: _)) =>
    match i with
    | .InitDecl l _ _ => beginPos l
  | _ => none

private def isUnitDecl (inputPath : String) (d : external_declaration) : Bool :=
  match declBegin d with
  | some p => stripDot p.file == stripDot inputPath
  | none => false

private def splitCounts (inputPath : String) (ds : List external_declaration) :
    Nat × Nat :=
  ds.foldl (fun (u, p) d => if isUnitDecl inputPath d then (u + 1, p) else (u, p + 1))
    (0, 0)

private def strLe (a b : String) : Bool :=
  match compare a b with
  | .gt => false
  | _ => true

private def kindName : Lexer.ParseErrorKind → String
  | .lexical => "lexical"
  | .unsupportedConstruct => "unsupportedConstruct"

/-! ## Expected focused terms

Locations are not compared, so every expected term carries `Loc.unknown`; the
first parsed node's `file`/`line` is checked separately. -/

private def loc : CerbLocation.Loc := .unknown

private def iid (n : String) : identifier := .Identifier loc n

private def attrs0 : attributes := .Attrs []

private def tspec (s : cabs_type_specifier_) : cabs_type_specifier := .TSpec loc s

private def expr (e : cabs_expression_) : cabs_expression := .CabsExpression loc e

private def stmt (s : cabs_statement_) : cabs_statement := .CabsStatement loc attrs0 s

private def specs (tss : List cabs_type_specifier) : specifiers where
  storage_classes := []
  type_specifiers := tss
  type_qualifiers := []
  function_specifiers := []
  alignment_specifiers := []
  specifier_attributes := attrs0

private def intConst (s : String) : cabs_expression :=
  expr (.CabsEconst (.CabsInteger_const (s, none)))

private def identE (n : String) : cabs_expression := expr (.CabsEident (iid n))

private def voidParams : parameter_type_list :=
  .Params [.PDeclaration_abs_decl attrs0 (specs [tspec .TSpec_void]) none] false attrs0

private def funDecl (n : String) : declarator :=
  .Declarator none (.DDecl_function (.DDecl_identifier attrs0 (iid n)) voidParams)

private def voidFunBody (body : cabs_statement) : translation_unit :=
  .TUnit [.EDecl_func (.FunDef loc attrs0 (specs [tspec .TSpec_void])
    (funDecl "f") body)]

private def expectedContinue : translation_unit :=
  voidFunBody (stmt (.CabsSblock
    [stmt (.CabsSwhile (intConst "1") (stmt .CabsScontinue))]))

private def expectedPredecr : translation_unit :=
  voidFunBody (stmt (.CabsSblock
    [ stmt (.CabsSdecl (.Declaration_base attrs0 (specs [tspec .TSpec_int])
        [.InitDecl loc (.Declarator none (.DDecl_identifier attrs0 (iid "x")))
          (some (.Init_expr (intConst "0")))]))
    , stmt (.CabsSexpr (expr (.CabsEpredecr (identE "x")))) ]))

private def expectedAlignas : translation_unit :=
  .TUnit [.EDecl_decl (.Declaration_base attrs0
    { storage_classes := []
      type_specifiers := [tspec .TSpec_int]
      type_qualifiers := []
      function_specifiers := []
      alignment_specifiers := [.AS_type (.Type_name attrs0 [tspec .TSpec_int] [] [] none)]
      specifier_attributes := attrs0 }
    [.InitDecl loc (.Declarator none (.DDecl_identifier attrs0 (iid "x"))) none])]

private def expectedForDecl : translation_unit :=
  voidFunBody (stmt (.CabsSblock
    [ stmt (.CabsSfor
        (some (.FC_decl loc (.Declaration_base attrs0 (specs [tspec .TSpec_int])
          [.InitDecl loc (.Declarator none (.DDecl_identifier attrs0 (iid "i")))
            (some (.Init_expr (intConst "0")))])))
        (some (expr (.CabsEbinary .CabsLt (identE "i") (intConst "3"))))
        (some (expr (.CabsEpostincr (identE "i"))))
        (stmt .CabsSnull)) ]))

private def specsWithStorage (sc : storage_class_specifier)
    (ts : cabs_type_specifier_) : specifiers where
  storage_classes := [sc]
  type_specifiers := [tspec ts]
  type_qualifiers := []
  function_specifiers := []
  alignment_specifiers := []
  specifier_attributes := attrs0

private def expectedRegister : translation_unit :=
  voidFunBody (stmt (.CabsSblock
    [ stmt (.CabsSdecl (.Declaration_base attrs0
        (specsWithStorage .SC_register .TSpec_int)
        [.InitDecl loc (.Declarator none (.DDecl_identifier attrs0 (iid "x"))) none])) ]))

private def expectedAuto : translation_unit :=
  voidFunBody (stmt (.CabsSblock
    [ stmt (.CabsSdecl (.Declaration_base attrs0
        (specsWithStorage .SC_auto .TSpec_int)
        [.InitDecl loc (.Declarator none (.DDecl_identifier attrs0 (iid "y"))) none])) ]))

private def expectedThreadLocal : translation_unit :=
  .TUnit [.EDecl_decl (.Declaration_base attrs0
    (specsWithStorage .SC_Thread_local .TSpec_int)
    [.InitDecl loc (.Declarator none (.DDecl_identifier attrs0 (iid "z"))) none])]

private def specsInlineVoid : specifiers where
  storage_classes := []
  type_specifiers := [tspec .TSpec_void]
  type_qualifiers := []
  function_specifiers := [.FS_inline]
  alignment_specifiers := []
  specifier_attributes := attrs0

private def expectedInline : translation_unit :=
  .TUnit [.EDecl_func (.FunDef loc attrs0 specsInlineVoid
    (funDecl "f") (stmt (.CabsSblock [])))]

private def expectedFor (stem : String) : Option translation_unit :=
  match stem with
  | "continue" => some expectedContinue
  | "predecr" => some expectedPredecr
  | "alignas-type" => some expectedAlignas
  | "for-decl" => some expectedForDecl
  | "register" => some expectedRegister
  | "auto" => some expectedAuto
  | "thread-local" => some expectedThreadLocal
  | "inline" => some expectedInline
  | _ => none

/-! ## Row helpers -/

private def emitConstructs (_unitName : String) (expected observed : List (String × Nat))
    (failed : IO.Ref Bool) : IO Unit := do
  for tag in sortedUnion (tagKeys expected) (tagKeys observed) do
    let ne := lookupCount tag expected
    let no := lookupCount tag observed
    if ne == no then
      IO.println s!"construct {tag} fixture={ne} parser={no} status=pass"
    else
      IO.eprintln s!"FAIL construct {tag}: fixture={ne} parser={no}"
      failed.set true

private def failRow (name detail : String) (failed : IO.Ref Bool) : IO Unit := do
  IO.eprintln s!"FAIL {name}: {detail}"
  failed.set true

private def listHas (t : String) (xs : List String) : Bool := xs.any (fun x => x == t)

private def admittedSetViolations (admitted focusedSet families : List String)
    (fixtureTags focusedSeen : List String) : List String :=
  let observed := sortedUnion fixtureTags focusedSeen
  let unadmitted := observed.filter (fun t => !listHas t admitted)
  let unexercised := focusedSet.filter (fun t => !listHas t focusedSeen)
  let unbacked := admitted.filter (fun t => !listHas t observed && !listHas t families)
  unadmitted.map (fun t => s!"observed tag {t} is not admitted")
    ++ unexercised.map (fun t => s!"focused tag {t} has no focused row")
    ++ unbacked.map (fun t => s!"admitted tag {t} is neither observed, focused, nor family-exempt")

/-! ## Differential jobs -/

private def processJob (job : Job) (failed : IO.Ref Bool)
    (parsed : IO.Ref (List translation_unit))
    (fixtureTags : IO.Ref (List String)) : IO Unit := do
  let src ← IO.FS.readFile job.src
  match Parser.parseUnit job.inputPath src with
  | .error e =>
    IO.println s!"unit {job.unit} status=refused error={e.construct} file={e.file} line={e.line}"
    failed.set true
  | .ok ptu =>
    parsed.modify (fun xs => ptu :: xs)
    let fixtureText ← IO.FS.readFile job.fixture
    match CabsImport.parseJson fixtureText with
    | .error e => failRow s!"unit {job.unit}" s!"decode {e}" failed
    | .ok (digest, ftu) => do
      unless isDigest digest do
        failRow s!"unit {job.unit}" s!"digest is not 32 lowercase hex: {digest}" failed
      match compareTranslationUnit ftu ptu with
      | .error detail => failRow s!"unit {job.unit}" detail failed
      | .ok () => do
        let fds := decls ftu
        let pds := decls ptu
        let fsplit := splitCounts job.inputPath fds
        let psplit := splitCounts job.inputPath pds
        if fsplit != psplit then
          failRow s!"unit {job.unit}"
            s!"origin split differs: fixture u={fsplit.1} p={fsplit.2}, parser u={psplit.1} p={psplit.2}"
            failed
        else do
          let fc := tagCounts ftu
          let pc := tagCounts ptu
          fixtureTags.modify (fun xs => sortedUnion xs (tagKeys fc))
          IO.println s!"unit {job.unit} decls={fds.length} constructs={totalCount pc} \
            origin_unit={fsplit.1} origin_prelude={fsplit.2} status=pass"
          emitConstructs s!"unit {job.unit}" fc pc failed
          let mut i := 0
          for fd in fds do
            if isUnitDecl job.inputPath fd then
              match declBegin fd, (pds[i]?).bind declBegin with
              | some fp, some pp =>
                if stripDot fp.file != stripDot pp.file
                    || fp.line != pp.line || fp.lexingLine != pp.lexingLine then
                  failRow s!"position {job.unit} {i}"
                    s!"fixture {fp.file}:{fp.line}/{fp.lexingLine} parser {pp.file}:{pp.line}/{pp.lexingLine}"
                    failed
                else
                  IO.println s!"position {job.unit} {i} file={stripDot fp.file} \
                    line={fp.line} lexingLine={fp.lexingLine} status=pass"
              | _, _ => failRow s!"position {job.unit} {i}" "no begin position" failed
            i := i + 1

private def processJobs (path : String) (failed : IO.Ref Bool)
    (parsed : IO.Ref (List translation_unit))
    (fixtureTags : IO.Ref (List String)) : IO Unit := do
  let text ← IO.FS.readFile path
  let mut seen := false
  for line in text.splitOn "\n" do
    let line := (line.trimAscii).toString
    unless line.isEmpty do
      seen := true
      match parseJobLine line with
      | some job => processJob job failed parsed fixtureTags
      | none => failRow "jobs" s!"malformed line: {line}" failed
  unless seen do
    failRow "jobs" s!"no jobs in {path}" failed

private def runNegative (parsed : IO.Ref (List translation_unit))
    (failed : IO.Ref Bool) : IO Unit := do
  let units ← parsed.get
  if units.isEmpty then
    failRow "negative-comparator" "no parsed unit to perturb" failed
  else
    let mut ok := true
    for tu in units do
      match perturb tu with
      | none => ok := false
      | some ptu =>
        match compareTranslationUnit ptu tu with
        | .error _ => pure ()
        | .ok () => ok := false
    if ok then
      IO.println "PASS negative-comparator"
    else
      failRow "negative-comparator" "the comparator accepted a perturbed unit" failed

/-! ## Focused rows -/

private def processFocusedFile (_dir stem path : String) (failed : IO.Ref Bool)
    (focusedSeen : IO.Ref (List String)) : IO Unit := do
  let text ← IO.FS.readFile path
  match expectedFor stem with
  | none => failRow s!"unit focused-{stem}" "no expected term for this focused snippet" failed
  | some expected =>
    match Parser.parseUnit path text with
    | .error e =>
      failRow s!"unit focused-{stem}"
        s!"refused {e.construct} at {e.file}:{e.line}" failed
    | .ok ptu =>
      match compareTranslationUnit expected ptu with
      | .error detail => failRow s!"unit focused-{stem}" detail failed
      | .ok () =>
        let pds := decls ptu
        let wantFile := s!"focused/{stem}.c"
        match pds.head? with
        | none => failRow s!"unit focused-{stem}" "empty translation unit" failed
        | some d =>
          match declBegin d with
          | none => failRow s!"unit focused-{stem}" "no begin position on the first declaration" failed
          | some p =>
            if stripDot p.file != wantFile || p.line != 1 then
              failRow s!"unit focused-{stem}"
                s!"first declaration at {p.file}:{p.line}, expected {wantFile}:1" failed
            else do
              let ec := tagCounts expected
              let pc := tagCounts ptu
              focusedSeen.modify (fun xs =>
                sortedUnion (sortedUnion xs (tagKeys ec)) (tagKeys pc))
              IO.println s!"unit focused-{stem} decls={pds.length} constructs={totalCount pc} \
                origin_unit={pds.length} origin_prelude=0 status=pass"
              emitConstructs s!"unit focused-{stem}" ec pc failed

private def processFocused (dir : String) (failed : IO.Ref Bool)
    (focusedSeen : IO.Ref (List String)) : IO Unit := do
  let entries ← System.FilePath.readDir dir
  let names := (entries.toList.map (fun e => e.fileName))
    |>.filter (fun n => n.endsWith ".c.i")
    |>.mergeSort strLe
  if names.isEmpty then
    failRow "focused" s!"no .c.i snippets in {dir}" failed
  for name in names do
    let stem := (name.take (name.length - 4)).toString
    processFocusedFile dir stem (dir ++ "/" ++ name) failed focusedSeen

/-! ## Refusal rows -/

private def kindMatches (want : String) (k : Lexer.ParseErrorKind) : Bool :=
  match want with
  | "lexer" => k == .lexical
  | "parser" => k == .unsupportedConstruct
  | _ => false

private def processRefusals (dir : String) (failed : IO.Ref Bool) : IO Unit := do
  let text ← IO.FS.readFile (dir ++ "/manifest.tsv")
  let mut rows := 0
  for line in text.splitOn "\n" do
    let line := (line.trimAscii).toString
    if line.isEmpty || line.startsWith "#" || line.startsWith s!"row\t" then
      pure ()
    else
      match line.splitOn "\t" with
      | [row, snippet, kind, construct, twin, twinTag] => do
        rows := rows + 1
        let path := dir ++ "/" ++ snippet
        let stext ← IO.FS.readFile path
        match Parser.parseUnit path stext with
        | .ok _ =>
          failRow s!"refuse {construct}" s!"{row}: snippet parsed instead of refusing" failed
        | .error e =>
          let wantFile := s!"refusal/{row}.c"
          if !kindMatches kind e.kind || e.construct != construct
              || stripDot e.file != wantFile || e.line != 1 then
            failRow s!"refuse {construct}"
              s!"{row}: kind={kindName e.kind} construct={e.construct} file={e.file} line={e.line} (wanted {kind} {construct} {wantFile}:1)"
              failed
          else do
            let tpath := dir ++ "/" ++ twin
            let ttext ← IO.FS.readFile tpath
            match Parser.parseUnit tpath ttext with
            | .error te =>
              failRow s!"refuse-{row}"
                s!"twin refused {te.construct} at {te.file}:{te.line}" failed
            | .ok ttu =>
              if (tagCounts ttu).any (fun p => p.1 == twinTag) then
                IO.println s!"refuse {construct} file={e.file} line={e.line} status=pass"
              else
                failRow s!"refuse-{row}" s!"twin AST lacks {twinTag}" failed
      | _ => failRow "refuse-manifest" s!"malformed row: {line}" failed
  if rows == 0 then
    failRow "refuse-manifest" s!"no rows in {dir}/manifest.tsv" failed

/-! ## Entry point -/

def runMain (args : List String) : IO UInt32 := do
  match parseArgsWithJobs args with
  | .error e =>
    IO.eprintln "usage: CabsRun.lean <jobs.tsv> [--negative] [--refusals DIR] [--focused DIR]"
    IO.eprintln e
    return 2
  | .ok o => do
    let failed ← IO.mkRef false
    let parsed ← IO.mkRef ([] : List translation_unit)
    let fixtureTags ← IO.mkRef ([] : List String)
    let focusedSeen ← IO.mkRef ([] : List String)
    match o.jobs with
    | some jobs => processJobs jobs failed parsed fixtureTags
    | none => pure ()
    match o.focused with
    | some dir => processFocused dir failed focusedSeen
    | none => pure ()
    match o.refusals with
    | some dir => processRefusals dir failed
    | none => pure ()
    if o.negative && o.jobs.isSome then
      runNegative parsed failed
    if o.jobs.isSome || o.focused.isSome then
      let fts ← fixtureTags.get
      let fos ← focusedSeen.get
      let real := admittedSetViolations admittedTags focusedTags enumFamilyTags fts fos
      let control := admittedSetViolations
        ("__admitted_probe__" :: admittedTags)
        ("__focused_probe__" :: focusedTags) enumFamilyTags
        ["__unadmitted_probe__"] []
      let controlOk :=
        control.contains "observed tag __unadmitted_probe__ is not admitted" &&
        control.contains "focused tag __focused_probe__ has no focused row" &&
        control.contains "admitted tag __admitted_probe__ is neither observed, focused, nor family-exempt"
      if real.isEmpty && controlOk then
        IO.println "PASS admitted-set"
      else do
        for v in real do failRow "admitted-set" v failed
        unless controlOk do
          failRow "admitted-set" "the synthetic control did not report all three violation classes" failed
    let bad ← failed.get
    return if bad then 1 else 0

end CabsRun

def main (args : List String) : IO UInt32 :=
  CabsRun.runMain args
