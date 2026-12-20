/-
  Driver for the newuidmap grammar admission.

  usage: GrammarRun.lean [--admit | --refusals | --exec | --docs | --help]

  `--admit` parses `units/check.c.i` and `units/format.c.i`, translates them and
  compares the whole emitted `Program` with the term the admission states, then
  asserts the functions' signatures, return types and the source checker.
  `--refusals` reads `refusal/manifest.tsv` and requires each snippet to be
  refused with the manifest's kind, constructor and position, and each twin to
  parse, translate, pass the source checker and define its named function; one
  further row fails when the manifest's data-row count changes.
  `--exec` asserts that a varargs argument is passed through at its own type,
  with no declared-parameter conversion.
  `--docs` reads `refusal/manifest.tsv` and `docs/planning/newuidmap-grammar.md`
  and requires the page to state every admitted construct, registry entry,
  signature entry and refusal row; an in-memory control deletes the first
  required token and requires the same check to report exactly that token
  missing.

  With no argument the four groups run. Rows are `PASS <row>` or
  `FAIL <row>: <detail>`; the run ends with `N passed, M failed`. Exit status:
  0 when every row passed, 1 on a row failure, 2 on a usage or setup error.
-/
import Sealean.C.Frontend.Parser
import Sealean.C.Frontend.Translate
import Sealean.C.Source.Exec
import Sealean.C.Source.Program

open Sealean
open Sealean.C.Source
open Sealean.C.Frontend.Parser
open Sealean.C.Frontend.Translate

namespace GrammarRun

/-! ## Command line -/

private inductive Mode where
  | admit
  | refusals
  | exec
  | docs

private inductive Request where
  | help
  | run (modes : List Mode)

private def usage : String :=
  "usage: GrammarRun.lean [--admit | --refusals | --exec | --docs | --help]"

private def parseArgs : List String → Except String Request
  | [] => .ok (.run [.admit, .refusals, .exec, .docs])
  | ["--admit"] => .ok (.run [.admit])
  | ["--refusals"] => .ok (.run [.refusals])
  | ["--exec"] => .ok (.run [.exec])
  | ["--docs"] => .ok (.run [.docs])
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

/-! ## Parsing and translation -/

private def errorKindName : TranslateErrorKind → String
  | .unsupportedConstruct => "unsupportedConstruct"
  | .typeError => "typeError"
  | .malformedUnit => "malformedUnit"

private def parseOr (path src : String) : Except String translation_unit :=
  match parseUnit path src with
  | .ok tu => pure tu
  | .error e =>
    .error s!"parse {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"

private def translateSource (path src : String) : Except String Program := do
  let tu ← parseOr path src
  match translateUnit tu with
  | .ok p => pure p
  | .error e =>
    throw s!"translate {errorKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"

/-! ## admit rows

The two fixtures are the pinned functions' shapes: `verify_range`
(`src/newuidmap.c:31-46`) and the formatting loop of `write_mapping`
(`lib/idmapping.c:197-207`). The expected programs are the terms the admission
states for them, field by field. -/

private def chain : List SStmt → SStmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (chain rest)

private def passwdPtr : STy := .ptr (.struct "passwd" 48 8)
private def mapRangePtr : STy := .ptr (.struct "map_range" 24 8)

/-- The three argument expressions of the pinned `have_sub_uids` call. -/
private def haveSubUidsArgs : List SExpr :=
  [ .fieldLoad (.var "pw" passwdPtr) "pw_name" 0 (.ptr .u8),
    .fieldLoad (.var "range" mapRangePtr) "lower" 8 .u64,
    .fieldLoad (.var "range" mapRangePtr) "count" 16 .u64 ]

/-- The hoisted local of the whole-`if`-condition `have_sub_uids` call. -/
private def checkCondLocal : String := "@have_sub_uids:6:20"

/-- The expected program of `units/check.c.i`. -/
private def expectedCheck : Program where
  funcs :=
    [ { name := "verify_range", ret := .u8,
        params := [("pw", passwdPtr), ("range", mapRangePtr)],
        body := chain
          [ .ite (.cmp .eq
                (.fieldLoad (.var "range" mapRangePtr) "count" 16 .u64)
                (.num 0 .int))
              (.ret (some (.num 0 .int))) .skip,
            .externCall "have_sub_uids" haveSubUidsArgs none,
            .block (.seq
              (.decl checkCondLocal .u8 (.undef .u8))
              (.seq
                (.externCall "have_sub_uids" haveSubUidsArgs
                  (some (checkCondLocal, .u8)))
                (.ite (.var checkCondLocal .u8)
                  (.ret (some (.num 1 .int))) .skip))),
            .ite (.land
                (.cmp .eq
                  (.fieldLoad (.var "range" mapRangePtr) "count" 16 .u64)
                  (.num 1 .int))
                (.cmp .eq
                  (.fieldLoad (.var "pw" passwdPtr) "pw_uid" 16 .u32)
                  (.fieldLoad (.var "range" mapRangePtr) "lower" 8 .u64)))
              (.ret (some (.num 1 .int))) .skip,
            .ret (some (.num 0 .int)) ] } ]

/-- The hoisted byte array of the formatting call's format string. -/
private def formatLocal : String := "@str:6:30"

/-- The format string's bytes and terminating NUL. -/
private def formatBytes : List SExpr :=
  [ .num 37 .int, .num 108 .int, .num 117 .int, .num 32 .int,
    .num 37 .int, .num 108 .int, .num 117 .int, .num 32 .int,
    .num 37 .int, .num 108 .int, .num 117 .int, .num 10 .int,
    .num 0 .int ]

/-- The expected program of `units/format.c.i`. -/
private def expectedFormat : Program where
  funcs :=
    [ { name := "write_mapping", ret := .void,
        params := [("pos", .ptr .u8), ("end", .ptr .u8),
                   ("mappings", mapRangePtr), ("ranges", .u64)],
        body := .seq
          (chain
            [ .decl "idx" .u64 (.undef .u64),
              .decl "mapping" mapRangePtr (.undef mapRangePtr),
              .assign (.var "mapping" mapRangePtr) (.var "mappings" mapRangePtr),
              .seq (.assign (.var "idx" .u64) (.num 0 .int))
                (.loop (.cmp .lt (.var "idx" .u64) (.var "ranges" .u64))
                  (.seq
                    (.block (.seq
                      (.declArray formatLocal .u8 13 (some formatBytes))
                      (.externCall "seprintf"
                        [ .var "pos" (.ptr .u8), .var "end" (.ptr .u8),
                          .addrOfIndex (.var formatLocal (.array .u8 13))
                            (.num 0 .int) (.ptr .u8),
                          .fieldLoad (.var "mapping" mapRangePtr) "upper" 0 .u64,
                          .fieldLoad (.var "mapping" mapRangePtr) "lower" 8 .u64,
                          .fieldLoad (.var "mapping" mapRangePtr) "count" 16 .u64 ]
                        (some ("pos", .ptr .u8)))))
                    (.seq
                      (.assign (.var "idx" .u64)
                        (.arith .add (.var "idx" .u64) (.num 1 .int) .u64))
                      (.assign (.var "mapping" mapRangePtr)
                        (.addrOfIndex (.var "mapping" mapRangePtr)
                          (.num 1 .int) mapRangePtr))))) ])
          (.ret none) } ]

private def admitProgramRow (path src : String) (expected : Program) :
    Except String Unit := do
  let p ← translateSource path src
  if !checkProgram p then
    throw "checkProgram is false"
  if p != expected then
    throw s!"translated program differs from the expected program: {repr p}"

private def admitTypesRow (path src : String)
    (expected : List (String × STy × List (String × STy))) :
    Except String Unit := do
  let p ← translateSource path src
  let got := p.funcs.map (fun f => (f.name, f.ret, f.params))
  if got != expected then
    throw s!"signatures differ: {repr got}"
  if !checkProgram p then
    throw "checkProgram is false"

private def checkSignatures : List (String × STy × List (String × STy)) :=
  [("verify_range", .u8, [("pw", passwdPtr), ("range", mapRangePtr)])]

private def formatSignatures : List (String × STy × List (String × STy)) :=
  [("write_mapping", .void,
    [("pos", .ptr .u8), ("end", .ptr .u8),
     ("mappings", mapRangePtr), ("ranges", .u64)])]

private def unitPath (name : String) : String :=
  "tests/newuidmap/grammar/units/" ++ name

private def unitLoc (name : String) : String := "units/" ++ name

private def runAdmit (t0 : Tally) : IO (Except UInt32 Tally) := do
  let checkR ← readFileOr (unitPath "check.c.i")
  let formatR ← readFileOr (unitPath "format.c.i")
  match checkR, formatR with
  | .ok checkSrc, .ok formatSrc =>
    let mut t := t0
    t ← pureRow t "admit-check-program"
      (admitProgramRow (unitLoc "check.c") checkSrc expectedCheck)
    t ← pureRow t "admit-check-types"
      (admitTypesRow (unitLoc "check.c") checkSrc checkSignatures)
    t ← pureRow t "admit-format-program"
      (admitProgramRow (unitLoc "format.c") formatSrc expectedFormat)
    t ← pureRow t "admit-format-types"
      (admitTypesRow (unitLoc "format.c") formatSrc formatSignatures)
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
  "tests/newuidmap/grammar/refusal/manifest.tsv"

private def parseRefusalRow (text : String) : Except String RefusalRow :=
  match text.splitOn "\t" with
  | [row, kind, construct, file, lineNo, colNo, twin, twinTag] =>
    match lineNo.toNat?, colNo.toNat? with
    | some line, some col =>
      .ok { row, kind, construct, file, line, col, twin, twinTag }
    | _, _ => .error s!"malformed position in row {row}"
  | _ => .error s!"malformed manifest row: {text}"

private def checkTwin (row : RefusalRow) : IO (Except String Unit) := do
  let path := "tests/newuidmap/grammar/refusal/twin/" ++ row.twin ++ ".c.i"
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
  let snippet := "tests/newuidmap/grammar/" ++ row.file ++ ".i"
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

/-- The manifest's data rows, in order. -/
private def manifestData (text : String) : List String :=
  ((text.splitOn "\n").drop 1).filter (fun l => !l.isEmpty)

private def expectedRefusalRows : Nat := 13

private def runRefusals (t0 : Tally) : IO (Except UInt32 Tally) := do
  match (← readFileOr refusalManifestPath) with
  | .error e => IO.eprintln s!"setup: {e}"; pure (.error 2)
  | .ok text =>
    let data := manifestData text
    let mut t := t0
    if data.length != expectedRefusalRows then
      t ← failRow t "manifest-count"
        s!"manifest has {data.length} data rows, expected {expectedRefusalRows}"
    else
      t ← passRow t "manifest-count"
    for line in data do
      match parseRefusalRow line with
      | .error e => t ← failRow t "manifest" e
      | .ok row => t ← pureRow t ("refuse " ++ row.row) (← checkRefusal row)
    pure (.ok t)

/-! ## exec row

A varargs argument is evaluated and passed through unchanged: a `.size`
conversion would fabricate a `u64` cast the signature never declares. -/

private def varargsEvalRow : Except String Unit := do
  let env : Env := fun _ => none
  match evalLibArgs env Mem.empty [.num 5 .int] [.varargs] with
  | .ok [.int 5] => pure ()
  | other => throw s!"evalLibArgs [5:int] [.varargs] = {repr other}"
  match evalLibArgs env Mem.empty [.num 5 .u8] [.varargs] with
  | .ok [.int 5] => pure ()
  | other => throw s!"evalLibArgs [5:u8] [.varargs] = {repr other}"
  let penv : Env := fun x => if x = "p" then some (.ptr 1 0) else none
  match evalLibArgs penv Mem.empty [.var "p" (.ptr .u8)] [.varargs] with
  | .ok [.ptr 1 0] => pure ()
  | other => throw s!"evalLibArgs [p:ptr u8] [.varargs] = {repr other}"
  match evalLibArgs env Mem.empty
      [.num 1 .int, .num 2 .int, .num 3 .int] [.varargs] with
  | .ok [.int 1, .int 2, .int 3] => pure ()
  | other => throw s!"evalLibArgs [1,2,3:int] [.varargs] = {repr other}"

private def runExec (t0 : Tally) : IO (Except UInt32 Tally) := do
  let t ← pureRow t0 "varargs-eval" varargsEvalRow
  pure (.ok t)

/-! ## docs rows

The page is the reader-facing record of the admitted slice. This row reads it
and the manifest together: every admitted construct, registry entry, signature
entry and refusal row must occur literally in it. The control deletes the first
required token's occurrences in memory and runs the same check, so a page
truncated back to a partial table is not accepted merely because the checker's
token list moved with it. -/

private def docsPagePath : String := "docs/planning/newuidmap-grammar.md"

/-- The admitted constructs the page's admission section carries. -/
private def admittedConstructs : List String :=
  ["_Bool", "CabsEmemberofptr", "CabsEmemberof", "CabsEstring", "fieldLoad",
   "LibParam.varargs", "externCall", "CabsEcomma", "CabsSfor", "CabsEcall",
   "CabsAddress", "TSpec_unsigned", "TSpec_struct"]

/-- The layout-registry entries the page's registry section carries. -/
private def registryTokens : List String :=
  ["struct passwd", "struct map_range", "pw_name", "pw_uid", "map_range",
   "48", "24"]

/-- The library-signature entries the page's signature section carries. -/
private def signatureTokens : List String :=
  ["libSig", "have_sub_uids", "seprintf", "objPtr", "size", "varargs"]

private def dedup (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

private def manifestRowNames (text : String) : List String :=
  (manifestData text).filterMap fun line =>
    match line.splitOn "\t" with
    | row :: _ => some row
    | _ => none

private def manifestConstructs (text : String) : List String :=
  (manifestData text).filterMap fun line =>
    match line.splitOn "\t" with
    | _ :: _ :: construct :: _ => some construct
    | _ => none

private def requiredDocsTokens (manifest : String) : List String :=
  dedup (manifestRowNames manifest ++ admittedConstructs ++ registryTokens ++
    signatureTokens ++ manifestConstructs manifest)

private def missingTokens (page : String) (tokens : List String) : List String :=
  tokens.filter fun t => !page.contains t

private def joinWith (sep : String) : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ sep ++ joinWith sep rest

/-- `s` with every occurrence of `sub` deleted. -/
private def removeSubstring (s sub : String) : String :=
  match s.splitOn sub with
  | [] => s
  | first :: rest => first ++ joinWith "" rest

private def docsPageRow (tokens : List String) (page : String) :
    Except String Unit := do
  let missing := missingTokens page tokens
  if !missing.isEmpty then
    throw s!"page lacks {missing.length} required tokens: {repr missing}"
  let first ←
    match tokens with
    | [] => throw "no required tokens"
    | t :: _ => pure t
  let mutated := removeSubstring page first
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
      let tokens := requiredDocsTokens manifest
      let mut t := t0
      t ← pureRow t "grammar-page-tokens" (docsPageRow tokens page)
      let first ←
        match tokens with
        | [] => pure ""
        | tok :: _ => pure tok
      t ← pureRow t "grammar-page-control"
        (if first.isEmpty then .error "no required tokens"
         else if removeSubstring page first == page then
           .error s!"control: {repr first} does not occur in the page"
         else if missingTokens (removeSubstring page first) tokens != [first] then
           .error s!"control: deleting {repr first} made the check report {repr (missingTokens (removeSubstring page first) tokens)}"
         else .ok ())
      pure (.ok t)

end GrammarRun

def main (args : List String) : IO UInt32 := do
  match GrammarRun.parseArgs args with
  | .error msg =>
    IO.eprintln msg
    return 2
  | .ok .help =>
    IO.println GrammarRun.usage
    return 0
  | .ok (.run modes) =>
    let mut t : GrammarRun.Tally := {}
    for mode in modes do
      match mode with
      | .admit =>
        match (← GrammarRun.runAdmit t) with
        | .ok t' => t := t'
        | .error code => return code
      | .refusals =>
        match (← GrammarRun.runRefusals t) with
        | .ok t' => t := t'
        | .error code => return code
      | .exec =>
        match (← GrammarRun.runExec t) with
        | .ok t' => t := t'
        | .error code => return code
      | .docs =>
        match (← GrammarRun.runDocs t) with
        | .ok t' => t := t'
        | .error code => return code
    IO.println s!"{t.passed} passed, {t.failed} failed"
    return if t.failed = 0 then 0 else 1
