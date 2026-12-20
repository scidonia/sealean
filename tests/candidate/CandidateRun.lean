/-
  Driver for the candidate-importer behavior rows.

  Reads the staged fixture sources and the declarations imported into
  `CandidateFixtures`, then runs the eight rows: `s1-two-named-candidates`
  checks two named candidates importing the same internal function in one
  environment; `s2-pinned-line-edit` checks the original and edited formerly
  pinned line both import and pass `checkProgram` with distinct bodies;
  `s3-missing-entry` and `s4-wrong-signature` check the structured API
  refusals and the positive control; `s6-supplied-layout` checks the explicit
  layout command and API under `syncSemRegistry`; `s7-parse-refusal` and
  `s8-translate-refusal` check the structured parse and translation refusals;
  `s9-explicit-helper` checks the explicit-layout helper under both
  `syncSemRegistry` and `defaultExternRegistry`, covering member address and
  store, null checks and returns, the allocator route, void fall-off, string
  arguments and return calls.

  Rows print `PASS <row>` or `FAIL <row>: <detail>`; the run ends with
  `N passed, M failed`. Exit status: 0 every row passed, 1 a row failure,
  2 a usage or setup error.
-/
import Sealean.C.Source.Candidate
import CandidateFixtures

open Sealean.C.Source

/-! ## Compiled copies of the command-emitted definitions

The `candidateProgram` command adds each named `Program` definition with
`addDecl` and no compiler IR, so executable code cannot call it directly. This
command copies the definition's kernel value verbatim into a compiled
definition that the rows can evaluate. -/

open Lean Elab Command in
elab "compileCandidateCopy " srcName:ident dstName:ident : command => do
  let env ← getEnv
  match env.find? srcName.getId with
  | some (.defnInfo d) =>
      liftCoreM <| Lean.addAndCompile (.defnDecl
        { name := dstName.getId,
          levelParams := [],
          type := mkConst ``Sealean.C.Source.Program,
          value := d.value,
          hints := .abbrev,
          safety := .safe })
  | _ => throwError "compileCandidateCopy: missing definition {srcName.getId}"

compileCandidateCopy CandidateA CandidateAValue
compileCandidateCopy CandidateB CandidateBValue
compileCandidateCopy PinnedOriginal PinnedOriginalValue
compileCandidateCopy PinnedEdited PinnedEditedValue
compileCandidateCopy SyncRead SyncReadValue
compileCandidateCopy ExplicitHelper ExplicitHelperValue

namespace CandidateRun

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

private def candidateAPath : String := "tests/candidate/fixtures/candidate_a.c.i"
private def missingPath : String := "tests/candidate/fixtures/missing_entry.c.i"
private def wrongSigPath : String := "tests/candidate/fixtures/wrong_signature.c.i"
private def layoutPath : String := "tests/candidate/fixtures/layout_candidate.c.i"
private def parsePath : String := "tests/candidate/fixtures/parse_refusal.c.i"
private def translatePath : String := "tests/candidate/fixtures/translate_refusal.c.i"
private def explicitPath : String := "tests/candidate/fixtures/explicit_helper.c.i"

private def readSources :
    IO (Except String (String × String × String × String × String × String × String)) := do
  let paths :=
    [candidateAPath, missingPath, wrongSigPath, layoutPath, parsePath, translatePath,
      explicitPath]
  let mut acc : List String := []
  let mut err : Option String := none
  for p in paths do
    match (← readFileOr p) with
    | .ok s => acc := acc ++ [s]
    | .error e => if err.isNone then err := some e
  match err with
  | some e => pure (.error e)
  | none =>
      match acc with
      | [a, m, w, l, p, t, e] => pure (.ok (a, m, w, l, p, t, e))
      | _ => pure (.error "unexpected source list length")

/-- The literal added to the parameter `n` by the entry's return expression. -/
private def returnedAddLiteral (p : Program) (f : String) : Option Nat :=
  match bodyOf p f with
  | .ret (some (.arith .add (.var "n" .u64) (.num n _) _)) => some n
  | _ => none

private def listEq (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && listEq eq xs ys
  | _, _ => false

private def optionEq (eq : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some x, some y => eq x y
  | _, _ => false

private partial def exprEq (a b : SExpr) : Bool :=
  match a, b with
  | .num n t, .num m u => n == m && t == u
  | .hexNum n t, .hexNum m u => n == m && t == u
  | .var x t, .var y u => x == y && t == u
  | .index x i t, .index y j u => exprEq x y && exprEq i j && t == u
  | .un o x t, .un o' y u => o == o' && exprEq x y && t == u
  | .arith o x y t, .arith o' x' y' u =>
      o == o' && exprEq x x' && exprEq y y' && t == u
  | .cmp o x y, .cmp o' x' y' => o == o' && exprEq x x' && exprEq y y'
  | .ptrCmp o x y, .ptrCmp o' x' y' => o == o' && exprEq x x' && exprEq y y'
  | .land x y, .land x' y' => exprEq x x' && exprEq y y'
  | .lor x y, .lor x' y' => exprEq x x' && exprEq y y'
  | .cond c x y t, .cond c' x' y' u =>
      exprEq c c' && exprEq x x' && exprEq y y' && t == u
  | .shift o x y t, .shift o' x' y' u =>
      o == o' && exprEq x x' && exprEq y y' && t == u
  | .cast x t, .cast x' u => exprEq x x' && t == u
  | .addrOfIndex x i t, .addrOfIndex x' i' u =>
      exprEq x x' && exprEq i i' && t == u
  | .fieldLoad base fname off t, .fieldLoad base' fname' off' t' =>
      exprEq base base' && fname == fname' && off == off' && t == t'
  | .addrOfField base fname off t, .addrOfField base' fname' off' t' =>
      exprEq base base' && fname == fname' && off == off' && t == t'
  | .decay base fname off t, .decay base' fname' off' t' =>
      exprEq base base' && fname == fname' && off == off' && t == t'
  | .memcmp x y n, .memcmp x' y' m => exprEq x x' && exprEq y y' && n == m
  | .bswap32 x, .bswap32 x' => exprEq x x'
  | .sizeofType t, .sizeofType t' => t == t'
  | .sizeofExpr x, .sizeofExpr x' => exprEq x x'
  | .alignofType t, .alignofType t' => t == t'
  | .offsetofField base fname off, .offsetofField base' fname' off' =>
      base == base' && fname == fname' && off == off'
  | .undef t, .undef t' => t == t'
  | _, _ => false

private def lvalEq (a b : SLValue) : Bool :=
  match a, b with
  | .var x t, .var y u => x == y && t == u
  | .index x i t, .index y j u => exprEq x y && exprEq i j && t == u
  | _, _ => false

private partial def stmtEq (a b : SStmt) : Bool :=
  match a, b with
  | .skip, .skip => true
  | .seq x y, .seq x' y' => stmtEq x x' && stmtEq y y'
  | .decl x t e, .decl y u f => x == y && t == u && exprEq e f
  | .declCell x t, .declCell y u => x == y && t == u
  | .declArray x t n init, .declArray y u m init' =>
      x == y && t == u && n == m && optionEq (listEq exprEq) init init'
  | .block body, .block body' => stmtEq body body'
  | .assign lv e, .assign lv' e' => lvalEq lv lv' && exprEq e e'
  | .ite c x y, .ite c' x' y' => exprEq c c' && stmtEq x x' && stmtEq y y'
  | .loop c body, .loop c' body' => exprEq c c' && stmtEq body body'
  | .ret x, .ret x' => optionEq exprEq x x'
  | .call f args dest, .call f' args' dest' =>
      f == f' && listEq exprEq args args' &&
        optionEq (fun (x y : String × STy) => x.1 == y.1 && x.2 == y.2) dest dest'
  | .externCall f args dest, .externCall f' args' dest' =>
      f == f' && listEq exprEq args args' &&
        optionEq (fun (x y : String × STy) => x.1 == y.1 && x.2 == y.2) dest dest'
  | _, _ => false

private def funcEq (a b : SFunc) : Bool :=
  a.name == b.name && a.ret == b.ret &&
    listEq (fun (x y : String × STy) => x.1 == y.1 && x.2 == y.2)
      a.params b.params &&
    stmtEq a.body b.body

/-- Structural equality of two source programs. -/
@[noinline] private def sameProgram (a b : Program) : Bool :=
  listEq funcEq a.funcs b.funcs

private def checkMissingResult (res : Except CandidateError Program) :
    Except String Unit :=
  match res with
  | .ok _ => .error "expected refusal, imported successfully"
  | .error e =>
      if e.kind != .missingEntry then
        .error s!"kind {repr e.kind} differs from missingEntry"
      else if e.entry != "entry" then
        .error s!"entry {repr e.entry} differs from \"entry\""
      else
        let expected := "missing entry 'entry'"
        if e.detail != expected then
          .error s!"detail {repr e.detail} differs from {repr expected}"
        else .ok ()

private def checkPositiveResult (res : Except CandidateError Program) :
    Except String Unit :=
  match res with
  | .ok p =>
      if !sameProgram p CandidateAValue then
        .error "positive control program differs from CandidateA"
      else .ok ()
  | .error e => .error s!"positive control refused: {repr e}"

private def checkWrongSigResult (res : Except CandidateError Program) :
    Except String Unit :=
  match res with
  | .ok _ => .error "expected refusal, imported successfully"
  | .error e =>
      if e.kind != .wrongSignature then
        .error s!"kind {repr e.kind} differs from wrongSignature"
      else if e.entry != "entry" then
        .error s!"entry {repr e.entry} differs from \"entry\""
      else
        let expected :=
          "wrong signature for entry 'entry': got ([u64, u64], u64), expected ([u64], u64)"
        if e.detail != expected then
          .error s!"detail {repr e.detail} differs from {repr expected}"
        else .ok ()

private def checkLayoutResult (res : Except CandidateError Program) :
    Except String Unit :=
  match res with
  | .ok p =>
      if !sameProgram p SyncReadValue then
        .error "imported program differs from SyncRead"
      else .ok ()
  | .error e => .error s!"refused layout fixture: {repr e}"

private def checkParseRefusal (res : Except CandidateError Program) :
    Except String Unit :=
  match res with
  | .ok _ => .error "expected refusal, imported successfully"
  | .error e =>
      if e.kind != .parseError then
        .error s!"kind {repr e.kind} differs from parseError"
      else if e.entry != "entry" then
        .error s!"entry {repr e.entry} differs from \"entry\""
      else if e.construct != "#define" then
        .error s!"construct {repr e.construct} differs from \"#define\""
      else if e.file != "<candidate>" then
        .error s!"file {repr e.file} differs from \"<candidate>\""
      else if e.line != 1 then
        .error s!"line {e.line} differs from 1"
      else if e.col != 1 then
        .error s!"col {e.col} differs from 1"
      else
        let expected := "#define at <candidate>:1:1"
        if e.detail != expected then
          .error s!"detail {repr e.detail} differs from {repr expected}"
        else .ok ()

private def checkTranslateRefusal (res : Except CandidateError Program) :
    Except String Unit :=
  match res with
  | .ok _ => .error "expected refusal, imported successfully"
  | .error e =>
      if e.kind != .translateError then
        .error s!"kind {repr e.kind} differs from translateError"
      else if e.entry != "entry" then
        .error s!"entry {repr e.entry} differs from \"entry\""
      else if e.construct != "TSpec_name" then
        .error s!"construct {repr e.construct} differs from \"TSpec_name\""
      else if e.file != "candidate/translate_refusal.c" then
        .error s!"file {repr e.file} differs from \"candidate/translate_refusal.c\""
      else if e.line != 1 then
        .error s!"line {e.line} differs from 1"
      else if e.col != 1 then
        .error s!"col {e.col} differs from 1"
      else
        let expected := "unknown typedef __cerbty_uint64_t"
        if e.detail != expected then
          .error s!"detail {repr e.detail} differs from {repr expected}"
        else .ok ()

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

private partial def lvalHas (p : SExpr → Bool) : SLValue → Bool
  | .var _ _ => false
  | .index a i _ => exprHas p a || exprHas p i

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
  | .assign lv e => lvalHas p lv || exprHas p e
  | .ite c t e => exprHas p c || stmtHas p t || stmtHas p e
  | .loop c body => exprHas p c || stmtHas p body
  | .ret none => false
  | .ret (some e) => exprHas p e
  | .call _ args _ => args.any (exprHas p)
  | .externCall _ args _ => args.any (exprHas p)

private partial def stmtSatisfies (p : SStmt → Bool) : SStmt → Bool
  | s =>
      p s ||
        match s with
        | .seq a b => stmtSatisfies p a || stmtSatisfies p b
        | .block body => stmtSatisfies p body
        | .ite _ t e => stmtSatisfies p t || stmtSatisfies p e
        | .loop _ body => stmtSatisfies p body
        | _ => false

/-! ## Rows -/

private def s1Row : Except String Unit := do
  if programNames CandidateAValue != ["entry"] then
    throw s!"CandidateA function names {repr (programNames CandidateAValue)} differ from [\"entry\"]"
  if programNames CandidateBValue != ["entry"] then
    throw s!"CandidateB function names {repr (programNames CandidateBValue)} differ from [\"entry\"]"
  if !checkProgram CandidateAValue then
    throw "checkProgram CandidateA is false"
  if !checkProgram CandidateBValue then
    throw "checkProgram CandidateB is false"
  if sameProgram CandidateAValue CandidateBValue then
    throw "CandidateA and CandidateB are equal"
  if returnedAddLiteral CandidateAValue "entry" != some 1 then
    throw s!"CandidateA return literal is {repr (returnedAddLiteral CandidateAValue "entry")}, expected 1"
  if returnedAddLiteral CandidateBValue "entry" != some 2 then
    throw s!"CandidateB return literal is {repr (returnedAddLiteral CandidateBValue "entry")}, expected 2"

private def s2Row : Except String Unit := do
  if !checkProgram PinnedOriginalValue then
    throw "checkProgram PinnedOriginal is false"
  if !checkProgram PinnedEditedValue then
    throw "checkProgram PinnedEdited is false"
  if sameProgram PinnedOriginalValue PinnedEditedValue then
    throw "PinnedOriginal and PinnedEdited are equal"
  if !hasCondIndexStore "tape" 1 (bodyOf PinnedOriginalValue "pinned") then
    throw "PinnedOriginal lacks the conditional index store tape[1]"
  if hasCondIndexStore "tape" 1 (bodyOf PinnedEditedValue "pinned") then
    throw "PinnedEdited still has the conditional index store tape[1]"
  if candidateEntrySig PinnedOriginalValue "pinned" !=
      some ([.ptr .u64, .u64, .u64], .u64) then
    throw s!"PinnedOriginal signature is {repr (candidateEntrySig PinnedOriginalValue "pinned")}"

private def s3Row (missingSrc candidateASrc : String) : Except String Unit := do
  checkMissingResult
    (importCandidate shippedRegistry "entry" ([.u64], .u64) missingSrc)
  checkPositiveResult
    (importCandidate shippedRegistry "entry" ([.u64], .u64) candidateASrc)

private def s4Row (wrongSrc : String) : Except String Unit := do
  checkWrongSigResult
    (importCandidate shippedRegistry "entry" ([.u64], .u64) wrongSrc)

private def s6Row (layoutSrc : String) : Except String Unit := do
  checkLayoutResult
    (importCandidate syncSemRegistry "readLen"
      ([.ptr (.struct "sync_sem_t" 40 8), .u64], .u64) layoutSrc)
  if !checkProgramWith syncSemRegistry SyncReadValue then
    throw "checkProgramWith syncSemRegistry SyncRead is false"
  if checkProgram SyncReadValue then
    throw "checkProgram accepted SyncRead under the shipped registry"
  if candidateEntrySig SyncReadValue "readLen" !=
      some ([.ptr (.struct "sync_sem_t" 40 8), .u64], .u64) then
    throw s!"SyncRead signature is {repr (candidateEntrySig SyncReadValue "readLen")}"
  if programNames SyncReadValue != ["readLen"] then
    throw s!"SyncRead function names {repr (programNames SyncReadValue)} differ from [\"readLen\"]"
  match SyncReadValue.lookup "readLen" with
  | none => throw "SyncRead lacks the readLen function"
  | some f =>
      let expectedParams : List (String × STy) :=
        [("sem", .ptr (.struct "sync_sem_t" 40 8)), ("k", .u64)]
      if f.params != expectedParams then
        throw s!"SyncRead readLen parameters {repr f.params} differ from {repr expectedParams}"
  let hasLen := stmtHas (fun e => match e with
    | .fieldLoad (.var "sem" (.ptr (.struct "sync_sem_t" 40 8))) "len" 32 .u32 => true
    | _ => false) (bodyOf SyncReadValue "readLen")
  if !hasLen then
    throw "SyncRead body lacks a field load of len at offset 32 with type .u32 whose base is the sem parameter pointer"

private def s7Row (parseSrc : String) : Except String Unit := do
  checkParseRefusal
    (importCandidate shippedRegistry "entry" ([.u64], .u64) parseSrc)

private def s8Row (translateSrc : String) : Except String Unit := do
  checkTranslateRefusal
    (importCandidate shippedRegistry "entry" ([.u64], .u64) translateSrc)

private def s9Row (explicitSrc : String) : Except String Unit := do
  let imported ←
    match importCandidateWithExtern syncSemRegistry defaultExternRegistry
        "sync_set" ([.ptr (.struct "sync_sem_t" 40 8), .u32], .u32) explicitSrc with
    | .ok p => pure p
    | .error e => throw s!"explicit helper refused: {repr e}"
  if !sameProgram imported ExplicitHelperValue then
    throw "imported explicit helper differs from ExplicitHelper"
  match checkProgramWithExtern syncSemRegistry defaultExternRegistry
      ExplicitHelperValue with
  | .error e => throw s!"checkProgramWithExtern refused ExplicitHelper: {e}"
  | .ok () => pure ()
  if checkProgramWith syncSemRegistry ExplicitHelperValue then
    throw "checkProgramWith accepted ExplicitHelper without the extern registry"
  if checkProgram ExplicitHelperValue then
    throw "checkProgram accepted ExplicitHelper under the shipped registry"
  if candidateEntrySig ExplicitHelperValue "sync_set" !=
      some ([.ptr (.struct "sync_sem_t" 40 8), .u32], .u32) then
    throw s!"ExplicitHelper sync_set signature is {repr (candidateEntrySig ExplicitHelperValue "sync_set")}"
  let expectedNames :=
    ["log_msg", "sync_addr", "sync_set", "alloc_zero", "grow", "release",
      "notify", "sync_release"]
  if programNames ExplicitHelperValue != expectedNames then
    throw s!"ExplicitHelper function names {repr (programNames ExplicitHelperValue)} differ from {repr expectedNames}"
  let syncAddrBody := bodyOf ExplicitHelperValue "sync_addr"
  if !stmtHas (fun e => match e with
      | .addrOfField (.var "s" (.ptr (.struct "sync_sem_t" 40 8)))
          "len" 32 (.ptr .u32) => true
      | _ => false) syncAddrBody then
    throw "sync_addr lacks &s->len at offset 32 with type .ptr .u32"
  if !stmtHas (fun e => match e with
      | .un .not (.var "s" (.ptr (.struct "sync_sem_t" 40 8))) .int => true
      | _ => false) syncAddrBody then
    throw "sync_addr lacks the null check lowered to !s"
  if !stmtSatisfies (fun s => match s with
      | .ret (some (.cast (.num 0 .int) (.ptr .u32))) => true
      | _ => false) syncAddrBody then
    throw "sync_addr lacks the null return .cast 0 (.ptr .u32)"
  let syncSetBody := bodyOf ExplicitHelperValue "sync_set"
  if !stmtSatisfies (fun s => match s with
      | .assign
          (.index (.addrOfField (.var "s" (.ptr (.struct "sync_sem_t" 40 8)))
            "len" 32 (.ptr .u32)) (.num 0 .int) .u32)
          (.var "n" .u32) => true
      | _ => false) syncSetBody then
    throw "sync_set lacks the member store s->len = n at offset 32"
  if !stmtSatisfies (fun s => match s with
      | .externCall "malloc" [.var "n" .u64] (some d) =>
          d.1.startsWith "@ret:"
      | _ => false) (bodyOf ExplicitHelperValue "alloc_zero") then
    throw "alloc_zero lacks the malloc return-call"
  if !stmtSatisfies (fun s => match s with
      | .ret (some (.var n (.ptr .void))) => n.startsWith "@ret:"
      | _ => false) (bodyOf ExplicitHelperValue "alloc_zero") then
    throw "alloc_zero lacks the returned call temporary"
  if !stmtSatisfies (fun s => match s with
      | .externCall "realloc"
          [.var "p" (.ptr .void), .var "n" .u64] (some _) => true
      | _ => false) (bodyOf ExplicitHelperValue "grow") then
    throw "grow lacks the realloc return-call"
  if bodyOf ExplicitHelperValue "release" !=
      .seq (.externCall "free" [.var "p" (.ptr .void)] none) (.ret none) then
    throw "release lacks the free call and void fall-off return"
  if bodyOf ExplicitHelperValue "log_msg" != .ret none then
    throw "log_msg lacks the normalized void fall-off return"
  let notifyBody := bodyOf ExplicitHelperValue "notify"
  let notifyOk := match notifyBody with
    | .seq
        (.block (.seq
          (.declArray name .u8 3
            (some [.num 104 .int, .num 105 .int, .num 0 .int]))
          (.call "log_msg"
            [.addrOfIndex (.var use (.array .u8 3)) (.num 0 .int) (.ptr .u8)]
            none)))
        (.ret none) => name = use
    | _ => false
  if !notifyOk then
    throw "notify lacks the hoisted string byte array and the program call with its address"

/-! ## Entry point -/

private def usage : String := "usage: CandidateRun.lean [--help]"

private def runAll : IO UInt32 := do
  match (← readSources) with
  | .error e => do
      IO.eprintln s!"setup: {e}"
      return 2
  | .ok (candidateASrc, missingSrc, wrongSrc, layoutSrc, parseSrc, translateSrc,
      explicitSrc) => do
      let mut t : Tally := {}
      t ← pureRow t "s1-two-named-candidates" s1Row
      t ← pureRow t "s2-pinned-line-edit" s2Row
      t ← pureRow t "s3-missing-entry" (s3Row missingSrc candidateASrc)
      t ← pureRow t "s4-wrong-signature" (s4Row wrongSrc)
      t ← pureRow t "s6-supplied-layout" (s6Row layoutSrc)
      t ← pureRow t "s7-parse-refusal" (s7Row parseSrc)
      t ← pureRow t "s8-translate-refusal" (s8Row translateSrc)
      t ← pureRow t "s9-explicit-helper" (s9Row explicitSrc)
      IO.println s!"{t.passed} passed, {t.failed} failed"
      return if t.failed = 0 then 0 else 1

end CandidateRun

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => CandidateRun.runAll
  | ["--help"] =>
      IO.println CandidateRun.usage
      return 0
  | _ =>
      IO.eprintln CandidateRun.usage
      return 2
