/-
The named candidate program importer over the admitted C front end.

A caller supplies a preprocessed admitted translation unit, the entry function
name and its expected `(params, return)` signature, and a layout registry. The
importer parses the unit with `Sealean.C.Frontend.Parser.parseUnit`, translates
and type-checks it under the supplied registry with
`Sealean.C.Frontend.Translate.translateUnitWith`, and requires the named entry
to exist with the expected signature. Missing entries and wrong signatures are
refused by name with deterministic type spellings; parse and translation
refusals preserve the front end's structured position and detail.

The `candidateProgram` command runs the same importer at elaboration time and
emits, in the current namespace, a reducible named `Program` definition whose
value is the literal term built by `emitProgramExpr`, followed by a
kernel-checked `checkProgram` (or `checkProgramWith` under the supplied layout)
verdict and the corresponding typing theorem derived through the checker's
soundness theorem. The reader's outputs are parsed, typed and emitted by the
trusted front end and `emitProgramExpr`; the kernel checks the emitted term's
verdict and typing theorem, not correspondence to a compiler. No `json_parse`
prototype, header model, comment control or mutation control is involved.
-/

import Lean
import Sealean.C.Frontend.Parser
import Sealean.C.Frontend.Translate
import Sealean.C.Source.Typing
import Sealean.C.Source.Program

namespace Sealean.C.Source

open Lean Elab Command Meta

/-! ## Refusals -/

/-- Why the candidate importer refused a translation unit. -/
inductive CandidateErrorKind where
  | parseError
  | translateError
  | missingEntry
  | wrongSignature
deriving Repr, BEq

/-- A structured candidate-importer refusal: the kind, the requested entry,
the refused front-end construct (when one exists), the source position and a
detail string. -/
structure CandidateError where
  kind : CandidateErrorKind
  entry : String
  construct : String := ""
  file : String := ""
  line : Nat := 0
  col : Nat := 0
  detail : String
deriving Repr, BEq

namespace STy

/-- Deterministic spelling of a source type for diagnostics. -/
def render : STy → String
  | .void => "void"
  | .u8 => "u8"
  | .u32 => "u32"
  | .u64 => "u64"
  | .int => "int"
  | .long => "long"
  | .ptr t => "ptr(" ++ t.render ++ ")"
  | .array t n => "array(" ++ t.render ++ "," ++ toString n ++ ")"
  | .struct name size align =>
      "struct(" ++ name ++ "," ++ toString size ++ "," ++ toString align ++ ")"

end STy

private def renderTypes (ts : List STy) : String :=
  match ts with
  | [] => ""
  | [t] => t.render
  | t :: rest => t.render ++ ", " ++ renderTypes rest

/-- Deterministic spelling of a `(paramTypes, return)` signature. -/
def candidateSigText (sig : List STy × STy) : String :=
  let (params, ret) := sig
  "([" ++ renderTypes params ++ "], " ++ ret.render ++ ")"

/-- The parameter types and return type of the named function in `p`, when it
is defined. -/
def candidateEntrySig (p : Program) (entry : String) : Option (List STy × STy) :=
  match p.lookup entry with
  | some f => some (f.params.map (·.2), f.ret)
  | none => none

/-! ## The importer -/

private def importCandidateCore (L : LayoutRegistry)
    (extern? : Option ExternRegistry) (entry : String)
    (sig : List STy × STy) (src : String) : Except CandidateError Program := do
  let tu ← match Sealean.C.Frontend.Parser.parseUnit "<candidate>" src with
    | .ok tu => pure tu
    | .error e =>
        .error
          { kind := .parseError, entry := entry, construct := e.construct,
            file := e.file, line := e.line, col := e.col,
            detail := s!"{e.construct} at {e.file}:{e.line}:{e.col}" }
  let p ←
    match extern? with
    | none =>
        match Sealean.C.Frontend.Translate.translateUnitWith L tu with
        | .ok p => pure p
        | .error e =>
            .error
              { kind := .translateError, entry := entry, construct := e.construct,
                file := e.file, line := e.line, col := e.col, detail := e.detail }
    | some R =>
        match Sealean.C.Frontend.Translate.translateUnitWithExtern L R tu with
        | .ok p => pure p
        | .error e =>
            .error
              { kind := .translateError, entry := entry, construct := e.construct,
                file := e.file, line := e.line, col := e.col, detail := e.detail }
  match p.lookup entry with
  | none =>
      .error
        { kind := .missingEntry, entry := entry,
          detail := s!"missing entry '{entry}'" }
  | some f =>
      let actual : List STy × STy := (f.params.map (·.2), f.ret)
      if actual = sig then
        pure p
      else
        .error
          { kind := .wrongSignature, entry := entry,
            detail :=
              s!"wrong signature for entry '{entry}': got {candidateSigText actual}, expected {candidateSigText sig}" }

/-- Parse, translate and type-check an admitted candidate translation unit
under `L`, requiring `entry` to be defined with signature `sig`. The returned
program has already passed `checkProgramWith L` inside `translateUnitWith`. -/
def importCandidate (L : LayoutRegistry) (entry : String)
    (sig : List STy × STy) (src : String) : Except CandidateError Program :=
  importCandidateCore L none entry sig src

/-- Parse, translate and type-check an admitted candidate translation unit
under a layout registry and extern contract registry, requiring `entry` to be
defined with signature `sig`. Calls to names the extern registry declares
translate as extern calls and are checked under that registry. -/
def importCandidateWithExtern (L : LayoutRegistry) (R : ExternRegistry)
    (entry : String) (sig : List STy × STy) (src : String) :
    Except CandidateError Program :=
  importCandidateCore L (some R) entry sig src

/-! ## The `candidateProgram` command -/

private def candidateErrorReason (e : CandidateError) : String :=
  match e.kind with
  | .parseError => s!"parse error: {e.detail}"
  | .translateError => s!"translate error: {e.detail}"
  | .missingEntry => e.detail
  | .wrongSignature => e.detail

private def candidateSigTy : Lean.Expr :=
  mkApp2 (mkConst ``Prod [0, 0])
    (mkApp (mkConst ``List [0]) (mkConst ``STy))
    (mkConst ``STy)

/-- Elaborate a term against `ty` in the current term context and evaluate it,
returning both the elaborated expression and the evaluated value. -/
private unsafe def candidateEvalTermUnsafe (α : Type) (ty : Lean.Expr) (stx : Syntax) :
    TermElabM (Lean.Expr × α) := do
  let e ← Term.elabTermEnsuringType stx (some ty)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if (← Term.logUnassignedUsingErrorInfos (← getMVars e)) then throwAbortTerm
  let v ← Meta.evalExpr α ty e
  pure (e, v)

@[implemented_by candidateEvalTermUnsafe]
private opaque candidateEvalTerm (α : Type) (ty : Lean.Expr) (stx : Syntax) :
    TermElabM (Lean.Expr × α) :=
  throwError "candidateProgram: term evaluation is unavailable"

private def suffixName (n : Name) (suffix : String) : Name :=
  match n with
  | .str p s => .str p (s ++ suffix)
  | _ => Name.mkSimple (n.toString ++ suffix)

private def runCandidateProgram (nm : Syntax) (entryTerm sigTerm srcTerm : Syntax)
    (layoutTerm? : Option Syntax) : CommandElabM Unit := do
  let raw := nm.getId
  let ns ← getCurrNamespace
  let progName := Name.appendCore ns raw
  let checkName := suffixName progName "_check"
  let typedName := suffixName progName "_typed"
  let eval (α : Type) (ty : Lean.Expr) (stx : Syntax) : CommandElabM (Lean.Expr × α) := do
    try
      liftTermElabM do candidateEvalTerm α ty stx
    catch ex =>
      throwError "candidateProgram {raw}: {ex.toMessageData}"
  let (_, entry) ← eval String (mkConst ``String) entryTerm
  let (_, sig) ← eval (List STy × STy) candidateSigTy sigTerm
  let (layoutExpr?, layout) ←
    match layoutTerm? with
    | some layoutStx =>
        let (e, L) ← eval LayoutRegistry (mkConst ``LayoutRegistry) layoutStx
        pure (some e, L)
    | none => pure (none, shippedRegistry)
  let (_, src) ← eval String (mkConst ``String) srcTerm
  let prog ← match importCandidate layout entry sig src with
    | .ok p => pure p
    | .error e => throwError "candidateProgram {raw}: {candidateErrorReason e}"
  liftCoreM <| addDecl (.defnDecl
    { name := progName, levelParams := [], type := mkConst ``Program,
      value := emitProgramExpr prog, hints := .abbrev, safety := .safe })
  let nameConst := mkConst progName
  let verdict :=
    match layoutExpr? with
    | none => mkApp (mkConst ``checkProgram) nameConst
    | some layoutExpr =>
        mkApp2 (mkConst ``checkProgramWith) layoutExpr nameConst
  let reduces ← liftTermElabM do
    withTransparency .all (isDefEq verdict (mkConst ``true))
  unless reduces do
    throwError "candidateProgram {raw}: checkProgram verdict does not reduce to true"
  let checkType ← liftTermElabM (mkEq verdict (mkConst ``true))
  let checkProof ← liftTermElabM (mkEqRefl (mkConst ``true))
  liftCoreM <| addDecl (.thmDecl
    { name := checkName, levelParams := [], type := checkType, value := checkProof })
  match layoutExpr? with
  | none =>
      let typedType := mkApp (mkConst ``ProgramTyping) nameConst
      let typedProof := mkApp2 (mkConst ``checkProgram_sound) nameConst checkProof
      liftCoreM <| addDecl (.thmDecl
        { name := typedName, levelParams := [], type := typedType,
          value := typedProof })
  | some layoutExpr =>
      let typedType := mkApp2 (mkConst ``ProgramTypingWith) layoutExpr nameConst
      let typedProof :=
        mkApp3 (mkConst ``checkProgramWith_sound) layoutExpr nameConst checkProof
      liftCoreM <| addDecl (.thmDecl
        { name := typedName, levelParams := [], type := typedType,
          value := typedProof })

private def runCandidateProgramWithExtern (nm : Syntax) (entryTerm sigTerm
    layoutTerm externTerm srcTerm : Syntax) : CommandElabM Unit := do
  let raw := nm.getId
  let ns ← getCurrNamespace
  let progName := Name.appendCore ns raw
  let checkName := suffixName progName "_check"
  let typedName := suffixName progName "_typed"
  let eval (α : Type) (ty : Lean.Expr) (stx : Syntax) : CommandElabM (Lean.Expr × α) := do
    try
      liftTermElabM do candidateEvalTerm α ty stx
    catch ex =>
      throwError "candidateProgramWithExtern {raw}: {ex.toMessageData}"
  let (_, entry) ← eval String (mkConst ``String) entryTerm
  let (_, sig) ← eval (List STy × STy) candidateSigTy sigTerm
  let (layoutExpr, layout) ← eval LayoutRegistry (mkConst ``LayoutRegistry) layoutTerm
  let (externExpr, extern) ←
    eval ExternRegistry (mkConst ``ExternRegistry) externTerm
  let (_, src) ← eval String (mkConst ``String) srcTerm
  let prog ← match importCandidateWithExtern layout extern entry sig src with
    | .ok p => pure p
    | .error e => throwError "candidateProgramWithExtern {raw}: {candidateErrorReason e}"
  liftCoreM <| addDecl (.defnDecl
    { name := progName, levelParams := [], type := mkConst ``Program,
      value := emitProgramExpr prog, hints := .abbrev, safety := .safe })
  let nameConst := mkConst progName
  let verdict :=
    mkApp3 (mkConst ``checkProgramWithExtern) layoutExpr externExpr nameConst
  let okUnit :=
    mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``String) (mkConst ``Unit)
      (mkConst ``Unit.unit)
  let reduces ← liftTermElabM do
    withTransparency .all (isDefEq verdict okUnit)
  unless reduces do
    throwError "candidateProgramWithExtern {raw}: checkProgramWithExtern verdict does not reduce to .ok ()"
  let checkType ← liftTermElabM (mkEq verdict okUnit)
  let checkProof ← liftTermElabM (mkEqRefl okUnit)
  liftCoreM <| addDecl (.thmDecl
    { name := checkName, levelParams := [], type := checkType, value := checkProof })
  let typedType :=
    mkApp3 (mkConst ``ProgramTypingWithExtern) layoutExpr externExpr nameConst
  let typedProof :=
    mkApp4 (mkConst ``checkProgramWithExtern_sound) layoutExpr externExpr nameConst
      checkProof
  liftCoreM <| addDecl (.thmDecl
    { name := typedName, levelParams := [], type := typedType,
      value := typedProof })

private def checkCandidateKeys (command : String) (nm : Syntax) :
    List (Syntax × String) → CommandElabM Unit
  | [] => pure ()
  | (k, want) :: rest => do
    unless k.getId.toString == want do
      throwError "{command} {nm.getId}: expected input '{want}', got '{k.getId}'"
    checkCandidateKeys command nm rest

elab "candidateProgramWithExtern " nm:ident
    "(" entryKey:ident " := " entryTerm:term ")"
    "(" sigKey:ident " := " sigTerm:term ")"
    "(" layoutKey:ident " := " layoutTerm:term ")"
    "(" externKey:ident " := " externTerm:term ")"
    "(" srcKey:ident " := " srcTerm:term ")" : command => do
  checkCandidateKeys "candidateProgramWithExtern" nm
    [(entryKey, "entry"), (sigKey, "sig"), (layoutKey, "layout"),
     (externKey, "extern"), (srcKey, "src")]
  runCandidateProgramWithExtern nm entryTerm sigTerm layoutTerm externTerm srcTerm

elab "candidateProgram " nm:ident
    "(" entryKey:ident " := " entryTerm:term ")"
    "(" sigKey:ident " := " sigTerm:term ")"
    "(" layoutKey:ident " := " layoutTerm:term ")"
    "(" srcKey:ident " := " srcTerm:term ")" : command => do
  checkCandidateKeys "candidateProgram" nm
    [(entryKey, "entry"), (sigKey, "sig"), (layoutKey, "layout"),
     (srcKey, "src")]
  runCandidateProgram nm entryTerm sigTerm srcTerm (some layoutTerm)

elab "candidateProgram " nm:ident
    "(" entryKey:ident " := " entryTerm:term ")"
    "(" sigKey:ident " := " sigTerm:term ")"
    "(" srcKey:ident " := " srcTerm:term ")" : command => do
  checkCandidateKeys "candidateProgram" nm
    [(entryKey, "entry"), (sigKey, "sig"), (srcKey, "src")]
  runCandidateProgram nm entryTerm sigTerm srcTerm none

end Sealean.C.Source
