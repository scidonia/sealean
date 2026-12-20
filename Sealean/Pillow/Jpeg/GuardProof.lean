/-
Pillow JPEG phase 1: the geometry guard that the 13.0.0 decoder adds before its
`jpeg_read_scanlines` call, emitted from the pinned bytes, and the unguarded
12.3.0 form it replaced.

The reader below is the module's trusted machinery, in the style of
`Sealean/Sqlite/Wal/Program.lean`. It reads the two pinned projections with
`include_str`, selects the guard, the error return and the read statement by
their unique anchors, tokenises and parses the selected spans into the typed
`SExpr`/`SStmt` forms of `Sealean.C.Source` with the offsets and types of the
front-end layout registry, and adds the emitted programs as reducible
definitions, so a changed byte changes the term and the kernel checks the term.
Elaboration-time controls fail the build if a comment-only edit changes the
emitted program, if a changed guard or read token does not change it, or if a
projection missing an anchor (or carrying the 12.3.0 guard it must not carry)
is accepted.

The slice is the guard and one read. The emitted body's last statement is the
read: no loop tail, no `break`, no field store, and no return after the read is
synthesized. Everything around the guard and the read is sliced out:

* `setjmp`/`longjmp` and the suspension bookkeeping — no such statement form;
* `jpeg_create_decompress`, `jpeg_buffer_src`, `jpeg_start_decompress`,
  `jpeg_finish_decompress` — unmodelled externs outside the guard/read;
* `switch (state->state)`, `state->errcode = ...`, `state->state++`,
  `state->y++` — field stores, which the statement syntax lacks;
* the `while` loop, `if (ok != 1) break;` and `state->shuffle(...)` — a field
  store, a `break`, and an indirect call the syntax lacks;
* the error row's `jpeg_destroy_decompress(&context->cinfo)` — the executed
  error row is the `return -1;` the guard is responsible for, and the pinned
  destroy call is projected separately as `jpegDestroyStmt` and typed.

The witness memories below are data, not proofs: block 1 is the 1080-byte
`JPEGSTATE` allocation (a `u32` output width at 152 and an `int` component
count at 164), block 2 the 88-byte codec state (an `int` 600 at 24 and 52, and
pointer fragments to block 1 at 56, 64 and 72 so one heap serves both the
13.0.0 and the 12.3.0 codec-state layouts).

The statements below fix the slice's vocabulary; the witness theorems are
instances of the universal guard bridge and the step runs, and every statement
below is proved.
-/

import Lean
import Sealean.Pillow.Jpeg.Contract
import Sealean.C.Source.Exec
import Sealean.C.Source.Program

namespace Sealean.Pillow.Jpeg

open Lean Elab Command

open Sealean
open Sealean.C.Source

/-! ## The source vocabulary of the slice -/

def jpegContextTy : STy := .ptr (.struct "JPEGSTATE" 1080 8)
def jpegDecompressTy : STy := .struct "jpeg_decompress_struct" 632 8
def jpegCodecTy13 : STy := .ptr (.struct "ImagingCodecStateInstance130" 88 8)
def jpegCodecTy12 : STy := .ptr (.struct "ImagingCodecStateInstance123" 80 8)

def jpegContextInit13 : SExpr :=
  .cast (.fieldLoad (.var "state" jpegCodecTy13) "context" 72 (.ptr .void)) jpegContextTy

def jpegContextInit12 : SExpr :=
  .cast (.fieldLoad (.var "state" jpegCodecTy12) "context" 64 (.ptr .void)) jpegContextTy

def jpegCinfo : SExpr :=
  .addrOfField (.var "context" jpegContextTy) "cinfo" 16 (.ptr jpegDecompressTy)

def jpegOutputWidth : SExpr := .fieldLoad jpegCinfo "output_width" 136 .u32

def jpegOutputComponents : SExpr := .fieldLoad jpegCinfo "output_components" 148 .int

def jpegXsize13 : SExpr := .fieldLoad (.var "state" jpegCodecTy13) "xsize" 24 .int

def jpegBytes13 : SExpr := .fieldLoad (.var "state" jpegCodecTy13) "bytes" 52 .int

def jpegBuffer13 : SExpr :=
  .addrOfField (.var "state" jpegCodecTy13) "buffer" 64 (.ptr (.ptr .u8))

def jpegBytes12 : SExpr := .fieldLoad (.var "state" jpegCodecTy12) "bytes" 52 .int

def jpegBuffer12 : SExpr :=
  .addrOfField (.var "state" jpegCodecTy12) "buffer" 56 (.ptr (.ptr .u8))

def jpegGuardCond : SExpr :=
  .lor
    (.cmp .gt jpegOutputWidth (.cast jpegXsize13 .u32))
    (.cmp .gt
      (.arith .mul (.cast jpegOutputComponents .u64) jpegOutputWidth .u64)
      (.cast jpegBytes13 .u64))

def jpegMinusOne : SExpr := .un .neg (.num 1 .int) .int

def jpegErrorRow : SStmt := .ret (some jpegMinusOne)

def jpegDestroyStmt : SStmt :=
  .externCall "jpeg_destroy_decompress" [jpegCinfo] none

def jpegReadStmt : SStmt :=
  .externCall "jpeg_read_scanlines" [jpegCinfo, jpegBuffer13, .num 1 .int]
    (some ("ok", .int))

def jpegVulnReadStmt : SStmt :=
  .externCall "jpeg_read_scanlines" [jpegCinfo, jpegBuffer12, .num 1 .int]
    (some ("ok", .int))

def jpegPatchedBody : SStmt :=
  .seq (.decl "context" jpegContextTy jpegContextInit13)
    (.seq (.decl "ok" .int (.undef .int))
      (.seq (.ite jpegGuardCond jpegErrorRow .skip)
        jpegReadStmt))

def jpegVulnerableBody : SStmt :=
  .seq (.decl "context" jpegContextTy jpegContextInit12)
    (.seq (.decl "ok" .int (.undef .int)) jpegVulnReadStmt)

def jpegPatchedFunc : SFunc where
  name := "ImagingJpegDecodeSlice"
  ret := .int
  params := [("state", jpegCodecTy13)]
  body := jpegPatchedBody

def jpegVulnerableFunc : SFunc where
  name := "ImagingJpegDecodeSliceVulnerable"
  ret := .int
  params := [("state", jpegCodecTy12)]
  body := jpegVulnerableBody

def jpegIllTypedProg : Program :=
  { funcs := [{ jpegPatchedFunc with body :=
      (.seq (.decl "context" jpegContextTy jpegContextInit13)
        (.seq (.decl "ok" .int (.undef .int))
          (.externCall "jpeg_read_scanlines"
            [jpegCinfo, jpegBuffer13, jpegBuffer13] (some ("ok", .int))))) }] }

def jpegSliceEnv : EnvT := [("context", jpegContextTy), ("state", jpegCodecTy13)]

def hasIte : SStmt → Bool
  | .ite _ _ _ => true
  | .seq a b => hasIte a || hasIte b
  | .loop _ body => hasIte body
  | .block body => hasIte body
  | _ => false

def hasExtern (name : String) : SStmt → Bool
  | .seq a b => hasExtern name a || hasExtern name b
  | .ite _ t e => hasExtern name t || hasExtern name e
  | .loop _ body => hasExtern name body
  | .block body => hasExtern name body
  | .externCall n _ _ => n == name
  | _ => false

def jpegReadFits (env : Env) (m : Mem) (ow oc bytesExpr : SExpr) : Prop :=
  ∃ w c b : Nat,
    Sealean.C.Source.evalExpr env m ow = .ok (.int (w : Int)) ∧
      Sealean.C.Source.evalExpr env m oc = .ok (.int (c : Int)) ∧
      Sealean.C.Source.evalExpr env m bytesExpr = .ok (.int (b : Int)) ∧
      (ScanlineRead.success w c).written ≤ b

def sof3BaseEnv : Env :=
  fun x => if x = "state" then some (.ptr 2 0) else none

def sof3ReadEnv : Env :=
  Env.update (Env.update sof3BaseEnv "context" (.ptr 1 0)) "ok" .undef

def sof3PassEnv : Env := sof3ReadEnv

def sof3VulnEnv : Env := sof3ReadEnv

/-! ## The trusted reader

The reader is a pure tokeniser/parser over the two pinned projections plus a
command that adds the emitted terms. It does not use `inferProgram`: the
untyped surface has no field-access node, so the selected expressions are
annotated directly from the `structInfo` registry (offset and type per field),
and the kernel checks the resulting term with `checkProgram`.

The lowered field chains follow the pinned shapes exactly. `context->cinfo` is
an address, never a load (a struct-typed `fieldLoad` faults `badChunk`), so
`context->cinfo.output_width` becomes
`.fieldLoad (.addrOfField (.var "context" jpegContextTy) "cinfo" 16
(.ptr jpegDecompressTy)) "output_width" 136 .u32`, and `&state->buffer` becomes
the address-of-field at the buffer offset of the release's codec-state layout.
-/

/-- The stable fragment naming the read statement, present exactly once. -/
private def jpegReadAnchor : String := "ok = jpeg_read_scanlines("

/-- The guard's location anchor: present once in 13.0.0 and absent in 12.3.0.
It ends at the codec-state arrow, so the guard mutation (`state->xsize` to
`state->bytes`) leaves the anchor in place. -/
private def jpegGuardStart : String :=
  "if (context->cinfo.output_width > (JDIMENSION)state->"

/-- The vulnerability fragment: `state->xsize` is the guarded field, so this
fragment is present once in 13.0.0 and must be absent from 12.3.0. -/
private def jpegGuardAnchor : String := "output_width > (JDIMENSION)state->xsize"

/-- The exact 13.0.0 read line, used by the refusal control. -/
private def jpegPinnedReadLine : String :=
  "ok = jpeg_read_scanlines(&context->cinfo, &state->buffer, 1);"

/-- A token of the selected slice. -/
private inductive JTok where
  | ident (s : String)
  | num (n : Nat)
  | sym (s : String)
deriving DecidableEq, Repr

private partial def jpegTakeIdent (acc : String) : List Char → String × List Char
  | [] => (acc, [])
  | c :: rest =>
      if c.isAlphanum || c = '_' then jpegTakeIdent (acc.push c) rest
      else (acc, c :: rest)

private partial def jpegTakeNumber (n : Nat) : List Char → Nat × List Char
  | [] => (n, [])
  | c :: rest =>
      if c.isDigit then jpegTakeNumber (n * 10 + (c.toNat - '0'.toNat)) rest
      else (n, c :: rest)

/-- Remove block comments from a selected slice, replacing each with a space so
the code on either side cannot merge. -/
private partial def jpegStripComments (inComment : Bool) : List Char → List Char
  | [] => []
  | c :: rest =>
      if inComment then
        match c, rest with
        | '*', '/' :: rest' => jpegStripComments false rest'
        | _, _ => jpegStripComments true rest
      else
        match c, rest with
        | '/', '*' :: rest' => jpegStripComments true rest'
        | _, _ => c :: jpegStripComments false rest

private partial def jpegLexChars : List Char → Except String (List JTok)
  | [] => .ok []
  | c :: rest =>
      if c.isWhitespace then jpegLexChars rest
      else if c.isAlpha || c = '_' then do
        let (s, rest') := jpegTakeIdent "" (c :: rest)
        let ts ← jpegLexChars rest'
        pure (.ident s :: ts)
      else if c.isDigit then do
        let (n, rest') := jpegTakeNumber 0 (c :: rest)
        let ts ← jpegLexChars rest'
        pure (.num n :: ts)
      else
        match c, rest with
        | '-', '>' :: rest' => do
            let ts ← jpegLexChars rest'
            pure (.sym "->" :: ts)
        | '|', '|' :: rest' => do
            let ts ← jpegLexChars rest'
            pure (.sym "||" :: ts)
        | '(', _ | ')', _ | '{', _ | '}', _ | ';', _ | ',', _ | '.', _ | '*', _
        | '&', _ | '=', _ | '>', _ =>
            do
              let ts ← jpegLexChars rest
              pure (.sym (String.singleton c) :: ts)
        | _, _ => .error s!"unsupported character '{c}' in a selected slice"

private def jpegLex (s : String) : Except String (List JTok) :=
  jpegLexChars (jpegStripComments false s.toList)

private def jpegExpectIdent : List JTok → Except String (String × List JTok)
  | .ident s :: rest => .ok (s, rest)
  | _ => .error "expected an identifier"

private def jpegExpectSym (s : String) : List JTok → Except String (List JTok)
  | .sym t :: rest =>
      if t = s then .ok rest else .error s!"expected '{s}', got '{t}'"
  | _ => .error s!"expected '{s}'"

/-- The declared type of a local in the reader's slice environment. -/
private def jpegLookupTy (env : List (String × STy)) (x : String) : Option STy :=
  match env.find? (fun p => p.1 = x) with
  | some (_, t) => some t
  | none => none

/-- The selectors of a field chain: `-> f` and `.f` steps. -/
private def jpegParseSelectors : List JTok → Except String (List String × List JTok)
  | .sym "->" :: .ident f :: rest => do
      let (fs, r) ← jpegParseSelectors rest
      pure (f :: fs, r)
  | .sym "." :: .ident f :: rest => do
      let (fs, r) ← jpegParseSelectors rest
      pure (f :: fs, r)
  | toks => pure ([], toks)

/-- Lower a field chain from a base pointer expression. A field that is
followed by a selector becomes its address (a struct-typed load is refused); a
final value field becomes a field load, and a final field in address mode
becomes an address-of-field at `.ptr ft`. -/
private partial def jpegLowerChain (base : SExpr) (structTy : STy)
    (fields : List String) (addrMode : Bool) : Except String SExpr :=
  match fields with
  | [] => if addrMode then .error "cannot take the address of a scalar" else .ok base
  | f :: rest =>
      match structTy with
      | .ptr (.struct name _ _) =>
          match structInfo name with
          | some (_, _, fs) =>
              match fieldOf? fs f with
              | some (off, ft) =>
                  let here : SExpr := .addrOfField base f off (.ptr ft)
                  if rest.isEmpty then
                    if addrMode then .ok here
                    else
                      match ft with
                      | .struct _ _ _ =>
                          .error s!"struct-typed field '{f}' cannot be loaded"
                      | _ => .ok (.fieldLoad base f off ft)
                  else jpegLowerChain here (.ptr ft) rest addrMode
              | none => .error s!"unknown field '{f}'"
          | none => .error s!"no layout is registered for struct '{name}'"
      | _ => .error "field access on a non-struct pointer"

private def jpegParseChain (env : List (String × STy)) (addrMode : Bool)
    (toks : List JTok) : Except String (SExpr × List JTok) := do
  let (x, rest) ← jpegExpectIdent toks
  let ty ← match jpegLookupTy env x with
    | some t => pure t
    | none => .error s!"unknown variable '{x}' in a selected slice"
  let (fs, rest) ← jpegParseSelectors rest
  if fs.isEmpty && addrMode then .error "cannot take the address of a local"
  let e ← jpegLowerChain (.var x ty) ty fs addrMode
  pure (e, rest)

private partial def jpegParsePrimary (env : List (String × STy)) (addrMode : Bool)
    (toks : List JTok) : Except String (SExpr × List JTok) :=
  match toks with
  | .num n :: rest =>
      if addrMode then .error "cannot take the address of a number"
      else
        match STy.numTy n with
        | some t => .ok (.num n t, rest)
        | none => .error s!"no type represents the literal {n}"
  | .ident _ :: _ => jpegParseChain env addrMode toks
  | _ => .error "expected an expression"

private partial def jpegParseUnary (env : List (String × STy))
    (toks : List JTok) : Except String (SExpr × List JTok) :=
  match toks with
  | .sym "&" :: rest => jpegParsePrimary env true rest
  | .sym "(" :: .ident tyName :: .sym ")" :: rest => do
      let ty ← match tyName with
        | "JDIMENSION" => pure STy.u32
        | "size_t" => pure STy.u64
        | _ => .error s!"unsupported cast to '{tyName}'"
      let (e, r) ← jpegParseUnary env rest
      pure (.cast e ty, r)
  | _ => jpegParsePrimary env false toks

private partial def jpegParseMulTail (env : List (String × STy)) (acc : SExpr)
    (toks : List JTok) : Except String (SExpr × List JTok) :=
  match toks with
  | .sym "*" :: rest => do
      let (b, r) ← jpegParseUnary env rest
      let t ← match STy.usualArith acc.ty b.ty with
        | some t => pure t
        | none => .error "no common arithmetic type for '*'"
      jpegParseMulTail env (.arith .mul acc b t) r
  | _ => pure (acc, toks)

private def jpegParseMul (env : List (String × STy)) (toks : List JTok) :
    Except String (SExpr × List JTok) := do
  let (a, rest) ← jpegParseUnary env toks
  jpegParseMulTail env a rest

private def jpegParseCmp (env : List (String × STy)) (toks : List JTok) :
    Except String (SExpr × List JTok) := do
  let (a, rest) ← jpegParseMul env toks
  match rest with
  | .sym ">" :: rest' => do
      let (b, r) ← jpegParseMul env rest'
      pure (.cmp .gt a b, r)
  | _ => pure (a, rest)

private partial def jpegParseLorTail (env : List (String × STy)) (acc : SExpr)
    (toks : List JTok) : Except String (SExpr × List JTok) :=
  match toks with
  | .sym "||" :: rest => do
      let (b, r) ← jpegParseCmp env rest
      jpegParseLorTail env (.lor acc b) r
  | _ => pure (acc, toks)

private def jpegParseLor (env : List (String × STy)) (toks : List JTok) :
    Except String (SExpr × List JTok) := do
  let (a, rest) ← jpegParseCmp env toks
  jpegParseLorTail env a rest

/-- Parse the read statement `ok = jpeg_read_scanlines(..., ..., ...);`. -/
private def jpegParseRead (env : List (String × STy)) (toks : List JTok) :
    Except String (SStmt × List JTok) := do
  let (dest, rest) ← jpegExpectIdent toks
  let rest ← jpegExpectSym "=" rest
  let (callee, rest) ← jpegExpectIdent rest
  let rest ← jpegExpectSym "(" rest
  let (a1, rest) ← jpegParseLor env rest
  let rest ← jpegExpectSym "," rest
  let (a2, rest) ← jpegParseLor env rest
  let rest ← jpegExpectSym "," rest
  let (a3, rest) ← jpegParseLor env rest
  let rest ← jpegExpectSym ")" rest
  let rest ← jpegExpectSym ";" rest
  if callee ≠ "jpeg_read_scanlines" then
    .error s!"unexpected callee '{callee}' in the read statement"
  if dest ≠ "ok" then .error s!"unexpected destination '{dest}' in the read statement"
  pure (.externCall callee [a1, a2, a3] (some (dest, .int)), rest)

/-- The index of the first line containing the anchor. -/
private def jpegLineIndex (anchor : String) (lines : List String) : Option Nat :=
  let rec go (i : Nat) : List String → Option Nat
    | [] => none
    | l :: ls => if (l.splitOn anchor).length > 1 then some i else go (i + 1) ls
  go 0 lines

/-- The line at an index. -/
private def jpegNth? : List String → Nat → Option String
  | [], _ => none
  | l :: _, 0 => some l
  | _ :: ls, n + 1 => jpegNth? ls n

/-- The reader's type environment for the selected expressions. -/
private def jpegParseEnv13 : List (String × STy) :=
  [("state", jpegCodecTy13), ("context", jpegContextTy)]

private def jpegParseEnv12 : List (String × STy) :=
  [("state", jpegCodecTy12), ("context", jpegContextTy)]

/-- The selected guard's expression text: the three pinned lines with the
leading `if (` and the closing `) {` removed. -/
private def jpegGuardExprText (src : String) : Except String String := do
  unless (src.splitOn jpegGuardStart).length = 2 do
    .error "expected exactly one guard anchor"
  let lines := src.splitOn "\n"
  let idx ← match jpegLineIndex jpegGuardStart lines with
    | some i => pure i
    | none => .error "guard anchor line not found"
  let l0 ← match jpegNth? lines idx with
    | some l => pure l
    | none => .error "guard anchor line not found"
  let l1 ← match jpegNth? lines (idx + 1) with
    | some l => pure l
    | none => .error "guard second line not found"
  let l2 ← match jpegNth? lines (idx + 2) with
    | some l => pure l
    | none => .error "guard third line not found"
  let afterOpen ← match l0.splitOn "if (" with
    | [_, a] => pure a
    | _ => .error "the guard line does not begin with 'if ('"
  let beforeClose ← match l2.splitOn ") {" with
    | [b, ""] => pure b
    | _ => .error "the guard does not close with ') {'"
  pure (afterOpen ++ "\n" ++ l1 ++ "\n" ++ beforeClose)

/-- The selected read line. -/
private def jpegReadText (src : String) : Except String String := do
  unless (src.splitOn jpegReadAnchor).length = 2 do
    .error "expected exactly one jpeg_read_scanlines statement"
  let lines := src.splitOn "\n"
  let idx ← match jpegLineIndex jpegReadAnchor lines with
    | some i => pure i
    | none => .error "jpeg_read_scanlines line not found"
  match jpegNth? lines idx with
  | some l => pure l
  | none => .error "jpeg_read_scanlines line not found"

/-- The 13.0.0 slice: the guard, the error return between the guard and the
next `state->state++;`, and the read. -/
private def jpegPatchedParts (src : String) : Except String (SExpr × SStmt) := do
  unless (src.splitOn jpegGuardStart).length = 2 do
    .error "expected exactly one guard anchor"
  unless (src.splitOn jpegReadAnchor).length = 2 do
    .error "expected exactly one jpeg_read_scanlines statement"
  let afterGuard ← match src.splitOn jpegGuardStart with
    | [_, a] => pure a
    | _ => .error "expected exactly one guard anchor"
  let beforeState := match afterGuard.splitOn "state->state++;" with
    | b :: _ => b
    | [] => ""
  unless (beforeState.splitOn "return -1;").length = 2 do
    .error "the error return is not between the guard and state->state++;"
  unless (beforeState.splitOn "jpeg_destroy_decompress(&context->cinfo);").length = 2 do
    .error "the pinned destroy call is not in the error row"
  let gText ← jpegGuardExprText src
  let gToks ← jpegLex gText
  let (g, grest) ← jpegParseLor jpegParseEnv13 gToks
  unless grest.isEmpty do .error "trailing tokens after the guard"
  let rText ← jpegReadText src
  let rToks ← jpegLex rText
  let (r, rrest) ← jpegParseRead jpegParseEnv13 rToks
  unless rrest.isEmpty do .error "trailing tokens after the read"
  pure (g, r)

/-- The 12.3.0 slice: the read, with the guard anchor required absent. -/
private def jpegVulnerableParts (src : String) : Except String SStmt := do
  unless (src.splitOn jpegGuardStart).length = 1 do
    .error "the 12.3.0 projection must not contain the guard anchor"
  unless (src.splitOn jpegGuardAnchor).length = 1 do
    .error "the 12.3.0 projection must not contain the guarded field"
  let rText ← jpegReadText src
  let rToks ← jpegLex rText
  let (r, rrest) ← jpegParseRead jpegParseEnv12 rToks
  unless rrest.isEmpty do .error "trailing tokens after the read"
  pure r

/-- The parsed guard is the pinned predicate and the parsed read is the pinned
read statement. -/
private def jpegPinnedPatched (g : SExpr) (r : SStmt) : Except String Unit := do
  unless decide (g = jpegGuardCond) do
    .error "the selected guard does not lower to jpegGuardCond"
  unless decide (r = jpegReadStmt) do
    .error "the selected read does not lower to jpegReadStmt"

private def jpegPinnedVulnerable (r : SStmt) : Except String Unit := do
  unless decide (r = jpegVulnReadStmt) do
    .error "the selected read does not lower to jpegVulnReadStmt"

/-- The emitted 13.0.0 body from the selected guard and read. -/
private def jpegPatchedProgram (g : SExpr) (r : SStmt) : Program :=
  { funcs := [{ name := "ImagingJpegDecodeSlice"
                ret := .int
                params := [("state", jpegCodecTy13)]
                body := .seq (.decl "context" jpegContextTy jpegContextInit13)
                  (.seq (.decl "ok" .int (.undef .int))
                    (.seq (.ite g jpegErrorRow .skip) r)) }] }

/-- The emitted 12.3.0 body from the selected read. -/
private def jpegVulnerableProgram (r : SStmt) : Program :=
  { funcs := [{ name := "ImagingJpegDecodeSliceVulnerable"
                ret := .int
                params := [("state", jpegCodecTy12)]
                body := .seq (.decl "context" jpegContextTy jpegContextInit12)
                  (.seq (.decl "ok" .int (.undef .int)) r) }] }

/-! ## The elaboration command -/

private def jpegAddProgramDef (nm : String) (p : Program) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  liftCoreM <| addDecl (.defnDecl
    { name := ns.str nm, levelParams := [],
      type := mkConst ``Sealean.C.Source.Program,
      value := Sealean.C.Source.emitProgramExpr p, hints := .abbrev, safety := .safe })

private def jpegElabString (stx : Syntax) : CommandElabM String := liftTermElabM do
  let e ← Term.elabTerm stx none
  let e ← instantiateMVars e
  match e with
  | .lit (.strVal s) => pure s
  | _ => throwError "jpegGuardProgram: argument is not a string literal"

private def jpegOrThrow (what : String) {α : Type} (r : Except String α) :
    CommandElabM α :=
  match r with
  | .ok v => pure v
  | .error e => throwError "jpegGuardProgram ({what}): {e}"

private def jpegRequireRefusal (what : String) {α : Type} (r : Except String α) :
    CommandElabM Unit :=
  match r with
  | .error _ => pure ()
  | .ok _ => throwError "jpegGuardProgram: the control '{what}' was accepted"

/-- Emit the two guarded-read slices from the pinned bytes, and check at
elaboration time that the reader is data-dependent: a comment-only edit leaves
the program unchanged, a changed guard token and a changed read count change
it, and a projection missing an anchor (or carrying the guard it must not) is
refused. -/
elab "jpegGuardProgram " "(" src13:term ")" "(" src12:term ")" : command => do
  let s13 ← jpegElabString src13
  let s12 ← jpegElabString src12
  let (g13, r13) ← jpegOrThrow "c/pillow/jpegdecode_13.c" (jpegPatchedParts s13)
  let _ ← jpegOrThrow "c/pillow/jpegdecode_13.c" (jpegPinnedPatched g13 r13)
  let r12 ← jpegOrThrow "c/pillow/jpegdecode_12.c" (jpegVulnerableParts s12)
  let _ ← jpegOrThrow "c/pillow/jpegdecode_12.c" (jpegPinnedVulnerable r12)
  let prog13 := jpegPatchedProgram g13 r13
  let prog12 := jpegVulnerableProgram r12
  -- A comment-only edit must leave the emitted patched program unchanged.
  let noiseSrc := s13 ++ "\n/* jpegGuardProgram control: comment only */\n"
  let (gNoise, rNoise) ←
    jpegOrThrow "comment-only control" (jpegPatchedParts noiseSrc)
  let noiseProg := jpegPatchedProgram gNoise rNoise
  unless decide (prog13 = noiseProg) do
    throwError "jpegGuardProgram: a comment-only edit changed the emitted program"
  -- Replacing the guard's `state->xsize` with `state->bytes` must change it,
  -- and the mutated comparison must read the codec state's bytes field.
  let mutGuardSrc := s13.replace "(JDIMENSION)state->xsize" "(JDIMENSION)state->bytes"
  if mutGuardSrc = s13 then
    throwError "jpegGuardProgram: the guard mutation did not apply"
  let (gMut, rMut) ←
    jpegOrThrow "guard mutation" (jpegPatchedParts mutGuardSrc)
  let mutGuardProg := jpegPatchedProgram gMut rMut
  unless decide (prog13 ≠ mutGuardProg) do
    throwError "jpegGuardProgram: a changed guard token did not change the emitted program"
  let offsetOk := match gMut with
    | .lor (.cmp .gt _ (.cast (.fieldLoad _ "bytes" 52 _) _)) _ => true
    | _ => false
  unless offsetOk do
    throwError "jpegGuardProgram: the mutated guard does not read state->bytes at offset 52"
  -- Changing the read count from 1 to 2 must change the vulnerable program.
  let mutReadSrc := s12.replace "&state->buffer, 1)" "&state->buffer, 2)"
  if mutReadSrc = s12 then
    throwError "jpegGuardProgram: the read mutation did not apply"
  let rMutVuln ←
    jpegOrThrow "read mutation" (jpegVulnerableParts mutReadSrc)
  let mutReadProg := jpegVulnerableProgram rMutVuln
  unless decide (prog12 ≠ mutReadProg) do
    throwError "jpegGuardProgram: a changed read count did not change the emitted program"
  -- Refusals: a missing guard anchor, a missing read anchor, a second read
  -- definition, and the guard the 12.3.0 projection must not contain.
  jpegRequireRefusal "missing guard anchor"
    (jpegPatchedParts (s13.replace jpegGuardStart "context->cinfo.output_width"))
  jpegRequireRefusal "missing read anchor"
    (jpegPatchedParts (s13.replace jpegPinnedReadLine ""))
  jpegRequireRefusal "second read definition"
    (jpegPatchedParts (s13 ++ "\n" ++ jpegPinnedReadLine ++ "\n"))
  jpegRequireRefusal "guard present in the 12.3.0 projection"
    (jpegVulnerableParts (s12 ++ "\n" ++ jpegGuardStart ++ "\n"))
  jpegAddProgramDef "jpegPatchedProg" prog13
  jpegAddProgramDef "jpegVulnerableProg" prog12
  jpegAddProgramDef "jpegPatchedMutantProg" mutGuardProg
  jpegAddProgramDef "jpegVulnerableMutantProg" mutReadProg
  logInfo "jpegGuardProgram: control OK (pinned guard and read emitted; comment-only edit agrees; changed guard and read tokens are distinguished; missing anchors and a present 12.3.0 guard are refused)"

jpegGuardProgram
  (include_str "../../../c/pillow/jpegdecode_13.c")
  (include_str "../../../c/pillow/jpegdecode_12.c")

/-! ## The witness memories -/

/-- A store that returns the initial heap if it faults; the witness stores
below are at aligned, in-bounds offsets in writable fresh blocks. -/
private def jpegStore (m : Mem) (c : Chunk) (b : Block) (o : Offset) (v : Val) : Mem :=
  match m.store c b o v with
  | .ok m' => m'
  | .error _ => m

/-- The two-block witness heap for a reported output width: block 1 is the
1080-byte `JPEGSTATE` (`output_width` at 152, `output_components` at 164), and
block 2 is the 88-byte codec state (`xsize` 600 and `bytes` 600 at 24 and 52,
and pointer fragments to block 1 at 56, 64 and 72, so one heap serves both the
13.0.0 and the 12.3.0 codec-state layouts). -/
private def jpegWitnessMem (outputWidth : Nat) : Mem :=
  let (stateMem, _) := Mem.alloc Mem.empty 1080
  let (codecMem, _) := Mem.alloc stateMem 88
  let codecMem := jpegStore codecMem .i32 2 24 (.int 600)
  let codecMem := jpegStore codecMem .i32 2 52 (.int 600)
  let codecMem := jpegStore codecMem .ptr 2 56 (.ptr 1 0)
  let codecMem := jpegStore codecMem .ptr 2 64 (.ptr 1 0)
  let codecMem := jpegStore codecMem .ptr 2 72 (.ptr 1 0)
  let stateMem := jpegStore codecMem .u32 1 152 (.int (outputWidth : Int))
  jpegStore stateMem .i32 1 164 (.int 1)

/-- The SOF3 witness: a 1200-pixel output width, one component, a 600-byte row
buffer (`docs/planning/pillow-source-pin.md` §10). -/
def jpegSof3Mem : Mem := jpegWitnessMem 1200

/-- The passing witness: a 600-pixel output width, one component, a 600-byte
row buffer. -/
def jpegPassMem : Mem := jpegWitnessMem 600

/-! ## Arithmetic, conversion and load facts -/

/-- A natural below `2^w` is its own canonical `w`-bit word. -/
private theorem jpeg_emod (w a : Nat) (h : a < 2 ^ w) :
    (a : Int) % (2 : Int) ^ w = (a : Int) := by
  have h' : (a : Int) < ((2 ^ w : Nat) : Int) := Int.ofNat_lt.mpr h
  exact Int.emod_eq_of_lt (Int.natCast_nonneg a) h'

private theorem jpeg_norm (w a : Nat) (h : a < 2 ^ w) :
    Val.normalize w (a : Int) = (a : Int) := jpeg_emod w a h

private theorem jpeg_signedValue_of (w : Nat) (x : Int) (hx : Val.normalize w x = x)
    (hb : x < (2 : Int) ^ (w - 1)) :
    Val.signedValue w x = x := by
  unfold Val.signedValue
  dsimp only
  rw [hx]
  by_cases hc : x < (2 : Int) ^ (w - 1)
  · rw [ite_eq_left hc]
  · exact absurd hb hc

private theorem jpeg_interpret_i32 (q : Nat) (hq : q < 2 ^ 31) :
    Ty.interpret .i32 (q : Int) = (q : Int) := by
  have h32 : q < 2 ^ 32 := by omega
  have hnorm : Val.normalize 32 (q : Int) = (q : Int) := jpeg_norm 32 q h32
  have hb : (q : Int) < (2 : Int) ^ (32 - 1) := by
    have h2 : (q : Int) < ((2 ^ 31 : Nat) : Int) := Int.ofNat_lt.mpr hq
    have h3 : ((2 ^ 31 : Nat) : Int) = (2 : Int) ^ (32 - 1) := by
      rw [show (32 - 1) = 31 from rfl]; exact Int.natCast_pow 2 31
    rwa [h3] at h2
  unfold Ty.interpret
  simp only [Ty.isSigned, Ty.bitWidth, reduceIte]
  exact jpeg_signedValue_of 32 (q : Int) hnorm hb

private theorem jpeg_interpret_u32 (q : Nat) (hq : q < 2 ^ 32) :
    Ty.interpret .u32 (q : Int) = (q : Int) := by
  unfold Ty.interpret
  simp only [Ty.isSigned, Ty.bitWidth]
  exact jpeg_norm 32 q hq

private theorem jpeg_interpret_u64 (q : Nat) (hq : q < 2 ^ 64) :
    Ty.interpret .u64 (q : Int) = (q : Int) := by
  unfold Ty.interpret
  simp only [Ty.isSigned, Ty.bitWidth]
  exact jpeg_norm 64 q hq

/-- An integer cast whose source and target both preserve the operand. -/
private theorem jpeg_cast_int {src dst : Ty} {x : Int} (hbool : dst ≠ .bool)
    (hint : dst.isInteger = true) (hsrc : Ty.interpret src x = x)
    (hn : Val.normalize dst.bitWidth x = x) :
    Val.cast src dst (.int x) = .ok (.int x) := by
  have hform : Val.cast src dst (.int x)
      = .ok (.int (Val.normalize dst.bitWidth (Ty.interpret src x))) := by
    unfold Val.cast
    simp only [hint, reduceIte]
    rw [ite_eq_right hbool]
  rw [hform, hsrc, hn]

/-- The stored output width of the SOF3 witness. -/
private theorem jpegSof3_load_ow :
    jpegSof3Mem.load .u32 1 152 = .ok (.int (1200 : Int)) := rfl

private theorem jpegSof3_load_oc :
    jpegSof3Mem.load .i32 1 164 = .ok (.int (1 : Int)) := rfl

private theorem jpegSof3_load_xs :
    jpegSof3Mem.load .i32 2 24 = .ok (.int (600 : Int)) := rfl

private theorem jpegSof3_load_by :
    jpegSof3Mem.load .i32 2 52 = .ok (.int (600 : Int)) := rfl

private theorem jpegSof3_load_ctx13 :
    jpegSof3Mem.load .ptr 2 72 = .ok (.ptr 1 0) := rfl

private theorem jpegPass_load_ow :
    jpegPassMem.load .u32 1 152 = .ok (.int (600 : Int)) := rfl

private theorem jpegPass_load_oc :
    jpegPassMem.load .i32 1 164 = .ok (.int (1 : Int)) := rfl

private theorem jpegPass_load_xs :
    jpegPassMem.load .i32 2 24 = .ok (.int (600 : Int)) := rfl

private theorem jpegPass_load_by :
    jpegPassMem.load .i32 2 52 = .ok (.int (600 : Int)) := rfl

private theorem jpegPass_load_ctx13 :
    jpegPassMem.load .ptr 2 72 = .ok (.ptr 1 0) := rfl

/-- The witness environment binds the codec-state pointer. -/
private theorem jpegWitness_env_state :
    Sealean.C.Source.bindParams jpegPatchedFunc.params [.ptr 2 0] "state" = some (.ptr 2 0) := by
  simp [jpegPatchedFunc, Sealean.C.Source.bindParams]

/-! ## Expression-evaluation lemmas for the emitted guard -/

/-- A cast's evaluation is the value's conversion. -/
private theorem jpeg_evalExpr_cast {env : Env} {m : Mem} {a : SExpr} {t : STy} {v : Val}
    (ha : Sealean.C.Source.evalExpr env m a = .ok v) :
    Sealean.C.Source.evalExpr env m (.cast a t) = castVal a.ty t v := by
  simp [Sealean.C.Source.evalExpr, ha]

/-- A comparison's evaluation, at its common operand type. -/
private theorem jpeg_evalExpr_cmp {env : Env} {m : Mem} {op : SCmpOp}
    {a b : SExpr} {tc : STy} {va vb : Val}
    (hc : STy.usualConversion a.ty b.ty = some tc)
    (ha : Sealean.C.Source.evalExpr env m a = .ok va) (hb : Sealean.C.Source.evalExpr env m b = .ok vb) :
    Sealean.C.Source.evalExpr env m (.cmp op a b) =
      (match castVal a.ty tc va, castVal b.ty tc vb with
       | .ok va', .ok vb' => Val.compare tc.target (cmpOpToVal op) va' vb'
       | .error f, _ => .error f
       | _, .error f => .error f) := by
  simp [Sealean.C.Source.evalExpr, hc, ha, hb]
  rfl

/-- An arithmetic node's evaluation, at the operation's type. -/
private theorem jpeg_evalExpr_arith {env : Env} {m : Mem} {op : SArithOp}
    {a b : SExpr} {t : STy} {va vb : Val}
    (ha : Sealean.C.Source.evalExpr env m a = .ok va) (hb : Sealean.C.Source.evalExpr env m b = .ok vb) :
    Sealean.C.Source.evalExpr env m (.arith op a b t) =
      (match castVal a.ty t va, castVal b.ty t vb with
       | .ok va', .ok vb' => Val.arith t.target (arithOpToVal op) va' vb'
       | .error f, _ => .error f
       | _, .error f => .error f) := by
  simp [Sealean.C.Source.evalExpr, ha, hb]
  rfl

/-- A cast between integer types that both preserve the operand. -/
private theorem jpeg_cast_val_int {src dst : STy} {x : Int} (hbool : dst.target ≠ .bool)
    (hint : dst.target.isInteger = true) (hsrc : Ty.interpret src.target x = x)
    (hn : Val.normalize dst.target.bitWidth x = x) :
    castVal src dst (.int x) = .ok (.int x) := by
  have hp : dst.isPointer = false := by
    cases dst <;> simp [STy.isPointer, STy.target, Ty.isInteger] at hint ⊢
  cases dst <;> simp [STy.isPointer, castVal] at hp ⊢
  all_goals exact jpeg_cast_int hbool hint hsrc hn

private theorem jpeg_eval_output_width (env : Env) (m : Mem) (j : Block)
    (outputWidth : UInt32)
    (hcontext : env "context" = some (.ptr j 0))
    (how : m.load .u32 j 152 = .ok (.int (outputWidth.toNat : Int))) :
    Sealean.C.Source.evalExpr env m jpegOutputWidth = .ok (.int (outputWidth.toNat : Int)) := by
  simp [jpegOutputWidth, jpegCinfo, Sealean.C.Source.evalExpr, hcontext, how, STy.target, Chunk.ofTy?]

private theorem jpeg_eval_output_components (env : Env) (m : Mem) (j : Block)
    (components : Nat)
    (hcontext : env "context" = some (.ptr j 0))
    (hoc : m.load .i32 j 164 = .ok (.int (components : Int))) :
    Sealean.C.Source.evalExpr env m jpegOutputComponents = .ok (.int (components : Int)) := by
  simp [jpegOutputComponents, jpegCinfo, Sealean.C.Source.evalExpr, hcontext, hoc, STy.target, Chunk.ofTy?]

private theorem jpeg_eval_xsize13 (env : Env) (m : Mem) (st : Block) (xsize : Nat)
    (hstate : env "state" = some (.ptr st 0))
    (hxs : m.load .i32 st 24 = .ok (.int (xsize : Int))) :
    Sealean.C.Source.evalExpr env m jpegXsize13 = .ok (.int (xsize : Int)) := by
  simp [jpegXsize13, Sealean.C.Source.evalExpr, hstate, hxs, STy.target, Chunk.ofTy?]

private theorem jpeg_eval_bytes13 (env : Env) (m : Mem) (st : Block) (bytes : Nat)
    (hstate : env "state" = some (.ptr st 0))
    (hby : m.load .i32 st 52 = .ok (.int (bytes : Int))) :
    Sealean.C.Source.evalExpr env m jpegBytes13 = .ok (.int (bytes : Int)) := by
  simp [jpegBytes13, Sealean.C.Source.evalExpr, hstate, hby, STy.target, Chunk.ofTy?]

/-- `>` on two canonical `u32` values. -/
private theorem jpeg_compare_u32_gt (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    Val.compare .u32 .gt (.int (x : Int)) (.int (y : Int)) =
      .ok (.int (if decide (x > y) then 1 else 0)) := by
  simp [Val.compare, jpeg_interpret_u32 x hx, jpeg_interpret_u32 y hy, Int.ofNat_lt]

/-- `>` on two canonical `u64` values. -/
private theorem jpeg_compare_u64_gt (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Val.compare .u64 .gt (.int (x : Int)) (.int (y : Int)) =
      .ok (.int (if decide (x > y) then 1 else 0)) := by
  simp [Val.compare, jpeg_interpret_u64 x hx, jpeg_interpret_u64 y hy, Int.ofNat_lt]

/-- `uint64_t` multiplication of two in-range operands whose product fits. -/
private theorem jpeg_arith_mul_u64 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (hxy : x * y < 2 ^ 64) :
    Val.arith .u64 .mul (.int (x : Int)) (.int (y : Int)) =
      .ok (.int ((x * y : Nat) : Int)) := by
  have hnorm : Val.normalize 64 ((x : Int) * (y : Int)) = ((x * y : Nat) : Int) :=
    jpeg_norm 64 (x * y) hxy
  simp [Val.arith, jpeg_interpret_u64 x hx, jpeg_interpret_u64 y hy, Val.ofSigned,
    Ty.isSigned, Ty.bitWidth, hnorm]

private theorem jpeg_eval_context13 (env : Env) (m : Mem) (st j : Block)
    (hstate : env "state" = some (.ptr st 0))
    (hload : m.load .ptr st 72 = .ok (.ptr j 0)) :
    Sealean.C.Source.evalExpr env m jpegContextInit13 = .ok (.ptr j 0) := by
  have hinner : Sealean.C.Source.evalExpr env m
      (.fieldLoad (.var "state" jpegCodecTy13) "context" 72 (.ptr .void)) =
      .ok (.ptr j 0) := by
    simp [Sealean.C.Source.evalExpr, hstate, hload, STy.target, Chunk.ofTy?]
  simp only [jpegContextInit13]
  rw [jpeg_evalExpr_cast hinner]
  simp [castVal, Val.cast, jpegContextInit13, SExpr.ty, jpegContextTy, STy.target,
    Ty.isPointer]

private theorem jpeg_cast_context13 (j : Block) :
    castVal jpegContextInit13.ty jpegContextTy (.ptr j 0) = .ok (.ptr j 0) := by
  simp [castVal, Val.cast, jpegContextInit13, SExpr.ty, jpegContextTy, STy.target,
    Ty.isPointer]

/-- An `int`-valued condition's evaluation is its truth value. -/
private theorem jpeg_cond_of_eval {env : Env} {m : Mem} {e : SExpr} {b : Bool}
    (h : Sealean.C.Source.evalExpr env m e = .ok (.int (if b then 1 else 0))) :
    Sealean.C.Source.evalCond env m e = .ok b := by
  unfold Sealean.C.Source.evalCond
  rw [h]
  cases b <;> rfl

/-- The disjunction of two conditions. -/
private theorem jpeg_cond_or {env : Env} {m : Mem} {a b : SExpr} {x y : Bool}
    (ha : Sealean.C.Source.evalCond env m a = .ok x) (hb : Sealean.C.Source.evalCond env m b = .ok y) :
    Sealean.C.Source.evalCond env m (.lor a b) = .ok (x || y) := by
  obtain ⟨va, hva, htva⟩ : ∃ va, Sealean.C.Source.evalExpr env m a = .ok va ∧ Val.truthy va = .ok x := by
    unfold Sealean.C.Source.evalCond at ha
    cases h : Sealean.C.Source.evalExpr env m a with
    | error f => simp [h] at ha
    | ok va => exact ⟨va, rfl, by simpa [h] using ha⟩
  obtain ⟨vb, hvb, htvb⟩ : ∃ vb, Sealean.C.Source.evalExpr env m b = .ok vb ∧ Val.truthy vb = .ok y := by
    unfold Sealean.C.Source.evalCond at hb
    cases h : Sealean.C.Source.evalExpr env m b with
    | error f => simp [h] at hb
    | ok vb => exact ⟨vb, rfl, by simpa [h] using hb⟩
  cases x <;> cases y <;>
    simp [Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr, hva, htva, hvb, htvb] <;> rfl

/-- Two decidable disjuncts, decided one at a time. -/
private theorem jpeg_decide_or (p q : Prop) [Decidable p] [Decidable q] :
    (decide p || decide q) = decide (p ∨ q) := by
  by_cases hp : p
  · rw [decide_eq_true hp, decide_eq_true (Or.inl hp)]
    rfl
  · rw [decide_eq_false hp]
    by_cases hq : q
    · rw [decide_eq_true hq, decide_eq_true (Or.inr hq)]
      rfl
    · rw [decide_eq_false hq, decide_eq_false (fun h => h.elim hp hq)]
      rfl

/-! ## The statements -/

theorem jpegPatched_typed_check : checkProgram jpegPatchedProg = true := by
  decide

theorem jpegPatched_typed : ProgramTyping jpegPatchedProg :=
  checkProgram_sound jpegPatchedProg jpegPatched_typed_check

theorem jpegPatched_body_eq :
    bodyOf jpegPatchedProg "ImagingJpegDecodeSlice" = jpegPatchedBody := by
  decide

theorem jpegPatched_lookup :
    jpegPatchedProg.lookup "ImagingJpegDecodeSlice" = some jpegPatchedFunc := by
  decide

theorem jpegVulnerable_typed_check : checkProgram jpegVulnerableProg = true := by
  decide

theorem jpegVulnerable_typed : ProgramTyping jpegVulnerableProg :=
  checkProgram_sound jpegVulnerableProg jpegVulnerable_typed_check

theorem jpegVulnerable_body_eq :
    bodyOf jpegVulnerableProg "ImagingJpegDecodeSliceVulnerable" = jpegVulnerableBody := by
  decide

theorem jpegVulnerable_no_guard :
    hasIte (bodyOf jpegVulnerableProg "ImagingJpegDecodeSliceVulnerable") = false := by
  decide

theorem jpegTyped_not_check : checkProgram jpegIllTypedProg = false := by
  decide

theorem jpegPatched_mutation_sensitive :
    jpegPatchedProg ≠ jpegPatchedMutantProg := by
  decide

theorem jpegVulnerable_mutation_sensitive :
    jpegVulnerableProg ≠ jpegVulnerableMutantProg := by
  decide

theorem jpegStructRegistry :
    structInfo "JPEGSTATE" = some (1080, 8, jpegStateFields) ∧
      structInfo "jpeg_decompress_struct" = some (632, 8, jpegDecompressFields) ∧
      structInfo "ImagingCodecStateInstance130" = some (88, 8, jpegCodecFields130) ∧
      structInfo "ImagingCodecStateInstance123" = some (80, 8, jpegCodecFields123) ∧
      layoutOK 1080 8 jpegStateFields = true ∧
      layoutOK 632 8 jpegDecompressFields = true ∧
      layoutOK 88 8 jpegCodecFields130 = true ∧
      layoutOK 80 8 jpegCodecFields123 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem jpegDestroyCall_typed :
    checkStmt jpegPatchedProg .int jpegSliceEnv jpegDestroyStmt = some jpegSliceEnv := by
  decide

theorem jpegGuardCond_eval
    (env : Env) (m : Mem) (st j : Block)
    (outputWidth : UInt32) (components xsize bytes : Nat)
    (hx : xsize ≤ intMax) (hb : bytes ≤ intMax) (hc : components ≤ intMax)
    (hstate : env "state" = some (.ptr st 0))
    (hcontext : env "context" = some (.ptr j 0))
    (how : m.load .u32 j 152 = .ok (.int (outputWidth.toNat : Int)))
    (hoc : m.load .i32 j 164 = .ok (.int (components : Int)))
    (hxs : m.load .i32 st 24 = .ok (.int (xsize : Int)))
    (hby : m.load .i32 st 52 = .ok (.int (bytes : Int))) :
    Sealean.C.Source.evalCond env m jpegGuardCond =
      .ok (decide (guardFires xsize bytes outputWidth components)) := by
  have hw32 : outputWidth.toNat < 2 ^ 32 := outputWidth.toNat_lt_size
  have hw64 : outputWidth.toNat < 2 ^ 64 := by omega
  have hx31 : xsize < 2 ^ 31 := by have := hx; unfold intMax at this; omega
  have hx32 : xsize < 2 ^ 32 := by omega
  have hb31 : bytes < 2 ^ 31 := by have := hb; unfold intMax at this; omega
  have hb64 : bytes < 2 ^ 64 := by omega
  have hc31 : components < 2 ^ 31 := by have := hc; unfold intMax at this; omega
  have hc64 : components < 2 ^ 64 := by omega
  have hprod : components * outputWidth.toNat < 2 ^ 64 := by
    have hle : components * outputWidth.toNat ≤ intMax * (2 ^ 32 - 1) :=
      Nat.mul_le_mul hc (by omega)
    have hlt : intMax * (2 ^ 32 - 1) < 2 ^ 64 := by decide
    omega
  have howE := jpeg_eval_output_width env m j outputWidth hcontext how
  have hocE := jpeg_eval_output_components env m j components hcontext hoc
  have hxsE := jpeg_eval_xsize13 env m st xsize hstate hxs
  have hbyE := jpeg_eval_bytes13 env m st bytes hstate hby
  have hxcastE : Sealean.C.Source.evalExpr env m (.cast jpegXsize13 .u32) = .ok (.int (xsize : Int)) := by
    rw [jpeg_evalExpr_cast hxsE]
    exact jpeg_cast_val_int (by decide) (by decide)
      (jpeg_interpret_i32 xsize hx31) (jpeg_norm 32 xsize hx32)
  have hcompcastE : Sealean.C.Source.evalExpr env m (.cast jpegOutputComponents .u64) =
      .ok (.int (components : Int)) := by
    rw [jpeg_evalExpr_cast hocE]
    exact jpeg_cast_val_int (by decide) (by decide)
      (jpeg_interpret_i32 components hc31) (jpeg_norm 64 components hc64)
  have hbycastE : Sealean.C.Source.evalExpr env m (.cast jpegBytes13 .u64) = .ok (.int (bytes : Int)) := by
    rw [jpeg_evalExpr_cast hbyE]
    exact jpeg_cast_val_int (by decide) (by decide)
      (jpeg_interpret_i32 bytes hb31) (jpeg_norm 64 bytes hb64)
  have hA : Sealean.C.Source.evalExpr env m (.cmp .gt jpegOutputWidth (.cast jpegXsize13 .u32)) =
      .ok (.int (if decide (outputWidth.toNat > xsize) then 1 else 0)) := by
    have huc : STy.usualConversion jpegOutputWidth.ty (SExpr.cast jpegXsize13 .u32).ty =
        some .u32 := rfl
    have hca : castVal jpegOutputWidth.ty .u32 (.int (outputWidth.toNat : Int)) =
        .ok (.int (outputWidth.toNat : Int)) :=
      jpeg_cast_val_int (by decide) (by decide)
        (jpeg_interpret_u32 outputWidth.toNat hw32) (jpeg_norm 32 outputWidth.toNat hw32)
    have hcb : castVal (SExpr.cast jpegXsize13 .u32).ty .u32 (.int (xsize : Int)) =
        .ok (.int (xsize : Int)) :=
      jpeg_cast_val_int (by decide) (by decide)
        (jpeg_interpret_u32 xsize hx32) (jpeg_norm 32 xsize hx32)
    rw [jpeg_evalExpr_cmp huc howE hxcastE, hca, hcb]
    simp only [cmpOpToVal, STy.target]
    exact jpeg_compare_u32_gt outputWidth.toNat xsize hw32 hx32
  have hprodE : Sealean.C.Source.evalExpr env m
      (.arith .mul (.cast jpegOutputComponents .u64) jpegOutputWidth .u64) =
      .ok (.int (components * outputWidth.toNat : Nat)) := by
    have hca : castVal (SExpr.cast jpegOutputComponents .u64).ty .u64 (.int (components : Int)) =
        .ok (.int (components : Int)) :=
      jpeg_cast_val_int (by decide) (by decide)
        (jpeg_interpret_u64 components hc64) (jpeg_norm 64 components hc64)
    have hcb : castVal jpegOutputWidth.ty .u64 (.int (outputWidth.toNat : Int)) =
        .ok (.int (outputWidth.toNat : Int)) :=
      jpeg_cast_val_int (by decide) (by decide)
        (jpeg_interpret_u32 outputWidth.toNat hw32) (jpeg_norm 64 outputWidth.toNat hw64)
    rw [jpeg_evalExpr_arith hcompcastE howE, hca, hcb]
    simp only [arithOpToVal, STy.target]
    exact jpeg_arith_mul_u64 components outputWidth.toNat hc64 hw64 hprod
  have hB : Sealean.C.Source.evalExpr env m
      (.cmp .gt (.arith .mul (.cast jpegOutputComponents .u64) jpegOutputWidth .u64)
        (.cast jpegBytes13 .u64)) =
      .ok (.int (if decide (components * outputWidth.toNat > bytes) then 1 else 0)) := by
    have huc : STy.usualConversion
        (SExpr.arith .mul (SExpr.cast jpegOutputComponents .u64) jpegOutputWidth .u64).ty
        (SExpr.cast jpegBytes13 .u64).ty = some .u64 := rfl
    have hca : castVal
        (SExpr.arith .mul (SExpr.cast jpegOutputComponents .u64) jpegOutputWidth .u64).ty .u64
        (.int (components * outputWidth.toNat : Nat)) =
        .ok (.int (components * outputWidth.toNat : Nat)) :=
      jpeg_cast_val_int (by decide) (by decide)
        (jpeg_interpret_u64 (components * outputWidth.toNat) hprod)
        (jpeg_norm 64 (components * outputWidth.toNat) hprod)
    have hcb : castVal (SExpr.cast jpegBytes13 .u64).ty .u64 (.int (bytes : Int)) =
        .ok (.int (bytes : Int)) :=
      jpeg_cast_val_int (by decide) (by decide)
        (jpeg_interpret_u64 bytes hb64) (jpeg_norm 64 bytes hb64)
    rw [jpeg_evalExpr_cmp huc hprodE hbycastE, hca, hcb]
    simp only [cmpOpToVal, STy.target]
    exact jpeg_compare_u64_gt (components * outputWidth.toNat) bytes hprod hb64
  have hleft : Sealean.C.Source.evalCond env m (.cmp .gt jpegOutputWidth (.cast jpegXsize13 .u32)) =
      .ok (decide (outputWidth.toNat > xsize)) := jpeg_cond_of_eval hA
  have hright : Sealean.C.Source.evalCond env m
      (.cmp .gt (.arith .mul (.cast jpegOutputComponents .u64) jpegOutputWidth .u64)
        (.cast jpegBytes13 .u64)) =
      .ok (decide (components * outputWidth.toNat > bytes)) := jpeg_cond_of_eval hB
  have hor : Sealean.C.Source.evalCond env m jpegGuardCond =
      .ok (decide (outputWidth.toNat > xsize) ||
        decide (components * outputWidth.toNat > bytes)) := by
    unfold jpegGuardCond
    exact jpeg_cond_or hleft hright
  rw [hor]
  have hg : decide (guardFires xsize bytes outputWidth components) =
      decide (outputWidth.toNat > xsize ∨ components * outputWidth.toNat > bytes) :=
    decide_eq_decide.mpr (guardFires_iff_nat xsize bytes components outputWidth hx hb hc)
  rw [hg, ← jpeg_decide_or]

theorem jpegErrorValue_signed :
    Ty.interpret .i32 (Val.normalize 32 (-1)) = -1 := by
  decide

theorem jpegPatched_guard_fires_returns_error
    (env : Env) (m : Mem) (st j : Block)
    (outputWidth : UInt32) (components xsize bytes : Nat)
    (hx : xsize ≤ intMax) (hb : bytes ≤ intMax) (hc : components ≤ intMax)
    (hstate : env "state" = some (.ptr st 0))
    (hcontextLoad : m.load .ptr st 72 = .ok (.ptr j 0))
    (how : m.load .u32 j 152 = .ok (.int (outputWidth.toNat : Int)))
    (hoc : m.load .i32 j 164 = .ok (.int (components : Int)))
    (hxs : m.load .i32 st 24 = .ok (.int (xsize : Int)))
    (hby : m.load .i32 st 52 = .ok (.int (bytes : Int)))
    (hg : guardFires xsize bytes outputWidth components) :
    SHaltsTo ⟨env, m, jpegPatchedProg, .int, jpegPatchedBody, .stop⟩
      (.ret (.int (Val.normalize 32 (-1))) m) ∧
      Ty.interpret .i32 (Val.normalize 32 (-1)) = -1 ∧
      hasExtern "jpeg_read_scanlines" jpegErrorRow = false := by
  let env1 : Env := Env.update env "context" (.ptr j 0)
  let env2 : Env := Env.update env1 "ok" .undef
  have hctxE := jpeg_eval_context13 env m st j hstate hcontextLoad
  have hctxCast := jpeg_cast_context13 j
  have hstate2 : env2 "state" = some (.ptr st 0) := by
    simp [env2, env1, Env.update, hstate]
  have hcontext2 : env2 "context" = some (.ptr j 0) := by
    simp [env2, env1, Env.update]
  have hguardTrue : Sealean.C.Source.evalCond env2 m jpegGuardCond = .ok true := by
    rw [jpegGuardCond_eval env2 m st j outputWidth components xsize bytes
      hx hb hc hstate2 hcontext2 how hoc hxs hby, decide_eq_true hg]
  have herr : Sealean.C.Source.evalExpr env2 m jpegMinusOne = .ok (.int (Val.normalize 32 (-1))) := by
    rfl
  have herrCast : castVal jpegMinusOne.ty .int (.int (Val.normalize 32 (-1))) =
      .ok (.int (Val.normalize 32 (-1))) := by
    rfl
  refine ⟨?_, jpegErrorValue_signed, by decide⟩
  exact SHaltsTo.ret
    (SRunN.step (SStep.seqStep)
      (SRunN.step (SStep.declOk (v := .ptr j 0) (v' := .ptr j 0)
          hctxE hctxCast SResume.seq)
        (SRunN.step (SStep.seqStep)
          (SRunN.step (SStep.declOk (v := .undef) (v' := .undef) rfl rfl SResume.seq)
            (SRunN.step (SStep.seqStep)
              (SRunN.step (SStep.iteTrue hguardTrue)
                (SRunN.ret (SStep.retSome (v := .int (Val.normalize 32 (-1)))
                  (v' := .int (Val.normalize 32 (-1))) herr herrCast
                  (SResumeRet.seq (SResumeRet.stop _))))))))))

theorem jpegPatched_guard_passes_reaches_read
    (env : Env) (m : Mem) (st j : Block)
    (outputWidth : UInt32) (components xsize bytes : Nat) (bits : Nat)
    (hx : xsize ≤ intMax) (hb : bytes ≤ intMax) (hc : components ≤ intMax)
    (hbuf : RowBuffer bits xsize bytes)
    (hstate : env "state" = some (.ptr st 0))
    (hcontextLoad : m.load .ptr st 72 = .ok (.ptr j 0))
    (how : m.load .u32 j 152 = .ok (.int (outputWidth.toNat : Int)))
    (hoc : m.load .i32 j 164 = .ok (.int (components : Int)))
    (hxs : m.load .i32 st 24 = .ok (.int (xsize : Int)))
    (hby : m.load .i32 st 52 = .ok (.int (bytes : Int)))
    (hg : ¬ guardFires xsize bytes outputWidth components) :
    SRunN ⟨env, m, jpegPatchedProg, .int, jpegPatchedBody, .stop⟩ 7
      (.step ⟨Env.update (Env.update env "context" (.ptr j 0)) "ok" .undef,
        m, jpegPatchedProg, .int, jpegReadStmt, .stop⟩) ∧
      (ScanlineRead.success outputWidth.toNat components).written ≤ bytes ∧
      (ScanlineRead.success outputWidth.toNat components).written ≤
        rowBytes bits xsize := by
  let env1 : Env := Env.update env "context" (.ptr j 0)
  let env2 : Env := Env.update env1 "ok" .undef
  have hctxE := jpeg_eval_context13 env m st j hstate hcontextLoad
  have hctxCast := jpeg_cast_context13 j
  have hstate2 : env2 "state" = some (.ptr st 0) := by
    simp [env2, env1, Env.update, hstate]
  have hcontext2 : env2 "context" = some (.ptr j 0) := by
    simp [env2, env1, Env.update]
  have hguardFalse : Sealean.C.Source.evalCond env2 m jpegGuardCond = .ok false := by
    rw [jpegGuardCond_eval env2 m st j outputWidth components xsize bytes
      hx hb hc hstate2 hcontext2 how hoc hxs hby, decide_eq_false hg]
  refine ⟨?_, guard_pass_scanline_fits xsize bytes outputWidth components hc hg, ?_⟩
  · exact SRunN.step (SStep.seqStep)
      (SRunN.step (SStep.declOk (v := .ptr j 0) (v' := .ptr j 0)
          hctxE hctxCast SResume.seq)
        (SRunN.step (SStep.seqStep)
          (SRunN.step (SStep.declOk (v := .undef) (v' := .undef) rfl rfl SResume.seq)
            (SRunN.step (SStep.seqStep)
              (SRunN.step (SStep.iteFalse hguardFalse)
                (SRunN.step (SStep.skipStep SResume.seq) (SRunN.zero _)))))))
  · rw [scanline_writes_extent, Nat.mul_comm]
    exact (guard_pass_fits bits xsize bytes outputWidth components hbuf hc hg).2

theorem sof3_patched_returns_error :
    SHaltsTo (initState jpegPatchedFunc jpegPatchedProg [.ptr 2 0] jpegSof3Mem)
      (.ret (.int (Val.normalize 32 (-1))) jpegSof3Mem) :=
  (jpegPatched_guard_fires_returns_error
    (env := Sealean.C.Source.bindParams jpegPatchedFunc.params [.ptr 2 0])
    (m := jpegSof3Mem) (st := 2) (j := 1)
    (outputWidth := 1200) (components := 1) (xsize := 600) (bytes := 600)
    (by decide) (by decide) (by decide)
    jpegWitness_env_state jpegSof3_load_ctx13 jpegSof3_load_ow jpegSof3_load_oc
    jpegSof3_load_xs jpegSof3_load_by sof3_guard_fires).1

theorem pass_patched_reaches_read :
    SRunN (initState jpegPatchedFunc jpegPatchedProg [.ptr 2 0] jpegPassMem) 7
      (.step ⟨sof3PassEnv, jpegPassMem, jpegPatchedProg, .int, jpegReadStmt,
        .stop⟩) ∧
      (ScanlineRead.success passOutputWidth.toNat 1).written ≤ 600 ∧
      (ScanlineRead.success passOutputWidth.toNat 1).written ≤ rowBytes 8 600 :=
  jpegPatched_guard_passes_reaches_read
    (env := Sealean.C.Source.bindParams jpegPatchedFunc.params [.ptr 2 0])
    (m := jpegPassMem) (st := 2) (j := 1)
    (outputWidth := 600) (components := 1) (xsize := 600) (bytes := 600) (bits := 8)
    (by decide) (by decide) (by decide) pass_rowBuffer
    jpegWitness_env_state jpegPass_load_ctx13 jpegPass_load_ow jpegPass_load_oc
    jpegPass_load_xs jpegPass_load_by pass_guard_passes

theorem sof3_vulnerable_overrun :
    RowBuffer sof3Bits sof3Xsize sof3Bytes ∧
      (ScanlineRead.success sof3OutputWidth.toNat sof3Components).written = 1200 ∧
      SRunN (initState jpegVulnerableFunc jpegVulnerableProg [.ptr 2 0] jpegSof3Mem) 4
        (.step ⟨sof3VulnEnv, jpegSof3Mem, jpegVulnerableProg, .int, jpegVulnReadStmt,
          .stop⟩) ∧
      ¬ jpegReadFits sof3VulnEnv jpegSof3Mem jpegOutputWidth jpegOutputComponents
        jpegBytes12 := by
  refine ⟨sof3_rowBuffer, rfl, ?_, ?_⟩
  · have he0 : Sealean.C.Source.evalExpr (Sealean.C.Source.bindParams jpegVulnerableFunc.params [.ptr 2 0]) jpegSof3Mem
        jpegContextInit12 = .ok (.ptr 1 0) := by
      rfl
    have hcast0 : castVal jpegContextInit12.ty jpegContextTy (.ptr 1 0) =
        .ok (.ptr 1 0) := by
      rfl
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .ptr 1 0) (v' := .ptr 1 0) he0 hcast0 SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .undef) (v' := .undef) rfl rfl SResume.seq
    exact SRunN.zero _
  · intro hf
    obtain ⟨w, c, b, how, hoc, hby, hle⟩ := hf
    have hOW : Sealean.C.Source.evalExpr sof3VulnEnv jpegSof3Mem jpegOutputWidth = .ok (.int (1200 : Int)) := by
      rfl
    have hOC : Sealean.C.Source.evalExpr sof3VulnEnv jpegSof3Mem jpegOutputComponents = .ok (.int (1 : Int)) := by
      rfl
    have hBY : Sealean.C.Source.evalExpr sof3VulnEnv jpegSof3Mem jpegBytes12 = .ok (.int (600 : Int)) := by
      rfl
    rw [hOW] at how
    rw [hOC] at hoc
    rw [hBY] at hby
    have hw : w = 1200 := by
      injection how with h
      injection h with h
      omega
    have hc' : c = 1 := by
      injection hoc with h
      injection h with h
      omega
    have hb' : b = 600 := by
      injection hby with h
      injection h with h
      omega
    subst hw
    subst hc'
    subst hb'
    have hwritten : (ScanlineRead.success 1200 1).written = 1200 := rfl
    rw [hwritten] at hle
    omega

end Sealean.Pillow.Jpeg
