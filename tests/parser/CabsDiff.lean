/-
  Vendored reference decoder for the Cabs JSON fixtures.

  Source: OathTech/cerberus-lean, `lean_frontend/CabsImport.lean`, fork commit
  77229f8463f27c86b9ed1fa8d9cfbd8888b7d070, sha256
  4c4d952aa5a23bb637d8498a6ea8b541fd75ad4853b8a55d530b4204259b8928.
  Copied verbatim through the `CabsImport` namespace and the post-namespace
  `runDigest` helper, except this header and the import block below. The fork
  imports four modules; `Cabs` and `CerbLocation` resolve to the vendored
  `Sealean.C.Frontend.Cabs`, so the imports here are
  `Sealean.C.Frontend.Cabs`, `Lean.Data.Json` and `Std.Data.HashSet`. The
  `CabsImport` namespace, its
  `parseJson : String → Except String (String × translation_unit)`, and the
  `runDigest` helper are unchanged; the file then adds the structural
  comparator, constructor histogram and perturbation code.

  The fork is distributed under the BSD 2-Clause licence, apart from the
  exceptions listed in its THIRD_PARTY_FILES.md:

  Copyright (c) 2011-2022
    Kayvan Memarian
    Victor B. F. Gomes
    Justus Matthiesen
    Peter Sewell
    Kyndylan Nienhuis
    Stella Lau
    Jean Pichon-Pharabod
    Christopher Pulte
    Rodolphe Lepigre
    James Lingard
    Thomas Sewell
    Dhruv Makwana
    Neel Krishnaswami

  All rights reserved.

  Redistribution and use in source and binary forms, with or without
  modification, are permitted provided that the following conditions are met:

  1. Redistributions of source code must retain the above copyright notice, this
     list of conditions and the following disclaimer.

  2. Redistributions in binary form must reproduce the above copyright notice,
     this list of conditions and the following disclaimer in the documentation
     and/or other materials provided with the distribution.

  THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
  AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
  IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
  ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE
  LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
  CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF
  SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
  INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
  CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
  ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
  POSSIBILITY OF SUCH DAMAGE.
-/
/-
  Cabs JSON deserializer: converts JSON (from cerberus --cabs-json) to Cabs types.

  **Strict parser**: every unrecognised tag, missing field, or structural mismatch
  is a hard error with context.  Nothing is silently skipped or dropped.

  Schema (matching backend/lean_export/cabs_json.ml):
  - Nullary constructors: JSON string "Name"
  - Non-nullary constructors: {"tag": "Name", "field1": val, ...}
  - Options: null or value
  - Lists: JSON arrays
  - Tuples: JSON arrays
  - Strings: JSON strings
  - Integers: JSON strings (arbitrary precision)
  - Bools: JSON bools
  - Positions: {"file": S, "line": N, "col": N, "lexing_file": S, "lexing_line": N}
    (1-indexed; "file"/"line" = the SOURCE file and line after cpp's `#line`
    mapping, "col" the column; "lexing_file"/"lexing_line" = the position in the
    preprocessed file the lexer read — `Cerb_position.to_file_lexing`'s
    `pos_fname`/`pos_lnum`; all five REQUIRED, see `jsonToPos`)
  - Locations: tagged (Loc_unknown/Loc_other/Loc_point/Loc_region/Loc_regions)
  - Cursors: tagged (NoCursor/PointCursor/RegionCursor)
  - CN declarations: filtered out by OCaml serializer (never appear in JSON)

  Bridge notes (zero-discrepancy Z2-J-01/J-02, audit §2.15; the bridge is
  fork-side OCaml, backend/lean_export/cabs_json.ml — a fork-drift-manifest
  surface, not touched by the Lean slice):
  - Z2-J-01: `json_of_external_declaration` (cabs_json.ml:669-681) maps the
    CN declaration constructors to `None` and `filter_map`s them away — a
    fail-OPEN shape on the OCaml side. UNREACHABLE in matched mode: plain
    cerberus's C parser emits `EDecl_magic` for `/*@ … @*/` blocks, never
    the `EDecl_*CN` constructors (only the CN frontend produces them). The
    fail-closed remedy (a `failwith` there) is an oracle-surface change for
    Z4/the tray.
  - Z2-J-02 (CORRECTED and FIXED 2026-09-11, semantics-audit repairs D2 —
    finding 3 of `docs/2026-09-11_whole-project-semantics-audit.md`): a C
    string literal (or character constant) with a raw source byte ≥ 0x80 was
    written raw by `json_of_string`, so the JSON was not UTF-8 and
    `IO.FS.readFile` failed ("containing non UTF-8 data"). The earlier note
    called this "a both-fail (EXC(a))" because the oracle's decoder
    (decode.ml:199-200) fails on such bytes — FALSE for every shape that never
    DECODES the bytes: `sizeof("é")` is `Specified(3)` on the oracle (the
    length is the fragment count + 1), so Lean failed where the oracle
    succeeds — a class-(b) bug (VALIDATION.md §1). Fix: the exporter's
    `json_of_bytes` (cabs_json.ml) maps each byte b ≥ 0x80 to the scalar
    U+00b, so the JSON is always valid UTF-8 and every fragment /
    character-constant body arrives here as ONE `Char` per source byte with
    `c.toNat` = the byte — the byte-carrier convention
    (`docs/2026-09-09_batch-diagnostic-bytes-record.md`). `getByteStr`
    REJECTS (fail-closed) any such `Char` with `toNat ≥ 256`, a violation of
    the convention. Identifiers and file names stay Unicode TEXT (`getStr`).
    Decoding is unchanged: a raw byte ≥ 0x80 in a DECODED position still
    takes CerbDecode's `panic!` mirror of decode.ml:199-200 — the oracle's
    crash class (pinned in tests/immaculate/nolibc/f3-*).
-/

import Sealean.C.Frontend.Cabs
import Lean.Data.Json
import Std.Data.HashSet

open Lean (Json ToJson FromJson)

set_option autoImplicit true

namespace CabsImport

/-! ## JSON helpers -/

def err (ctx : String) (msg : String) : Except String α :=
  .error s!"{ctx}: {msg}"

def getField (j : Json) (field : String) : Except String Json :=
  match j with
  | .obj m =>
    let rec findKey : List (String × Json) → Option Json
      | [] => none
      | (k, v) :: rest => if k == field then some v else findKey rest
    match findKey m.toList with
    | some v => .ok v
    | none => err "getField" s!"missing field '{field}' in {j}"
  | _ => err "getField" s!"expected object for field '{field}', got {j}"

def getTag (j : Json) : Except String String :=
  match j with
  | .str s => .ok s  -- nullary constructor
  | .obj _ => do
    let tag ← getField j "tag"
    match tag with
    | .str s => .ok s
    | _ => err "getTag" "tag field is not a string"
  | _ => err "getTag" s!"expected string or object, got {j}"

def expectTag (ctx : String) (j : Json) (expected : String) : Except String Unit := do
  let actual ← getTag j
  if actual == expected then .ok ()
  else err ctx s!"expected tag '{expected}', got '{actual}' in {j}"

def getStr (j : Json) : Except String String :=
  match j with
  | .str s => .ok s
  | _ => err "getStr" s!"expected string, got {j}"

/-- A BYTE-CARRIER string: one `Char` per C source byte, `c.toNat` = the byte
    (cabs_json.ml `json_of_bytes`; header note Z2-J-02). Used for string-literal
    fragments (incl. asm parts) and character-constant bodies — never for
    identifiers or file names, which are Unicode text (`getStr`). A code point
    ≥ 256 cannot come from the encoder; it is REJECTED, never absorbed. -/
def getByteStr (j : Json) : Except String String := do
  let s ← getStr j
  match s.toList.find? (fun c => c.toNat ≥ 256) with
  | none => .ok s
  | some c =>
    err "getByteStr" s!"byte-carrier violation: code point U+{String.ofList (Nat.toDigits 16 c.toNat)} (≥ 256) in a string-literal fragment or character constant; cabs_json.ml json_of_bytes emits one code point ≤ 0xFF per source byte"

def getNat (j : Json) : Except String Nat :=
  match j with
  | .num n =>
    if n.mantissa < 0 then err "getNat" s!"negative number: {j}"
    else if n.exponent != 0 then err "getNat" s!"non-integer number: {j}"
    else .ok n.mantissa.toNat
  | .str s => match s.toNat? with
    | some n => .ok n
    | none => err "getNat" s!"invalid nat string: {s}"
  | _ => err "getNat" s!"expected nat, got {j}"

def getBool (j : Json) : Except String Bool :=
  match j with
  | .bool b => .ok b
  | _ => err "getBool" s!"expected bool, got {j}"

def getArr (j : Json) : Except String (Array Json) :=
  match j with
  | .arr a => .ok a
  | _ => err "getArr" s!"expected array, got {j}"

def getOption (f : Json → Except String α) (j : Json) : Except String (Option α) :=
  match j with
  | .null => .ok none
  | _ => do let v ← f j; .ok (some v)

def getList (f : Json → Except String α) (j : Json) : Except String (List α) :=
  do let arr ← getArr j; arr.toList.mapM f

/-! ## Location deserialization (lossless)

   Matches the lossless format from cabs_json.ml, which preserves filenames,
   cursor info, Loc_other strings, and region lists.

   Positions: {"file": S, "line": N, "col": N, "lexing_file": S, "lexing_line": N}  (1-indexed)
   Cursors:   "NoCursor" | {"tag": "PointCursor", ...} | {"tag": "RegionCursor", ...}
   Locations: "Loc_unknown" | {"tag": "Loc_other/Loc_point/Loc_region/Loc_regions", ...}
-/

/-- A position object (cabs_json.ml `json_of_pos`): the source triple and, since
    2026-10-16, the lexing (preprocessed-file) position beside it. All five
    fields are REQUIRED, fail-closed like the first three: the exporter and this
    importer move under one pin, so a document without `lexing_file`/
    `lexing_line` is a stale bridge artefact (exported by an older oracle) and is
    refused — never defaulted from the source values. -/
def jsonToPos (j : Json) : Except String CerbLocation.Pos := do
  let file ← getStr (← getField j "file")
  let line ← getNat (← getField j "line")
  let col ← getNat (← getField j "col")
  let lexingFile ← getStr (← getField j "lexing_file")
  let lexingLine ← getNat (← getField j "lexing_line")
  .ok { file, line, col, lexingFile, lexingLine }

def jsonToCursor (j : Json) : Except String CerbLocation.Cursor := do
  match ← getTag j with
  | "NoCursor" => .ok .noCursor
  | "PointCursor" => .ok (.pointCursor (← jsonToPos (← getField j "pos")))
  | "RegionCursor" => .ok (.regionCursor
      (← jsonToPos (← getField j "begin"))
      (← jsonToPos (← getField j "end")))
  | t => err "jsonToCursor" s!"unknown tag '{t}' in {j}"

def jsonToLoc (j : Json) : Except String CerbLocation.Loc := do
  match ← getTag j with
  | "Loc_unknown" => .ok .unknown
  | "Loc_other" => .ok (.other (← getStr (← getField j "str")))
  | "Loc_point" => .ok (.point (← jsonToPos (← getField j "pos")))
  | "Loc_region" => .ok (.region
      (← jsonToPos (← getField j "begin"))
      (← jsonToPos (← getField j "end"))
      (← jsonToCursor (← getField j "cursor")))
  | "Loc_regions" =>
    let rs ← getList (fun rj => do
        let arr ← getArr rj
        if h : arr.size = 2 then
          .ok ((← jsonToPos arr[0]), (← jsonToPos arr[1]))
        else err "Loc_regions" "expected 2-element region pair"
      ) (← getField j "regions")
    -- `Cerb_location.regions [] _` is a failwith on the oracle (cerb_location.ml:
    -- 33-36), so no emitted JSON carries an empty list; refuse it here rather
    -- than build a value the OCaml constructor refuses (zero-discrepancy Z2-L-02)
    if rs.isEmpty then err "Loc_regions" "empty region list (Cerb_location.regions refuses [], cerb_location.ml:33-36)"
    else .ok (.regions rs (← jsonToCursor (← getField j "cursor")))
  | t => err "jsonToLoc" s!"unknown tag '{t}' in {j}"

/-! ## Identifier -/

def jsonToIdentifier (j : Json) : Except String identifier := do
  let loc ← jsonToLoc (← getField j "loc")
  let name ← getStr (← getField j "name")
  .ok (Identifier loc name)

/-! ## Simple enums -/

def jsonToIntegerSuffix (j : Json) : Except String cabs_integer_suffix := do
  match ← getTag j with
  | "CabsSuffix_U" => .ok .CabsSuffix_U
  | "CabsSuffix_UL" => .ok .CabsSuffix_UL
  | "CabsSuffix_ULL" => .ok .CabsSuffix_ULL
  | "CabsSuffix_L" => .ok .CabsSuffix_L
  | "CabsSuffix_LL" => .ok .CabsSuffix_LL
  | t => err "jsonToIntegerSuffix" s!"unknown tag '{t}' in {j}"

def jsonToFloatingSuffix (j : Json) : Except String cabs_floating_suffix := do
  match ← getTag j with
  | "CabsFloatingSuffix_F" => .ok .CabsFloatingSuffix_F
  | "CabsFloatingSuffix_L" => .ok .CabsFloatingSuffix_L
  | t => err "jsonToFloatingSuffix" s!"unknown tag '{t}' in {j}"

def jsonToCharacterPrefix (j : Json) : Except String cabs_character_prefix := do
  match ← getTag j with
  | "CabsPrefix_L" => .ok .CabsPrefix_L
  | "CabsPrefix_u" => .ok .CabsPrefix_u
  | "CabsPrefix_U" => .ok .CabsPrefix_U
  | t => err "jsonToCharacterPrefix" s!"unknown tag '{t}' in {j}"

def jsonToEncodingPrefix (j : Json) : Except String cabs_encoding_prefix := do
  match ← getTag j with
  | "CabsEncPrefix_u8" => .ok .CabsEncPrefix_u8
  | "CabsEncPrefix_u" => .ok .CabsEncPrefix_u
  | "CabsEncPrefix_U" => .ok .CabsEncPrefix_U
  | "CabsEncPrefix_L" => .ok .CabsEncPrefix_L
  | t => err "jsonToEncodingPrefix" s!"unknown tag '{t}' in {j}"

/-! ## Constants -/

def jsonToIntegerConstant (j : Json) : Except String cabs_integer_constant := do
  let arr ← getArr j
  if h : arr.size = 2 then
    let s ← getStr arr[0]
    let suffix ← getOption jsonToIntegerSuffix arr[1]
    .ok (s, suffix)
  else err "jsonToIntegerConstant" "expected 2-element array"

def jsonToFloatingConstant (j : Json) : Except String cabs_floating_constant := do
  let arr ← getArr j
  if h : arr.size = 2 then
    let s ← getStr arr[0]
    let suffix ← getOption jsonToFloatingSuffix arr[1]
    .ok (s, suffix)
  else err "jsonToFloatingConstant" "expected 2-element array"

def jsonToCharacterConstant (j : Json) : Except String cabs_character_constant := do
  let arr ← getArr j
  if h : arr.size = 2 then
    let pfx ← getOption jsonToCharacterPrefix arr[0]
    let s ← getByteStr arr[1]  -- BYTES (c-char sequence), not text
    .ok (pfx, s)
  else err "jsonToCharacterConstant" "expected 2-element array"

def jsonToConstant (j : Json) : Except String cabs_constant := do
  match ← getTag j with
  | "CabsInteger_const" => .ok (.CabsInteger_const (← jsonToIntegerConstant (← getField j "val")))
  | "CabsFloating_const" => .ok (.CabsFloating_const (← jsonToFloatingConstant (← getField j "val")))
  | "CabsCharacter_const" => .ok (.CabsCharacter_const (← jsonToCharacterConstant (← getField j "val")))
  | t => err "jsonToConstant" s!"unknown tag '{t}' in {j}"

def jsonToStringLiteral (j : Json) : Except String cabs_string_literal := do
  let arr ← getArr j
  if h : arr.size = 2 then
    let enc ← getOption jsonToEncodingPrefix arr[0]
    let parts ← getList (fun partJ => do
      let partArr ← getArr partJ
      if h2 : partArr.size = 2 then
        let loc ← jsonToLoc partArr[0]
        let strs ← getList getByteStr partArr[1]  -- BYTES (s-char fragments), not text
        .ok (loc, strs)
      else err "jsonToStringLiteral" "expected 2-element part"
    ) arr[1]
    .ok (enc, parts)
  else err "jsonToStringLiteral" "expected 2-element array"

/-! ## Operators -/

def jsonToUnaryOp (j : Json) : Except String cabs_unary_operator := do
  match ← getTag j with
  | "CabsAddress" => .ok .CabsAddress
  | "CabsIndirection" => .ok .CabsIndirection
  | "CabsPlus" => .ok .CabsPlus
  | "CabsMinus" => .ok .CabsMinus
  | "CabsBnot" => .ok .CabsBnot
  | "CabsNot" => .ok .CabsNot
  | t => err "jsonToUnaryOp" s!"unknown tag '{t}' in {j}"

def jsonToBinaryOp (j : Json) : Except String cabs_binary_operator := do
  match ← getTag j with
  | "CabsMul" => .ok .CabsMul | "CabsDiv" => .ok .CabsDiv | "CabsMod" => .ok .CabsMod
  | "CabsAdd" => .ok .CabsAdd | "CabsSub" => .ok .CabsSub
  | "CabsShl" => .ok .CabsShl | "CabsShr" => .ok .CabsShr
  | "CabsLt" => .ok .CabsLt | "CabsGt" => .ok .CabsGt
  | "CabsLe" => .ok .CabsLe | "CabsGe" => .ok .CabsGe
  | "CabsEq" => .ok .CabsEq | "CabsNe" => .ok .CabsNe
  | "CabsBand" => .ok .CabsBand | "CabsBxor" => .ok .CabsBxor | "CabsBor" => .ok .CabsBor
  | "CabsAnd" => .ok .CabsAnd | "CabsOr" => .ok .CabsOr
  | t => err "jsonToBinaryOp" s!"unknown tag '{t}' in {j}"

def jsonToAssignmentOp (j : Json) : Except String cabs_assignment_operator := do
  match ← getTag j with
  | "Assign" => .ok .Assign
  | "Assign_Mul" => .ok .Assign_Mul | "Assign_Div" => .ok .Assign_Div
  | "Assign_Mod" => .ok .Assign_Mod | "Assign_Add" => .ok .Assign_Add
  | "Assign_Sub" => .ok .Assign_Sub | "Assign_Shl" => .ok .Assign_Shl
  | "Assign_Shr" => .ok .Assign_Shr | "Assign_Band" => .ok .Assign_Band
  | "Assign_Bxor" => .ok .Assign_Bxor | "Assign_Bor" => .ok .Assign_Bor
  | t => err "jsonToAssignmentOp" s!"unknown tag '{t}' in {j}"

/-! ## All Cabs types (mutually recursive) -/

mutual
partial def jsonToExpression (j : Json) : Except String cabs_expression := do
  expectTag "CabsExpression" j "CabsExpression"
  let loc ← jsonToLoc (← getField j "loc")
  let expr ← jsonToExpression_ (← getField j "expr")
  .ok (CabsExpression loc expr)

partial def jsonToExpression_ (j : Json) : Except String cabs_expression_ := do
  match ← getTag j with
  | "CabsEident" => .ok (.CabsEident (← jsonToIdentifier (← getField j "id")))
  | "CabsEconst" => .ok (.CabsEconst (← jsonToConstant (← getField j "val")))
  | "CabsEstring" => .ok (.CabsEstring (← jsonToStringLiteral (← getField j "val")))
  | "CabsEgeneric" => .ok (.CabsEgeneric
      (← jsonToExpression (← getField j "expr"))
      (← getList jsonToGenericAssoc (← getField j "assocs")))
  | "CabsEsubscript" => .ok (.CabsEsubscript
      (← jsonToExpression (← getField j "arr"))
      (← jsonToExpression (← getField j "idx")))
  | "CabsEcall" => .ok (.CabsEcall
      (← jsonToExpression (← getField j "fun"))
      (← getList jsonToExpression (← getField j "args"))
      (← getOption jsonToAttributes (← getField j "attrs")))
  | "CabsEmemberof" => .ok (.CabsEmemberof
      (← jsonToExpression (← getField j "expr"))
      (← jsonToIdentifier (← getField j "member")))
  | "CabsEmemberofptr" => .ok (.CabsEmemberofptr
      (← jsonToExpression (← getField j "expr"))
      (← jsonToIdentifier (← getField j "member")))
  | "CabsEpostincr" => .ok (.CabsEpostincr (← jsonToExpression (← getField j "expr")))
  | "CabsEpostdecr" => .ok (.CabsEpostdecr (← jsonToExpression (← getField j "expr")))
  | "CabsEcompound" => .ok (.CabsEcompound
      (← jsonToTypeName (← getField j "type"))
      (← getList (fun initJ => do
        let arr ← getArr initJ
        if h : arr.size = 2 then
          let desigs ← getOption (getList jsonToDesignator) arr[0]
          let init ← jsonToInitializer arr[1]
          .ok (desigs, init)
        else err "compound" "expected 2-element init pair"
      ) (← getField j "inits")))
  | "CabsEpreincr" => .ok (.CabsEpreincr (← jsonToExpression (← getField j "expr")))
  | "CabsEpredecr" => .ok (.CabsEpredecr (← jsonToExpression (← getField j "expr")))
  | "CabsEunary" => .ok (.CabsEunary
      (← jsonToUnaryOp (← getField j "op"))
      (← jsonToExpression (← getField j "expr")))
  | "CabsEsizeof_expr" => .ok (.CabsEsizeof_expr (← jsonToExpression (← getField j "expr")))
  | "CabsEsizeof_type" => .ok (.CabsEsizeof_type (← jsonToTypeName (← getField j "type")))
  | "CabsEalignof" => .ok (.CabsEalignof (← jsonToTypeName (← getField j "type")))
  | "CabsEcast" => .ok (.CabsEcast
      (← jsonToTypeName (← getField j "type"))
      (← jsonToExpression (← getField j "expr")))
  | "CabsEbinary" => .ok (.CabsEbinary
      (← jsonToBinaryOp (← getField j "op"))
      (← jsonToExpression (← getField j "lhs"))
      (← jsonToExpression (← getField j "rhs")))
  | "CabsEcond" => .ok (.CabsEcond
      (← jsonToExpression (← getField j "cond"))
      (← jsonToExpression (← getField j "then_"))
      (← jsonToExpression (← getField j "else_")))
  | "CabsEassign" => .ok (.CabsEassign
      (← jsonToAssignmentOp (← getField j "op"))
      (← jsonToExpression (← getField j "lhs"))
      (← jsonToExpression (← getField j "rhs")))
  | "CabsEcomma" => .ok (.CabsEcomma
      (← jsonToExpression (← getField j "lhs"))
      (← jsonToExpression (← getField j "rhs")))
  | "CabsEassert" => .ok (.CabsEassert (← jsonToExpression (← getField j "expr")))
  | "CabsEoffsetof" => .ok (.CabsEoffsetof
      (← jsonToTypeName (← getField j "type"))
      (← jsonToIdentifier (← getField j "member")))
  | "CabsEva_start" => .ok (.CabsEva_start
      (← jsonToExpression (← getField j "expr"))
      (← jsonToIdentifier (← getField j "param")))
  | "CabsEva_copy" => .ok (.CabsEva_copy
      (← jsonToExpression (← getField j "dst"))
      (← jsonToExpression (← getField j "src")))
  | "CabsEva_arg" => .ok (.CabsEva_arg
      (← jsonToExpression (← getField j "expr"))
      (← jsonToTypeName (← getField j "type")))
  | "CabsEva_end" => .ok (.CabsEva_end (← jsonToExpression (← getField j "expr")))
  | "CabsEprint_type" => .ok (.CabsEprint_type (← jsonToExpression (← getField j "expr")))
  | "CabsEbmc_assume" => .ok (.CabsEbmc_assume (← jsonToExpression (← getField j "expr")))
  -- GNU labels as values (upstream c8c085d47): `&&label`; backend/lean_export/cabs_json.ml
  -- `tag "CabsElabel_addressGNU" [("label", json_of_identifier id)]`
  | "CabsElabel_addressGNU" => .ok (.CabsElabel_addressGNU (← jsonToIdentifier (← getField j "label")))
  | "CabsEgcc_statement" => .ok (.CabsEgcc_statement
      (← getList jsonToStatement (← getField j "stmts")))
  | "CabsEcondGNU" => .ok (.CabsEcondGNU
      (← jsonToExpression (← getField j "cond"))
      (← jsonToExpression (← getField j "else_")))
  | "CabsEbuiltinGNU" => .ok (.CabsEbuiltinGNU (← jsonToGnuBuiltin (← getField j "builtin")))
  | t => err "jsonToExpression_" s!"unknown tag '{t}' in {j}"

partial def jsonToGenericAssoc (j : Json) : Except String cabs_generic_association := do
  match ← getTag j with
  | "GA_type" => .ok (.GA_type
      (← jsonToTypeName (← getField j "type"))
      (← jsonToExpression (← getField j "expr")))
  | "GA_default" => .ok (.GA_default (← jsonToExpression (← getField j "expr")))
  | t => err "jsonToGenericAssoc" s!"unknown tag '{t}' in {j}"

-- Storage class specifiers
partial def jsonToStorageClass (j : Json) : Except String storage_class_specifier := do
  match ← getTag j with
  | "SC_typedef" => .ok .SC_typedef | "SC_extern" => .ok .SC_extern
  | "SC_static" => .ok .SC_static | "SC_Thread_local" => .ok .SC_Thread_local
  | "SC_auto" => .ok .SC_auto | "SC_register" => .ok .SC_register
  | t => err "jsonToStorageClass" s!"unknown tag '{t}' in {j}"

-- Type qualifiers
partial def jsonToTypeQualifier (j : Json) : Except String cabs_type_qualifier := do
  match ← getTag j with
  | "Q_const" => .ok .Q_const | "Q_restrict" => .ok .Q_restrict
  | "Q_volatile" => .ok .Q_volatile | "Q_Atomic" => .ok .Q_Atomic
  | t => err "jsonToTypeQualifier" s!"unknown tag '{t}' in {j}"

-- Function specifiers
partial def jsonToFunctionSpecifier (j : Json) : Except String function_specifier := do
  match ← getTag j with
  | "FS_inline" => .ok .FS_inline | "FS_Noreturn" => .ok .FS_Noreturn
  | t => err "jsonToFunctionSpecifier" s!"unknown tag '{t}' in {j}"

-- Alignment specifiers
partial def jsonToAlignmentSpecifier (j : Json) : Except String alignment_specifier := do
  match ← getTag j with
  | "AS_type" => .ok (.AS_type (← jsonToTypeName (← getField j "type")))
  | "AS_expr" => .ok (.AS_expr (← jsonToExpression (← getField j "expr")))
  | t => err "jsonToAlignmentSpecifier" s!"unknown tag '{t}' in {j}"

-- Type specifier (inner)
partial def jsonToTypeSpecifier_ (j : Json) : Except String cabs_type_specifier_ := do
  match ← getTag j with
  | "TSpec_void" => .ok .TSpec_void | "TSpec_char" => .ok .TSpec_char
  | "TSpec_short" => .ok .TSpec_short | "TSpec_int" => .ok .TSpec_int
  | "TSpec_long" => .ok .TSpec_long | "TSpec_float" => .ok .TSpec_float
  | "TSpec_double" => .ok .TSpec_double | "TSpec_signed" => .ok .TSpec_signed
  | "TSpec_unsigned" => .ok .TSpec_unsigned | "TSpec_Bool" => .ok .TSpec_Bool
  | "TSpec_Complex" => .ok .TSpec_Complex
  | "TSpec_Atomic" => .ok (.TSpec_Atomic (← jsonToTypeName (← getField j "type")))
  | "TSpec_struct" => .ok (.TSpec_struct
      (← jsonToAttributes (← getField j "attrs"))
      (← getOption jsonToIdentifier (← getField j "id"))
      (← getOption (getList jsonToStructDecl) (← getField j "members")))
  | "TSpec_union" => .ok (.TSpec_union
      (← jsonToAttributes (← getField j "attrs"))
      (← getOption jsonToIdentifier (← getField j "id"))
      (← getOption (getList jsonToStructDecl) (← getField j "members")))
  -- attribute carriage (2026-11-20, contract D19; cabs_json.ml `TSpec_enum`): the attributes after `enum`
  | "TSpec_enum" => .ok (.TSpec_enum
      (← jsonToAttributes (← getField j "attrs"))
      (← getOption jsonToIdentifier (← getField j "id"))
      (← getOption (getList jsonToEnumerator) (← getField j "enumerators")))
  | "TSpec_name" => .ok (.TSpec_name (← jsonToIdentifier (← getField j "id")))
  | "TSpec_typeof_expr" => .ok (.TSpec_typeof_expr (← jsonToExpression (← getField j "expr")))
  | "TSpec_typeof_type" => .ok (.TSpec_typeof_type (← jsonToTypeName (← getField j "type")))
  | t => err "jsonToTypeSpecifier_" s!"unknown tag '{t}' in {j}"

-- Type specifier (with location)
partial def jsonToTypeSpecifier (j : Json) : Except String cabs_type_specifier := do
  expectTag "TSpec" j "TSpec"
  let loc ← jsonToLoc (← getField j "loc")
  let spec ← jsonToTypeSpecifier_ (← getField j "spec")
  .ok (TSpec loc spec)

-- Struct declaration
partial def jsonToStructDecl (j : Json) : Except String struct_declaration := do
  match ← getTag j with
  -- attribute carriage (D19; cabs_json.ml `Struct_declaration`): "specifier_attrs" are the type's
  | "Struct_declaration" => .ok (.Struct_declaration
      (← jsonToAttributes (← getField j "attrs"))
      (← jsonToAttributes (← getField j "specifier_attrs"))
      (← getList jsonToTypeSpecifier (← getField j "type_specifiers"))
      (← getList jsonToTypeQualifier (← getField j "type_qualifiers"))
      (← getList jsonToAlignmentSpecifier (← getField j "alignment_specifiers"))
      (← getList jsonToStructDeclarator (← getField j "declarators")))
  | "Struct_assert" => .ok (.Struct_assert (← jsonToStaticAssert (← getField j "assert")))
  | t => err "jsonToStructDecl" s!"unknown tag '{t}' in {j}"

-- Struct declarator
partial def jsonToStructDeclarator (j : Json) : Except String struct_declarator := do
  match ← getTag j with
  | "SDecl_simple" => .ok (.SDecl_simple (← jsonToDeclarator (← getField j "declarator")))
  | "SDecl_bitfield" => .ok (.SDecl_bitfield
      (← getOption jsonToDeclarator (← getField j "declarator"))
      (← jsonToExpression (← getField j "width")))
  | t => err "jsonToStructDeclarator" s!"unknown tag '{t}' in {j}"

-- Enumerator
-- attribute carriage (D19; cabs_json.ml `TSpec_enum`): [id, attrs, value]; the two-element shape is refused
partial def jsonToEnumerator (j : Json) : Except String (identifier × attributes × Option cabs_expression) := do
  let arr ← getArr j
  if h : arr.size = 3 then
    let id ← jsonToIdentifier arr[0]
    let attrs ← jsonToAttributes arr[1]
    let expr ← getOption jsonToExpression arr[2]
    .ok (id, attrs, expr)
  else err "jsonToEnumerator" "expected 3-element array [id, attrs, value]"

-- Pointer declarator
partial def jsonToPointerDecl (j : Json) : Except String pointer_declarator := do
  expectTag "PDecl" j "PDecl"
  let loc ← jsonToLoc (← getField j "loc")
  let attrs ← jsonToAttributes (← getField j "attrs")  -- D19: after the `*`
  let quals ← getList jsonToTypeQualifier (← getField j "type_qualifiers")
  let inner ← getOption jsonToPointerDecl (← getField j "pointer")
  .ok (PDecl loc attrs quals inner)

-- Array declarator size
partial def jsonToArrayDeclSize (j : Json) : Except String array_declarator_size := do
  match ← getTag j with
  | "ADeclSize_expression" => .ok (.ADeclSize_expression (← jsonToExpression (← getField j "expr")))
  | "ADeclSize_asterisk" => .ok .ADeclSize_asterisk
  | t => err "jsonToArrayDeclSize" s!"unknown tag '{t}' in {j}"

-- Array declarator
partial def jsonToArrayDecl (j : Json) : Except String array_declarator := do
  expectTag "ADecl" j "ADecl"
  let loc ← jsonToLoc (← getField j "loc")
  let attrs ← jsonToAttributes (← getField j "attrs")  -- D19: after the array declarator
  let quals ← getList jsonToTypeQualifier (← getField j "type_qualifiers")
  let isStatic ← getBool (← getField j "is_static")
  let size ← getOption jsonToArrayDeclSize (← getField j "size")
  .ok (ADecl loc attrs quals isStatic size)

-- Parameter type list
partial def jsonToParamTypeList (j : Json) : Except String parameter_type_list := do
  expectTag "Params" j "Params"
  let params ← getList jsonToParamDecl (← getField j "params")
  let variadic ← getBool (← getField j "is_variadic")
  let attrs ← jsonToAttributes (← getField j "attrs")  -- D19: after the function declarator
  .ok (Params params variadic attrs)

-- Parameter declaration
partial def jsonToParamDecl (j : Json) : Except String parameter_declaration := do
  match ← getTag j with
  -- attribute carriage (D19; cabs_json.ml): the parameter declaration's leading attributes
  | "PDeclaration_decl" => .ok (.PDeclaration_decl
      (← jsonToAttributes (← getField j "attrs"))
      (← jsonToSpecifiers (← getField j "specifiers"))
      (← jsonToDeclarator (← getField j "declarator")))
  | "PDeclaration_abs_decl" => .ok (.PDeclaration_abs_decl
      (← jsonToAttributes (← getField j "attrs"))
      (← jsonToSpecifiers (← getField j "specifiers"))
      (← getOption jsonToAbstractDeclarator (← getField j "abstract_declarator")))
  | t => err "jsonToParamDecl" s!"unknown tag '{t}' in {j}"

-- Direct declarator
partial def jsonToDirectDecl (j : Json) : Except String direct_declarator := do
  match ← getTag j with
  | "DDecl_identifier" => .ok (.DDecl_identifier
      (← jsonToAttributes (← getField j "attrs"))
      (← jsonToIdentifier (← getField j "id")))
  | "DDecl_declarator" => .ok (.DDecl_declarator (← jsonToDeclarator (← getField j "declarator")))
  | "DDecl_array" => .ok (.DDecl_array
      (← jsonToDirectDecl (← getField j "direct"))
      (← jsonToArrayDecl (← getField j "array")))
  | "DDecl_function" => .ok (.DDecl_function
      (← jsonToDirectDecl (← getField j "direct"))
      (← jsonToParamTypeList (← getField j "params")))
  | t => err "jsonToDirectDecl" s!"unknown tag '{t}' in {j}"

-- Declarator
partial def jsonToDeclarator (j : Json) : Except String declarator := do
  expectTag "Declarator" j "Declarator"
  let ptr ← getOption jsonToPointerDecl (← getField j "pointer")
  let direct ← jsonToDirectDecl (← getField j "direct")
  .ok (Declarator ptr direct)

-- Abstract declarator
partial def jsonToAbstractDeclarator (j : Json) : Except String abstract_declarator := do
  match ← getTag j with
  | "AbsDecl_pointer" => .ok (.AbsDecl_pointer (← jsonToPointerDecl (← getField j "pointer")))
  | "AbsDecl_direct" => .ok (.AbsDecl_direct
      (← getOption jsonToPointerDecl (← getField j "pointer"))
      (← jsonToDirectAbstractDecl (← getField j "direct")))
  | t => err "jsonToAbstractDeclarator" s!"unknown tag '{t}' in {j}"

-- Direct abstract declarator
partial def jsonToDirectAbstractDecl (j : Json) : Except String direct_abstract_declarator := do
  match ← getTag j with
  | "DAbs_abs_declarator" => .ok (.DAbs_abs_declarator
      (← jsonToAbstractDeclarator (← getField j "abstract_declarator")))
  | "DAbs_array" => .ok (.DAbs_array
      (← getOption jsonToDirectAbstractDecl (← getField j "direct"))
      (← jsonToArrayDecl (← getField j "array")))
  | "DAbs_function" => .ok (.DAbs_function
      (← getOption jsonToDirectAbstractDecl (← getField j "direct"))
      (← jsonToParamTypeList (← getField j "params")))
  | t => err "jsonToDirectAbstractDecl" s!"unknown tag '{t}' in {j}"

-- Type name
partial def jsonToTypeName (j : Json) : Except String type_name := do
  expectTag "Type_name" j "Type_name"
  let specAttrs ← jsonToAttributes (← getField j "specifier_attrs")  -- D19: the type's
  let specs ← getList jsonToTypeSpecifier (← getField j "type_specifiers")
  let quals ← getList jsonToTypeQualifier (← getField j "type_qualifiers")
  let aligns ← getList jsonToAlignmentSpecifier (← getField j "alignment_specifiers")
  let absDecl ← getOption jsonToAbstractDeclarator (← getField j "abstract_declarator")
  .ok (Type_name specAttrs specs quals aligns absDecl)

-- Designator
partial def jsonToDesignator (j : Json) : Except String designator := do
  match ← getTag j with
  | "Desig_array" => .ok (.Desig_array (← jsonToExpression (← getField j "expr")))
  | "Desig_member" => .ok (.Desig_member (← jsonToIdentifier (← getField j "member")))
  | t => err "jsonToDesignator" s!"unknown tag '{t}' in {j}"

-- Initializer
partial def jsonToInitializer (j : Json) : Except String initializer_ := do
  match ← getTag j with
  | "Init_expr" => .ok (.Init_expr (← jsonToExpression (← getField j "expr")))
  | "Init_list" => .ok (.Init_list
      (← jsonToLoc (← getField j "loc"))
      (← getList (fun initJ => do
        let arr ← getArr initJ
        if h : arr.size = 2 then
          let desigs ← getOption (getList jsonToDesignator) arr[0]
          let init ← jsonToInitializer arr[1]
          .ok (desigs, init)
        else err "Init_list" "expected 2-element init pair"
      ) (← getField j "inits")))
  | t => err "jsonToInitializer" s!"unknown tag '{t}' in {j}"

-- GNU builtins
partial def jsonToGnuBuiltin (j : Json) : Except String gnu_builtin_function := do
  match ← getTag j with
  | "GNUbuiltin_types_compatible_p" => .ok (.GNUbuiltin_types_compatible_p
      (← jsonToTypeName (← getField j "type1"))
      (← jsonToTypeName (← getField j "type2")))
  | "GNUbuiltin_choose_expr" => .ok (.GNUbuiltin_choose_expr
      (← jsonToExpression (← getField j "cond"))
      (← jsonToExpression (← getField j "then_"))
      (← jsonToExpression (← getField j "else_")))
  | t => err "jsonToGnuBuiltin" s!"unknown tag '{t}' in {j}"

-- Attributes
partial def jsonToAttributes (j : Json) : Except String attributes := do
  match ← getTag j with
  | "Attrs" => .ok (.Attrs (← getList jsonToAttribute (← getField j "attrs")))
  | t => err "jsonToAttributes" s!"unknown tag '{t}' in {j}"

partial def jsonToAttribute (j : Json) : Except String attribute0 := do
  -- contract D19 (second look F6): the object must BE an attribute (cabs_json.ml json_of_attribute writes the
  -- tag); an object of another shape with `ns`/`id`/`args` fields is refused. Unknown EXTRA keys are ignored here
  -- as everywhere in this importer (jsonToPos reads its five fields and no more): the bridge is fail-closed on a
  -- missing or ill-typed field, not on an added one.
  expectTag "Attribute" j "Attribute"
  .ok (attribute0.mk
    (← getOption jsonToIdentifier (← getField j "ns"))
    (← jsonToIdentifier (← getField j "id"))
    (← getList (fun argJ => do
      let arr ← getArr argJ
      if h : arr.size = 3 then
        let loc ← jsonToLoc arr[0]
        let s ← getStr arr[1]
        let tokens ← getList (fun tokJ => do
          let tokArr ← getArr tokJ
          if h2 : tokArr.size = 2 then
            let tokLoc ← jsonToLoc tokArr[0]
            let tokStr ← getStr tokArr[1]
            .ok (tokLoc, tokStr)
          else err "attr_token" "expected 2-element array"
        ) arr[2]
        .ok (loc, s, tokens)
      else err "attribute_arg" "expected 3-element array"
    ) (← getField j "args")))

-- Specifiers
partial def jsonToSpecifiers (j : Json) : Except String specifiers := do
  expectTag "Specifiers" j "Specifiers"
  .ok (specifiers.mk
    (← getList jsonToStorageClass (← getField j "storage_classes"))
    (← getList jsonToTypeSpecifier (← getField j "type_specifiers"))
    (← getList jsonToTypeQualifier (← getField j "type_qualifiers"))
    (← getList jsonToFunctionSpecifier (← getField j "function_specifiers"))
    (← getList jsonToAlignmentSpecifier (← getField j "alignment_specifiers"))
    -- attribute carriage (D19; cabs_json.ml `json_of_specifiers`): the sequences written after any specifier
    (← jsonToAttributes (← getField j "specifier_attrs")))

-- Static assert
partial def jsonToStaticAssert (j : Json) : Except String static_assert_declaration := do
  expectTag "Static_assert" j "Static_assert"
  .ok (.Static_assert
    (← jsonToExpression (← getField j "expr"))
    (← jsonToStringLiteral (← getField j "msg")))

-- Init declarator
partial def jsonToInitDecl (j : Json) : Except String init_declarator := do
  expectTag "InitDecl" j "InitDecl"
  let loc ← jsonToLoc (← getField j "loc")
  let decl ← jsonToDeclarator (← getField j "declarator")
  let init ← getOption jsonToInitializer (← getField j "initializer")
  .ok (InitDecl loc decl init)

-- Declaration
partial def jsonToDeclaration (j : Json) : Except String cabs_declaration := do
  match ← getTag j with
  | "Declaration_base" => .ok (.Declaration_base
      (← jsonToAttributes (← getField j "attrs"))
      (← jsonToSpecifiers (← getField j "specifiers"))
      (← getList jsonToInitDecl (← getField j "init_declarators")))
  | "Declaration_static_assert" => .ok (.Declaration_static_assert
      (← jsonToStaticAssert (← getField j "assert")))
  -- attribute carriage (D19; cabs_json.ml): the C23 attribute declaration `[[a]];` (file scope, for-init)
  | "Declaration_attribute" => .ok (.Declaration_attribute
      (← jsonToAttributes (← getField j "attrs")))
  | t => err "jsonToDeclaration" s!"unknown tag '{t}' in {j}"

-- For clause
partial def jsonToForClause (j : Json) : Except String for_clause := do
  match ← getTag j with
  | "FC_expr" => .ok (.FC_expr (← jsonToExpression (← getField j "expr")))
  | "FC_decl" => .ok (.FC_decl
      (← jsonToLoc (← getField j "loc"))
      (← jsonToDeclaration (← getField j "decl")))
  | t => err "jsonToForClause" s!"unknown tag '{t}' in {j}"

-- Statement (inner)
partial def jsonToStatement_ (j : Json) : Except String cabs_statement_ := do
  match ← getTag j with
  | "CabsSlabel" => .ok (.CabsSlabel
      (← jsonToIdentifier (← getField j "label"))
      (← jsonToStatement (← getField j "stmt")))
  | "CabsScase" => .ok (.CabsScase
      (← jsonToExpression (← getField j "expr"))
      (← jsonToStatement (← getField j "stmt")))
  | "CabsSdefault" => .ok (.CabsSdefault (← jsonToStatement (← getField j "stmt")))
  | "CabsSblock" => .ok (.CabsSblock (← getList jsonToStatement (← getField j "stmts")))
  | "CabsSdecl" => .ok (.CabsSdecl (← jsonToDeclaration (← getField j "decl")))
  | "CabsSnull" => .ok .CabsSnull
  | "CabsSexpr" => .ok (.CabsSexpr (← jsonToExpression (← getField j "expr")))
  | "CabsSif" => .ok (.CabsSif
      (← jsonToExpression (← getField j "cond"))
      (← jsonToStatement (← getField j "then_"))
      (← getOption jsonToStatement (← getField j "else_")))
  | "CabsSswitch" => .ok (.CabsSswitch
      (← jsonToExpression (← getField j "expr"))
      (← jsonToStatement (← getField j "stmt")))
  | "CabsSwhile" => .ok (.CabsSwhile
      (← jsonToExpression (← getField j "cond"))
      (← jsonToStatement (← getField j "body")))
  | "CabsSdo" => .ok (.CabsSdo
      (← jsonToExpression (← getField j "cond"))
      (← jsonToStatement (← getField j "body")))
  | "CabsSfor" => .ok (.CabsSfor
      (← getOption jsonToForClause (← getField j "init"))
      (← getOption jsonToExpression (← getField j "cond"))
      (← getOption jsonToExpression (← getField j "step"))
      (← jsonToStatement (← getField j "body")))
  | "CabsSgoto" => .ok (.CabsSgoto (← jsonToIdentifier (← getField j "label")))
  | "CabsScontinue" => .ok .CabsScontinue
  | "CabsSbreak" => .ok .CabsSbreak
  | "CabsSreturn" => .ok (.CabsSreturn (← getOption jsonToExpression (← getField j "expr")))
  | "CabsSpar" => .ok (.CabsSpar (← getList jsonToStatement (← getField j "stmts")))
  | "CabsSasm" => .ok (.CabsSasm
      (← getBool (← getField j "is_volatile"))
      (← getBool (← getField j "is_inline"))
      (← getList (fun partJ => do
        let arr ← getArr partJ
        if h : arr.size = 2 then
          let loc ← jsonToLoc arr[0]
          let strs ← getList getByteStr arr[1]  -- BYTES (asm string-literal fragments)
          .ok (loc, strs)
        else err "asm" "expected 2-element part"
      ) (← getField j "parts")))
  | "CabsScaseGNU" => .ok (.CabsScaseGNU
      (← jsonToExpression (← getField j "lo"))
      (← jsonToExpression (← getField j "hi"))
      (← jsonToStatement (← getField j "stmt")))
  | "CabsSmarker" => .ok (.CabsSmarker (← jsonToStatement (← getField j "stmt")))
  | t => err "jsonToStatement_" s!"unknown tag '{t}' in {j}"

-- Statement (with location and attributes)
partial def jsonToStatement (j : Json) : Except String cabs_statement := do
  expectTag "CabsStatement" j "CabsStatement"
  let loc ← jsonToLoc (← getField j "loc")
  let attrs ← jsonToAttributes (← getField j "attrs")
  let stmt ← jsonToStatement_ (← getField j "stmt")
  .ok (CabsStatement loc attrs stmt)

-- Function definition
partial def jsonToFunctionDef (j : Json) : Except String function_definition := do
  expectTag "FunDef" j "FunDef"
  .ok (FunDef
    (← jsonToLoc (← getField j "loc"))
    (← jsonToAttributes (← getField j "attrs"))
    (← jsonToSpecifiers (← getField j "specifiers"))
    (← jsonToDeclarator (← getField j "declarator"))
    (← jsonToStatement (← getField j "body")))

-- External declaration (strict: errors on any unrecognised tag)
partial def jsonToExternalDeclaration (j : Json) : Except String external_declaration := do
  match ← getTag j with
  | "EDecl_func" => .ok (.EDecl_func (← jsonToFunctionDef (← getField j "def")))
  | "EDecl_decl" => .ok (.EDecl_decl (← jsonToDeclaration (← getField j "decl")))
  | "EDecl_magic" => do
    let loc ← jsonToLoc (← getField j "loc")
    let s ← getStr (← getField j "str")
    .ok (.EDecl_magic (loc, s))
  | t => err "jsonToExternalDeclaration" s!"unknown tag '{t}' in {j}"

-- Translation unit
partial def jsonToTranslationUnit (j : Json) : Except String translation_unit := do
  match ← getTag j with
  | "TUnit" =>
    let decls ← getList jsonToExternalDeclaration (← getField j "decls")
    .ok (TUnit decls)
  | t => err "jsonToTranslationUnit" s!"unknown tag '{t}' in {j}"

end

/-! ## Entry point -/

/-- Collect the `file` string of every position object
    (`{"file": S, "line": N, "col": N, "lexing_file": S, "lexing_line": N}`,
    `cabs_json.ml` `json_of_pos`; recognised by its first three keys) in a
    Cabs JSON document, cursors included. The input of
    `Main.refuseLibraryLocations` (bug-hunt BUG-3, 2026-09-29). The SOURCE file
    only, deliberately: the oracle's `is_library_location` tests
    `get_filename` = `Cerb_position.file`, the source file (pristine
    `util/cerb_location.ml:512-523`; the fork's resolved rule since quotation
    hygiene Q1 reads the same field); the lexing file name is not consulted by
    library classification — the quotation portability check walks it
    separately (`positionLexingFiles`, quotation hygiene Q2 fix P1-1). -/
partial def positionFiles (j : Json) (acc : Std.HashSet String) : Std.HashSet String :=
  match j with
  | .arr elems => elems.foldl (fun acc e => positionFiles e acc) acc
  | .obj kvs =>
    let acc := match kvs.get? "file", kvs.get? "line", kvs.get? "col" with
      | some (.str f), some _, some _ => acc.insert f
      | _, _, _ => acc
    kvs.foldl (fun acc _ v => positionFiles v acc) acc
  | _ => acc

/-- The LEXING file names (`lexing_file`, the preprocessed file as cpp saw it —
    the TU path as given to `--cabs-json`, unless renamed by a `#line`) of every
    position object (recognised as `positionFiles` recognises them). The
    quotation visitor emits this field (`Pos.path` on the lexing pair), so a
    portable literal needs it portable too; the input of
    `Main.refuseNonPortableLabels`' second array (quotation hygiene Q2, pre-merge
    review P1-1: an absolute source path renamed by `#line 1 "rel.c"` carries
    relative `file` labels and absolute `lexing_file` labels). Never used by
    library classification. -/
partial def positionLexingFiles (j : Json) (acc : Std.HashSet String) : Std.HashSet String :=
  match j with
  | .arr elems => elems.foldl (fun acc e => positionLexingFiles e acc) acc
  | .obj kvs =>
    let acc := match kvs.get? "file", kvs.get? "line", kvs.get? "col", kvs.get? "lexing_file" with
      | some (.str _), some _, some _, some (.str lf) => acc.insert lf
      | _, _, _, _ => acc
    kvs.foldl (fun acc _ v => positionLexingFiles v acc) acc
  | _ => acc

/-- Decode a PARSED cabs-json document: the translation unit AND its `digest` —
    the oracle's `Digest.file` of the C source, in `Digest.to_hex` form
    (backend/driver/main.ml --cabs-json path, which sets it with
    `Cerb_fresh.set_digest filename` exactly as the OCaml c_frontend does,
    pipeline.ml:181). Main.lean installs it as the TU's digest before the
    frontend stages, so every symbol the Lean pipeline mints for this TU
    carries the same digest as the oracle's (zero-discrepancy Z3, census
    row Z-28: symbol digests order the linked globals, hence the
    addresses). REQUIRED, fail-closed: a document without the field is a
    stale bridge artifact (generated by an older oracle), never a TU to run. -/
private def labelsOfParsed (json : Json) :
    Except String (String × translation_unit × Array String × Array String) := do
  let tunit ← jsonToTranslationUnit json
  let digest ← match getField json "digest" with
    | .ok (.str d) =>
      if d.length == 32 && d.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then .ok d
      else err "parseJson" s!"'digest' is not a 32-character lowercase-hex MD5: {d}"
    | .ok j => err "parseJson" s!"'digest' is not a string: {j}"
    | .error _ => err "parseJson" "missing 'digest' field — this cabs-json predates the zero-discrepancy Z3 bridge (regenerate it with the current oracle's --cabs-json; the Lean driver installs the source digest it carries as the TU digest, Cerb_fresh.set_digest mirror)"
  .ok (digest, tunit, (positionFiles json {}).toArray.qsort (· < ·),
       (positionLexingFiles json {}).toArray.qsort (· < ·))

/-- Parse a cabs-json document ONCE and return the translation unit, its `digest`, the
    sorted source-file labels (`positionFiles`) and the sorted lexing-file labels
    (`positionLexingFiles`): the input of the quotation portability check, which must
    see both label classes the literal carries (quotation hygiene Q2, review P1-1). -/
def parseJsonWithAllLabels (input : String) :
    Except String (String × translation_unit × Array String × Array String) := do
  labelsOfParsed (← Json.parse input |>.mapError toString)

/-- `parseJsonWithAllLabels` without the lexing labels: the translation unit, the digest
    and the source-file labels (the input of `Main.refuseLibraryLocations`). -/
def parseJsonWithFiles (input : String) : Except String (String × translation_unit × Array String) := do
  let (digest, tunit, files, _) ← parseJsonWithAllLabels input
  .ok (digest, tunit, files)

/-- `parseJsonWithFiles` without the file list. -/
def parseJson (input : String) : Except String (String × translation_unit) := do
  let (digest, tunit, _) ← parseJsonWithFiles input
  .ok (digest, tunit)

end CabsImport

/-- The Cabs execution pipeline selects the LAST program TU's digest, in
    frontend order, or "" for an empty list. Library and metadata TUs do
    not select this value. Other entry paths must carry their actual entry
    digest: OCaml Core text sets it; Core objects preserve the current global
    (S0 record §3 erratum). Lean's --parse-core does not execute Core text. -/
def runDigest (tunits : List (String × translation_unit)) : String :=
  match tunits.getLast? with
  | some (digest, _) => digest
  | none => ""

/-! ## Structural agreement

The comparator is total over the Cabs node types reachable from
`translation_unit`. Every `CerbLocation.Loc` payload is ignored — an oracle
location is a region and a parsed location is a point, so end positions and
cursors are out of scope — and `Symbol.identifier` is compared by its name
string only. Every other field, including attributes, specifier order,
operator enums, suffixes, literal text, booleans and options, is compared
exactly. A constructor outside the admitted grammar is an explicit
`unsupported <Node> <tag>` error, never a silent success. -/

namespace CabsDiff

abbrev Diff := Except String Unit

private def fail (path msg : String) : Diff := .error s!"{path}: {msg}"

/-- A constructor the parser refuses (plan §3.3): never accepted by the
comparator, even when both sides happen to carry it. -/
private def unsupported (node tag : String) : Diff := .error s!"unsupported {node} {tag}"

private def field (path name : String) : String :=
  if path.isEmpty then name else path ++ "." ++ name

private def idx (path : String) (i : Nat) : String := s!"{path}[{i}]"

private def cmpStr (path a b : String) : Diff :=
  if a == b then .ok () else .error s!"{path}: expected {a}, got {b}"

private def cmpBool (path : String) (a b : Bool) : Diff :=
  if a == b then .ok () else .error s!"{path}: expected {a}, got {b}"

private def cmpEnum (path node : String) {α : Type} [BEq α] (a b : α) : Diff :=
  if a == b then .ok () else .error s!"{path}: {node} value differs"

private partial def cmpListAux {α β : Type} (path : String)
    (eq : String → α → β → Diff) (i : Nat) : List α → List β → Diff
  | [], [] => .ok ()
  | a :: as, b :: bs => do
      eq (idx path i) a b
      cmpListAux path eq (i + 1) as bs
  | [], _ :: _ => .error s!"{path}: expected {i} elements, got more"
  | _ :: _, [] => .error s!"{path}: expected {i} elements, got fewer"

private def cmpList {α β : Type} (path : String)
    (eq : String → α → β → Diff) (xs : List α) (ys : List β) : Diff :=
  cmpListAux path eq 0 xs ys

private def cmpOption {α β : Type} (path : String)
    (eq : String → α → β → Diff) : Option α → Option β → Diff
  | none, none => .ok ()
  | some a, some b => eq path a b
  | none, some _ => .error s!"{path}: expected none, got some"
  | some _, none => .error s!"{path}: expected some, got none"

/-! ### Enum tags and comparisons -/

def tagStorageClass : storage_class_specifier → String
  | .SC_typedef => "SC_typedef"
  | .SC_extern => "SC_extern"
  | .SC_static => "SC_static"
  | .SC_Thread_local => "SC_Thread_local"
  | .SC_auto => "SC_auto"
  | .SC_register => "SC_register"

def tagTypeQualifier : cabs_type_qualifier → String
  | .Q_const => "Q_const"
  | .Q_restrict => "Q_restrict"
  | .Q_volatile => "Q_volatile"
  | .Q_Atomic => "Q_Atomic"

def tagFunctionSpecifier : function_specifier → String
  | .FS_inline => "FS_inline"
  | .FS_Noreturn => "FS_Noreturn"

def tagUnaryOperator : cabs_unary_operator → String
  | .CabsAddress => "CabsAddress"
  | .CabsIndirection => "CabsIndirection"
  | .CabsPlus => "CabsPlus"
  | .CabsMinus => "CabsMinus"
  | .CabsBnot => "CabsBnot"
  | .CabsNot => "CabsNot"

def tagBinaryOperator : cabs_binary_operator → String
  | .CabsMul => "CabsMul"
  | .CabsDiv => "CabsDiv"
  | .CabsMod => "CabsMod"
  | .CabsAdd => "CabsAdd"
  | .CabsSub => "CabsSub"
  | .CabsShl => "CabsShl"
  | .CabsShr => "CabsShr"
  | .CabsLt => "CabsLt"
  | .CabsGt => "CabsGt"
  | .CabsLe => "CabsLe"
  | .CabsGe => "CabsGe"
  | .CabsEq => "CabsEq"
  | .CabsNe => "CabsNe"
  | .CabsBand => "CabsBand"
  | .CabsBxor => "CabsBxor"
  | .CabsBor => "CabsBor"
  | .CabsAnd => "CabsAnd"
  | .CabsOr => "CabsOr"

def tagAssignmentOperator : cabs_assignment_operator → String
  | .Assign => "Assign"
  | .Assign_Mul => "Assign_Mul"
  | .Assign_Div => "Assign_Div"
  | .Assign_Mod => "Assign_Mod"
  | .Assign_Add => "Assign_Add"
  | .Assign_Sub => "Assign_Sub"
  | .Assign_Shl => "Assign_Shl"
  | .Assign_Shr => "Assign_Shr"
  | .Assign_Band => "Assign_Band"
  | .Assign_Bxor => "Assign_Bxor"
  | .Assign_Bor => "Assign_Bor"

def tagIntegerSuffix : cabs_integer_suffix → String
  | .CabsSuffix_U => "CabsSuffix_U"
  | .CabsSuffix_UL => "CabsSuffix_UL"
  | .CabsSuffix_ULL => "CabsSuffix_ULL"
  | .CabsSuffix_L => "CabsSuffix_L"
  | .CabsSuffix_LL => "CabsSuffix_LL"

def tagFloatingSuffix : cabs_floating_suffix → String
  | .CabsFloatingSuffix_F => "CabsFloatingSuffix_F"
  | .CabsFloatingSuffix_L => "CabsFloatingSuffix_L"

def tagCharacterPrefix : cabs_character_prefix → String
  | .CabsPrefix_L => "CabsPrefix_L"
  | .CabsPrefix_u => "CabsPrefix_u"
  | .CabsPrefix_U => "CabsPrefix_U"

def tagEncodingPrefix : cabs_encoding_prefix → String
  | .CabsEncPrefix_u8 => "CabsEncPrefix_u8"
  | .CabsEncPrefix_u => "CabsEncPrefix_u"
  | .CabsEncPrefix_U => "CabsEncPrefix_U"
  | .CabsEncPrefix_L => "CabsEncPrefix_L"

/-! ### Refused-constructor detectors

A refused tag is reported before any structural comparison, so the comparator
never accepts a construct the parser must refuse. Each detector enumerates
every constructor of its type: admitted ones yield `none`. -/

def refusedTypeSpecifier : cabs_type_specifier_ → Option String
  | .TSpec_Bool => some "TSpec_Bool"
  | .TSpec_Complex => some "TSpec_Complex"
  | .TSpec_Atomic _ => some "TSpec_Atomic"
  | .TSpec_enum _ _ _ => some "TSpec_enum"
  | .TSpec_typeof_expr _ => some "TSpec_typeof_expr"
  | .TSpec_typeof_type _ => some "TSpec_typeof_type"
  | .TSpec_void => none
  | .TSpec_char => none
  | .TSpec_short => none
  | .TSpec_int => none
  | .TSpec_long => none
  | .TSpec_float => none
  | .TSpec_double => none
  | .TSpec_signed => none
  | .TSpec_unsigned => none
  | .TSpec_struct _ _ _ => none
  | .TSpec_union _ _ _ => none
  | .TSpec_name _ => none

def refusedStatementTag : cabs_statement_ → Option String
  | .CabsSlabel _ _ => some "CabsSlabel"
  | .CabsScase _ _ => some "CabsScase"
  | .CabsSdefault _ => some "CabsSdefault"
  | .CabsSswitch _ _ => some "CabsSswitch"
  | .CabsSgoto _ => some "CabsSgoto"
  | .CabsSpar _ => some "CabsSpar"
  | .CabsSasm _ _ _ => some "CabsSasm"
  | .CabsScaseGNU _ _ _ => some "CabsScaseGNU"
  | .CabsSmarker _ => some "CabsSmarker"
  | .CabsSblock _ => none
  | .CabsSdecl _ => none
  | .CabsSnull => none
  | .CabsSexpr _ => none
  | .CabsSif _ _ _ => none
  | .CabsSwhile _ _ => none
  | .CabsSdo _ _ => none
  | .CabsSfor _ _ _ _ => none
  | .CabsScontinue => none
  | .CabsSbreak => none
  | .CabsSreturn _ => none

def refusedExpressionTag : cabs_expression_ → Option String
  | .CabsEgeneric _ _ => some "CabsEgeneric"
  | .CabsEcompound _ _ => some "CabsEcompound"
  | .CabsEprint_type _ => some "CabsEprint_type"
  | .CabsEbmc_assume _ => some "CabsEbmc_assume"
  | .CabsEva_start _ _ => some "CabsEva_start"
  | .CabsEva_copy _ _ => some "CabsEva_copy"
  | .CabsEva_arg _ _ => some "CabsEva_arg"
  | .CabsEva_end _ => some "CabsEva_end"
  | .CabsElabel_addressGNU _ => some "CabsElabel_addressGNU"
  | .CabsEgcc_statement _ => some "CabsEgcc_statement"
  | .CabsEcondGNU _ _ => some "CabsEcondGNU"
  | .CabsEbuiltinGNU _ => some "CabsEbuiltinGNU"
  | .CabsEident _ => none
  | .CabsEconst _ => none
  | .CabsEstring _ => none
  | .CabsEsubscript _ _ => none
  | .CabsEcall _ _ _ => none
  | .CabsEmemberof _ _ => none
  | .CabsEmemberofptr _ _ => none
  | .CabsEpostincr _ => none
  | .CabsEpostdecr _ => none
  | .CabsEpreincr _ => none
  | .CabsEpredecr _ => none
  | .CabsEunary _ _ => none
  | .CabsEsizeof_expr _ => none
  | .CabsEsizeof_type _ => none
  | .CabsEalignof _ => none
  | .CabsEcast _ _ => none
  | .CabsEbinary _ _ _ => none
  | .CabsEcond _ _ _ => none
  | .CabsEassign _ _ _ => none
  | .CabsEcomma _ _ => none
  | .CabsEassert _ => none
  | .CabsEoffsetof _ _ => none

/-! ### Node-by-node comparison -/

mutual

partial def cmpIdentifier (path : String) (x y : identifier) : Diff :=
  match x, y with
  | .Identifier _ nx, .Identifier _ ny => cmpStr path nx ny

partial def cmpAttributes (path : String) (x y : attributes) : Diff :=
  match x, y with
  | .Attrs xs, .Attrs ys => cmpList path cmpAttribute xs ys

partial def cmpAttribute (path : String) (x y : attribute0) : Diff := do
  cmpOption (field path "attr_ns") cmpIdentifier x.attr_ns y.attr_ns
  cmpIdentifier (field path "attr_id") x.attr_id y.attr_id
  cmpList (field path "attr_args") cmpAttrArg x.attr_args y.attr_args

partial def cmpAttrArg (path : String)
    (x y : CerbLocation.Loc × String × List (CerbLocation.Loc × String)) : Diff := do
  cmpStr (field path "str") x.2.1 y.2.1
  cmpList (field path "tokens") (fun p a b => cmpStr p a.2 b.2) x.2.2 y.2.2

partial def cmpSpecifiers (path : String) (x y : specifiers) : Diff := do
  cmpList (field path "storage_classes") cmpStorageClass
    x.storage_classes y.storage_classes
  cmpList (field path "type_specifiers") cmpTypeSpecifier
    x.type_specifiers y.type_specifiers
  cmpList (field path "type_qualifiers") cmpTypeQualifier
    x.type_qualifiers y.type_qualifiers
  cmpList (field path "function_specifiers") cmpFunctionSpecifier
    x.function_specifiers y.function_specifiers
  cmpList (field path "alignment_specifiers") cmpAlignmentSpecifier
    x.alignment_specifiers y.alignment_specifiers
  cmpAttributes (field path "specifier_attributes")
    x.specifier_attributes y.specifier_attributes

partial def cmpStorageClass (path : String) (x y : storage_class_specifier) : Diff :=
  cmpEnum path "storage_class_specifier" x y

partial def cmpTypeQualifier (path : String) (x y : cabs_type_qualifier) : Diff :=
  match x, y with
  | .Q_Atomic, _ => unsupported "cabs_type_qualifier" "Q_Atomic"
  | _, .Q_Atomic => unsupported "cabs_type_qualifier" "Q_Atomic"
  | _, _ => cmpEnum path "cabs_type_qualifier" x y

partial def cmpFunctionSpecifier (path : String)
    (x y : function_specifier) : Diff :=
  cmpEnum path "function_specifier" x y

partial def cmpAlignmentSpecifier (path : String)
    (x y : alignment_specifier) : Diff :=
  match x, y with
  | .AS_type tx, .AS_type ty => cmpTypeName (field path "type") tx ty
  | .AS_expr ex, .AS_expr ey => cmpExpression (field path "expr") ex ey
  | _, _ => fail path "alignment specifier constructor differs"

partial def cmpTypeSpecifier (path : String)
    (x y : cabs_type_specifier) : Diff :=
  match x, y with
  | .TSpec _ sx, .TSpec _ sy => cmpTypeSpecifier_ path sx sy

partial def cmpTypeSpecifier_ (path : String)
    (x y : cabs_type_specifier_) : Diff :=
  match refusedTypeSpecifier x with
  | some t => unsupported "cabs_type_specifier_" t
  | none =>
    match refusedTypeSpecifier y with
    | some t => unsupported "cabs_type_specifier_" t
    | none =>
      match x, y with
      | .TSpec_struct ax ix mx, .TSpec_struct ay iy my => do
          cmpAttributes (field path "attrs") ax ay
          cmpOption (field path "id") cmpIdentifier ix iy
          cmpOption (field path "members")
            (fun p a b => cmpList p cmpStructDecl a b) mx my
      | .TSpec_union ax ix mx, .TSpec_union ay iy my => do
          cmpAttributes (field path "attrs") ax ay
          cmpOption (field path "id") cmpIdentifier ix iy
          cmpOption (field path "members")
            (fun p a b => cmpList p cmpStructDecl a b) mx my
      | .TSpec_name ix, .TSpec_name iy => cmpIdentifier (field path "id") ix iy
      | .TSpec_void, .TSpec_void => .ok ()
      | .TSpec_char, .TSpec_char => .ok ()
      | .TSpec_short, .TSpec_short => .ok ()
      | .TSpec_int, .TSpec_int => .ok ()
      | .TSpec_long, .TSpec_long => .ok ()
      | .TSpec_float, .TSpec_float => .ok ()
      | .TSpec_double, .TSpec_double => .ok ()
      | .TSpec_signed, .TSpec_signed => .ok ()
      | .TSpec_unsigned, .TSpec_unsigned => .ok ()
      | _, _ => fail path "type specifier constructor differs"

partial def cmpStructDecl (path : String)
    (x y : struct_declaration) : Diff :=
  match x, y with
  | .Struct_assert _, _ => unsupported "struct_declaration" "Struct_assert"
  | _, .Struct_assert _ => unsupported "struct_declaration" "Struct_assert"
  | .Struct_declaration ax sx tx qx gx dx,
    .Struct_declaration ay sy ty qy gy dy => do
      cmpAttributes (field path "attrs") ax ay
      cmpAttributes (field path "specifier_attrs") sx sy
      cmpList (field path "type_specifiers") cmpTypeSpecifier tx ty
      cmpList (field path "type_qualifiers") cmpTypeQualifier qx qy
      cmpList (field path "alignment_specifiers") cmpAlignmentSpecifier gx gy
      cmpList (field path "declarators") cmpStructDeclarator dx dy

partial def cmpStructDeclarator (path : String)
    (x y : struct_declarator) : Diff :=
  match x, y with
  | .SDecl_simple dx, .SDecl_simple dy => cmpDeclarator (field path "declarator") dx dy
  | .SDecl_bitfield _ _, _ => unsupported "struct_declarator" "SDecl_bitfield"
  | _, .SDecl_bitfield _ _ => unsupported "struct_declarator" "SDecl_bitfield"

partial def cmpDeclarator (path : String) (x y : declarator) : Diff :=
  match x, y with
  | .Declarator px dx, .Declarator py dy => do
      cmpOption (field path "pointer") cmpPointerDeclarator px py
      cmpDirectDeclarator (field path "direct") dx dy

partial def cmpDirectDeclarator (path : String)
    (x y : direct_declarator) : Diff :=
  match x, y with
  | .DDecl_identifier ax ix, .DDecl_identifier ay iy => do
      cmpAttributes (field path "attrs") ax ay
      cmpIdentifier (field path "id") ix iy
  | .DDecl_declarator dx, .DDecl_declarator dy =>
    cmpDeclarator (field path "declarator") dx dy
  | .DDecl_array dx ax, .DDecl_array dy ay => do
      cmpDirectDeclarator (field path "direct") dx dy
      cmpArrayDeclarator (field path "array") ax ay
  | .DDecl_function dx px, .DDecl_function dy py => do
      cmpDirectDeclarator (field path "direct") dx dy
      cmpParameterTypeList (field path "params") px py
  | _, _ => fail path "direct declarator constructor differs"

partial def cmpArrayDeclarator (path : String)
    (x y : array_declarator) : Diff :=
  match x, y with
  | .ADecl _ ax qx sx zx, .ADecl _ ay qy sy zy => do
      cmpAttributes (field path "attrs") ax ay
      cmpList (field path "type_qualifiers") cmpTypeQualifier qx qy
      cmpBool (field path "is_static") sx sy
      cmpOption (field path "size") cmpArrayDeclaratorSize zx zy

partial def cmpArrayDeclaratorSize (path : String)
    (x y : array_declarator_size) : Diff :=
  match x, y with
  | .ADeclSize_expression ex, .ADeclSize_expression ey =>
    cmpExpression (field path "expr") ex ey
  | .ADeclSize_asterisk, _ => unsupported "array_declarator_size" "ADeclSize_asterisk"
  | _, .ADeclSize_asterisk => unsupported "array_declarator_size" "ADeclSize_asterisk"

partial def cmpPointerDeclarator (path : String)
    (x y : pointer_declarator) : Diff :=
  match x, y with
  | .PDecl _ ax qx ix, .PDecl _ ay qy iy => do
      cmpAttributes (field path "attrs") ax ay
      cmpList (field path "type_qualifiers") cmpTypeQualifier qx qy
      cmpOption (field path "pointer") cmpPointerDeclarator ix iy

partial def cmpParameterTypeList (path : String)
    (x y : parameter_type_list) : Diff :=
  match x, y with
  | .Params px vx ax, .Params py vy ay => do
      cmpList (field path "params") cmpParameterDeclaration px py
      cmpBool (field path "is_variadic") vx vy
      cmpAttributes (field path "attrs") ax ay

partial def cmpParameterDeclaration (path : String)
    (x y : parameter_declaration) : Diff :=
  match x, y with
  | .PDeclaration_decl ax sx dx, .PDeclaration_decl ay sy dy => do
      cmpAttributes (field path "attrs") ax ay
      cmpSpecifiers (field path "specifiers") sx sy
      cmpDeclarator (field path "declarator") dx dy
  | .PDeclaration_abs_decl ax sx dx, .PDeclaration_abs_decl ay sy dy => do
      cmpAttributes (field path "attrs") ax ay
      cmpSpecifiers (field path "specifiers") sx sy
      cmpOption (field path "abstract_declarator") cmpAbstractDeclarator dx dy
  | _, _ => fail path "parameter declaration constructor differs"

partial def cmpTypeName (path : String) (x y : type_name) : Diff :=
  match x, y with
  | .Type_name ax sx qx gx dx, .Type_name ay sy qy gy dy => do
      cmpAttributes (field path "specifier_attrs") ax ay
      cmpList (field path "type_specifiers") cmpTypeSpecifier sx sy
      cmpList (field path "type_qualifiers") cmpTypeQualifier qx qy
      cmpList (field path "alignment_specifiers") cmpAlignmentSpecifier gx gy
      cmpOption (field path "abstract_declarator") cmpAbstractDeclarator dx dy

partial def cmpAbstractDeclarator (path : String)
    (x y : abstract_declarator) : Diff :=
  match x, y with
  | .AbsDecl_pointer px, .AbsDecl_pointer py =>
    cmpPointerDeclarator (field path "pointer") px py
  | .AbsDecl_direct _ _, _ => unsupported "abstract_declarator" "AbsDecl_direct"
  | _, .AbsDecl_direct _ _ => unsupported "abstract_declarator" "AbsDecl_direct"

partial def cmpDirectAbstractDeclarator (_path : String)
    (x y : direct_abstract_declarator) : Diff :=
  match x, y with
  | .DAbs_abs_declarator _, _ =>
    unsupported "direct_abstract_declarator" "DAbs_abs_declarator"
  | _, .DAbs_abs_declarator _ =>
    unsupported "direct_abstract_declarator" "DAbs_abs_declarator"
  | .DAbs_array _ _, _ => unsupported "direct_abstract_declarator" "DAbs_array"
  | _, .DAbs_array _ _ => unsupported "direct_abstract_declarator" "DAbs_array"
  | .DAbs_function _ _, _ => unsupported "direct_abstract_declarator" "DAbs_function"

partial def cmpInitializer (path : String) (x y : initializer_) : Diff :=
  match x, y with
  | .Init_expr ex, .Init_expr ey => cmpExpression (field path "expr") ex ey
  | .Init_list _ xs, .Init_list _ ys =>
    cmpList (field path "inits") cmpInitPair xs ys
  | _, _ => fail path "initializer constructor differs"

partial def cmpInitPair (path : String)
    (x y : Option (List designator) × initializer_) : Diff := do
  cmpOption (field path "designators")
    (fun p a b => cmpList p cmpDesignator a b) x.1 y.1
  cmpInitializer (field path "init") x.2 y.2

partial def cmpDesignator (path : String) (x y : designator) : Diff :=
  match x, y with
  | .Desig_member ix, .Desig_member iy => cmpIdentifier (field path "member") ix iy
  | .Desig_array _, _ => unsupported "designator" "Desig_array"
  | _, .Desig_array _ => unsupported "designator" "Desig_array"

partial def cmpStaticAssert (path : String)
    (x y : static_assert_declaration) : Diff :=
  match x, y with
  | .Static_assert ex mx, .Static_assert ey my => do
      cmpExpression (field path "expr") ex ey
      cmpStringLiteral (field path "msg") mx my

partial def cmpDeclaration (path : String) (x y : cabs_declaration) : Diff :=
  match x, y with
  | .Declaration_attribute _, _ =>
    unsupported "cabs_declaration" "Declaration_attribute"
  | _, .Declaration_attribute _ =>
    unsupported "cabs_declaration" "Declaration_attribute"
  | .Declaration_base ax sx ix, .Declaration_base ay sy iy => do
      cmpAttributes (field path "attrs") ax ay
      cmpSpecifiers (field path "specifiers") sx sy
      cmpList (field path "init_declarators") cmpInitDeclarator ix iy
  | .Declaration_static_assert ax, .Declaration_static_assert ay =>
    cmpStaticAssert (field path "assert") ax ay
  | _, _ => fail path "declaration constructor differs"

partial def cmpInitDeclarator (path : String) (x y : init_declarator) : Diff :=
  match x, y with
  | .InitDecl _ dx ix, .InitDecl _ dy iy => do
      cmpDeclarator (field path "declarator") dx dy
      cmpOption (field path "initializer") cmpInitializer ix iy

partial def cmpStatement (path : String) (x y : cabs_statement) : Diff :=
  match x, y with
  | .CabsStatement _ ax sx, .CabsStatement _ ay sy => do
      cmpAttributes (field path "attrs") ax ay
      cmpStatement_ (field path "stmt") sx sy

partial def cmpStatement_ (path : String) (x y : cabs_statement_) : Diff :=
  match refusedStatementTag x with
  | some t => unsupported "cabs_statement_" t
  | none =>
    match refusedStatementTag y with
    | some t => unsupported "cabs_statement_" t
    | none =>
      match x, y with
      | .CabsSblock xs, .CabsSblock ys =>
        cmpList (field path "stmts") cmpStatement xs ys
      | .CabsSdecl dx, .CabsSdecl dy =>
        cmpDeclaration (field path "decl") dx dy
      | .CabsSnull, .CabsSnull => .ok ()
      | .CabsSexpr ex, .CabsSexpr ey => cmpExpression (field path "expr") ex ey
      | .CabsSif cx tx ox, .CabsSif cy ty oy => do
          cmpExpression (field path "cond") cx cy
          cmpStatement (field path "then") tx ty
          cmpOption (field path "else") cmpStatement ox oy
      | .CabsSwhile cx bx, .CabsSwhile cy bd => do
          cmpExpression (field path "cond") cx cy
          cmpStatement (field path "body") bx bd
      | .CabsSdo cx bx, .CabsSdo cy bd => do
          cmpExpression (field path "cond") cx cy
          cmpStatement (field path "body") bx bd
      | .CabsSfor ix cx sx bx, .CabsSfor iy cy sy bd => do
          cmpOption (field path "init") cmpForClause ix iy
          cmpOption (field path "cond") cmpExpression cx cy
          cmpOption (field path "step") cmpExpression sx sy
          cmpStatement (field path "body") bx bd
      | .CabsScontinue, .CabsScontinue => .ok ()
      | .CabsSbreak, .CabsSbreak => .ok ()
      | .CabsSreturn ox, .CabsSreturn oy =>
        cmpOption (field path "expr") cmpExpression ox oy
      | _, _ => fail path "statement constructor differs"

partial def cmpForClause (path : String) (x y : for_clause) : Diff :=
  match x, y with
  | .FC_expr ex, .FC_expr ey => cmpExpression (field path "expr") ex ey
  | .FC_decl _ dx, .FC_decl _ dy => cmpDeclaration (field path "decl") dx dy
  | _, _ => fail path "for clause constructor differs"

partial def cmpExpression (path : String) (x y : cabs_expression) : Diff :=
  match x, y with
  | .CabsExpression _ ex, .CabsExpression _ ey =>
    cmpExpression_ (field path "expr") ex ey

partial def cmpExpression_ (path : String) (x y : cabs_expression_) : Diff :=
  match refusedExpressionTag x with
  | some t => unsupported "cabs_expression_" t
  | none =>
    match refusedExpressionTag y with
    | some t => unsupported "cabs_expression_" t
    | none =>
      match x, y with
      | .CabsEident ix, .CabsEident iy => cmpIdentifier (field path "id") ix iy
      | .CabsEconst vx, .CabsEconst vy => cmpConstant (field path "val") vx vy
      | .CabsEstring vx, .CabsEstring vy =>
        cmpStringLiteral (field path "val") vx vy
      | .CabsEsubscript ax ix, .CabsEsubscript ay iy => do
          cmpExpression (field path "arr") ax ay
          cmpExpression (field path "idx") ix iy
      | .CabsEcall fx ax wx, .CabsEcall fy ay wy => do
          cmpExpression (field path "fun") fx fy
          cmpList (field path "args") cmpExpression ax ay
          cmpOption (field path "attrs") cmpAttributes wx wy
      | .CabsEmemberof ex ix, .CabsEmemberof ey iy => do
          cmpExpression (field path "expr") ex ey
          cmpIdentifier (field path "member") ix iy
      | .CabsEmemberofptr ex ix, .CabsEmemberofptr ey iy => do
          cmpExpression (field path "expr") ex ey
          cmpIdentifier (field path "member") ix iy
      | .CabsEpostincr ex, .CabsEpostincr ey =>
        cmpExpression (field path "expr") ex ey
      | .CabsEpostdecr ex, .CabsEpostdecr ey =>
        cmpExpression (field path "expr") ex ey
      | .CabsEpreincr ex, .CabsEpreincr ey =>
        cmpExpression (field path "expr") ex ey
      | .CabsEpredecr ex, .CabsEpredecr ey =>
        cmpExpression (field path "expr") ex ey
      | .CabsEunary ox ex, .CabsEunary oy ey => do
          cmpEnum (field path "op") "cabs_unary_operator" ox oy
          cmpExpression (field path "expr") ex ey
      | .CabsEsizeof_expr ex, .CabsEsizeof_expr ey =>
        cmpExpression (field path "expr") ex ey
      | .CabsEsizeof_type tx, .CabsEsizeof_type ty =>
        cmpTypeName (field path "type") tx ty
      | .CabsEalignof tx, .CabsEalignof ty =>
        cmpTypeName (field path "type") tx ty
      | .CabsEcast tx ex, .CabsEcast ty ey => do
          cmpTypeName (field path "type") tx ty
          cmpExpression (field path "expr") ex ey
      | .CabsEbinary ox lx rx, .CabsEbinary oy ly ry => do
          cmpEnum (field path "op") "cabs_binary_operator" ox oy
          cmpExpression (field path "lhs") lx ly
          cmpExpression (field path "rhs") rx ry
      | .CabsEcond cx tx ex, .CabsEcond cy ty ey => do
          cmpExpression (field path "cond") cx cy
          cmpExpression (field path "then") tx ty
          cmpExpression (field path "else") ex ey
      | .CabsEassign ox lx rx, .CabsEassign oy ly ry => do
          cmpEnum (field path "op") "cabs_assignment_operator" ox oy
          cmpExpression (field path "lhs") lx ly
          cmpExpression (field path "rhs") rx ry
      | .CabsEcomma lx rx, .CabsEcomma ly ry => do
          cmpExpression (field path "lhs") lx ly
          cmpExpression (field path "rhs") rx ry
      | .CabsEassert ex, .CabsEassert ey => cmpExpression (field path "expr") ex ey
      | .CabsEoffsetof tx ix, .CabsEoffsetof ty iy => do
          cmpTypeName (field path "type") tx ty
          cmpIdentifier (field path "member") ix iy
      | _, _ => fail path "expression constructor differs"

partial def cmpConstant (path : String) (x y : cabs_constant) : Diff :=
  match x, y with
  | .CabsFloating_const _, _ => unsupported "cabs_constant" "CabsFloating_const"
  | _, .CabsFloating_const _ => unsupported "cabs_constant" "CabsFloating_const"
  | .CabsInteger_const (sx, fx), .CabsInteger_const (sy, fy) => do
      cmpStr (field path "text") sx sy
      cmpOption (field path "suffix") cmpIntegerSuffix fx fy
  | .CabsCharacter_const (px, cx), .CabsCharacter_const (py, cy) => do
      cmpOption (field path "prefix") cmpCharacterPrefix px py
      cmpStr (field path "text") cx cy
  | _, _ => fail path "constant constructor differs"

partial def cmpIntegerSuffix (path : String) (x y : cabs_integer_suffix) : Diff :=
  cmpEnum path "cabs_integer_suffix" x y

partial def cmpCharacterPrefix (path : String)
    (x y : cabs_character_prefix) : Diff :=
  cmpEnum path "cabs_character_prefix" x y

partial def cmpEncodingPrefix (path : String)
    (x y : cabs_encoding_prefix) : Diff :=
  cmpEnum path "cabs_encoding_prefix" x y

partial def cmpStringLiteral (path : String) (x y : cabs_string_literal) : Diff := do
  cmpOption (field path "encoding") cmpEncodingPrefix x.1 y.1
  cmpList (field path "parts")
    (fun p a b => cmpList p cmpStr a.2 b.2) x.2 y.2

partial def cmpFunctionDef (path : String)
    (x y : function_definition) : Diff :=
  match x, y with
  | .FunDef _ ax sx dx bx, .FunDef _ ay sy dy bd => do
      cmpAttributes (field path "attrs") ax ay
      cmpSpecifiers (field path "specifiers") sx sy
      cmpDeclarator (field path "declarator") dx dy
      cmpStatement (field path "body") bx bd

partial def cmpExternalDeclaration (path : String)
    (x y : external_declaration) : Diff :=
  match x, y with
  | .EDecl_decl dx, .EDecl_decl dy => cmpDeclaration (field path "decl") dx dy
  | .EDecl_func fx, .EDecl_func fy => cmpFunctionDef (field path "def") fx fy
  | .EDecl_magic _, _ => unsupported "external_declaration" "EDecl_magic"
  | _, .EDecl_magic _ => unsupported "external_declaration" "EDecl_magic"
  | .EDecl_funcCN _, _ => unsupported "external_declaration" "EDecl_funcCN"
  | _, .EDecl_funcCN _ => unsupported "external_declaration" "EDecl_funcCN"
  | .EDecl_lemmaCN _, _ => unsupported "external_declaration" "EDecl_lemmaCN"
  | _, .EDecl_lemmaCN _ => unsupported "external_declaration" "EDecl_lemmaCN"
  | .EDecl_predCN _, _ => unsupported "external_declaration" "EDecl_predCN"
  | _, .EDecl_predCN _ => unsupported "external_declaration" "EDecl_predCN"
  | .EDecl_datatypeCN _, _ => unsupported "external_declaration" "EDecl_datatypeCN"
  | _, .EDecl_datatypeCN _ => unsupported "external_declaration" "EDecl_datatypeCN"
  | .EDecl_type_synCN _, _ => unsupported "external_declaration" "EDecl_type_synCN"
  | _, .EDecl_type_synCN _ => unsupported "external_declaration" "EDecl_type_synCN"
  | .EDecl_fun_specCN _, _ => unsupported "external_declaration" "EDecl_fun_specCN"
  | _, .EDecl_fun_specCN _ => unsupported "external_declaration" "EDecl_fun_specCN"
  | _, _ => fail path "external declaration constructor differs"

end

/-- Structural agreement of two translation units. The error string names the
first differing path, or is `unsupported <Node> <tag>`. -/
def compareTranslationUnit (x y : translation_unit) : Diff :=
  match x, y with
  | .TUnit xs, .TUnit ys => cmpList "decls" cmpExternalDeclaration xs ys

/-! ## Constructor-tag histogram

The counter runs over the decoded Lean value, so nullary constructors encoded
as bare JSON strings are counted like any other. Location payloads are never
traversed (`Loc_unknown`/`Loc_point`/`Loc_region`/`Loc_regions`,
`NoCursor`/`PointCursor`/`RegionCursor`), and structures emit their Lean
constructor tag (`specifiers`, `attribute0`), the same spelling on both sides
because both sides are decoded Lean values. Operator, suffix and prefix enums
are constructors of the AST too and are counted. -/

mutual

partial def tagListIdentifier (_ : identifier) : List String := ["Identifier"]

partial def tagListAttributes (x : attributes) : List String :=
  match x with
  | .Attrs xs => "Attrs" :: xs.flatMap tagListAttribute

partial def tagListAttribute (x : attribute0) : List String :=
   "attribute0" :: (match x.attr_ns with | none => [] | some i => tagListIdentifier i)

partial def tagListSpecifiers (x : specifiers) : List String :=
  "specifiers"
    :: (x.storage_classes.map tagStorageClass
      ++ x.type_specifiers.flatMap tagListTypeSpecifier
      ++ x.type_qualifiers.map tagTypeQualifier
      ++ x.function_specifiers.map tagFunctionSpecifier
      ++ x.alignment_specifiers.flatMap tagListAlignmentSpecifier
      ++ tagListAttributes x.specifier_attributes)

partial def tagListTypeSpecifier (x : cabs_type_specifier) : List String :=
  match x with
  | .TSpec _ s => "TSpec" :: tagListTypeSpecifier_ s

partial def tagListTypeSpecifier_ (x : cabs_type_specifier_) : List String :=
  match x with
  | .TSpec_void => ["TSpec_void"]
  | .TSpec_char => ["TSpec_char"]
  | .TSpec_short => ["TSpec_short"]
  | .TSpec_int => ["TSpec_int"]
  | .TSpec_long => ["TSpec_long"]
  | .TSpec_float => ["TSpec_float"]
  | .TSpec_double => ["TSpec_double"]
  | .TSpec_signed => ["TSpec_signed"]
  | .TSpec_unsigned => ["TSpec_unsigned"]
  | .TSpec_Bool => ["TSpec_Bool"]
  | .TSpec_Complex => ["TSpec_Complex"]
  | .TSpec_Atomic t => "TSpec_Atomic" :: tagListTypeName t
  | .TSpec_struct a i m =>
    "TSpec_struct" :: (tagListAttributes a
      ++ (match i with | none => [] | some i => tagListIdentifier i)
      ++ (match m with | none => [] | some ds => ds.flatMap tagListStructDecl))
  | .TSpec_union a i m =>
    "TSpec_union" :: (tagListAttributes a
      ++ (match i with | none => [] | some i => tagListIdentifier i)
      ++ (match m with | none => [] | some ds => ds.flatMap tagListStructDecl))
  | .TSpec_enum a i es =>
    "TSpec_enum" :: (tagListAttributes a
      ++ (match i with | none => [] | some i => tagListIdentifier i)
      ++ (match es with
          | none => []
          | some es => es.flatMap (fun p =>
              tagListIdentifier p.1 ++ tagListAttributes p.2.1
                ++ (match p.2.2 with | none => [] | some e => tagListExpression e))))
  | .TSpec_name i => "TSpec_name" :: tagListIdentifier i
  | .TSpec_typeof_expr e => "TSpec_typeof_expr" :: tagListExpression e
  | .TSpec_typeof_type t => "TSpec_typeof_type" :: tagListTypeName t

partial def tagListStructDecl (x : struct_declaration) : List String :=
  match x with
  | .Struct_declaration a s ts qs gs ds =>
    "Struct_declaration" :: (tagListAttributes a ++ tagListAttributes s
      ++ ts.flatMap tagListTypeSpecifier
      ++ qs.map tagTypeQualifier
      ++ gs.flatMap tagListAlignmentSpecifier
      ++ ds.flatMap tagListStructDeclarator)
  | .Struct_assert a => "Struct_assert" :: tagListStaticAssert a

partial def tagListStructDeclarator (x : struct_declarator) : List String :=
  match x with
  | .SDecl_simple d => "SDecl_simple" :: tagListDeclarator d
  | .SDecl_bitfield d e =>
    "SDecl_bitfield" :: ((match d with | none => [] | some d => tagListDeclarator d)
      ++ tagListExpression e)

partial def tagListAlignmentSpecifier (x : alignment_specifier) : List String :=
  match x with
  | .AS_type t => "AS_type" :: tagListTypeName t
  | .AS_expr e => "AS_expr" :: tagListExpression e

partial def tagListDeclarator (x : declarator) : List String :=
  match x with
  | .Declarator p d =>
    "Declarator" :: ((match p with | none => [] | some p => tagListPointerDeclarator p)
      ++ tagListDirectDeclarator d)

partial def tagListDirectDeclarator (x : direct_declarator) : List String :=
  match x with
  | .DDecl_identifier a i =>
    "DDecl_identifier" :: (tagListAttributes a ++ tagListIdentifier i)
  | .DDecl_declarator d => "DDecl_declarator" :: tagListDeclarator d
  | .DDecl_array d a =>
    "DDecl_array" :: (tagListDirectDeclarator d ++ tagListArrayDeclarator a)
  | .DDecl_function d p =>
    "DDecl_function" :: (tagListDirectDeclarator d ++ tagListParameterTypeList p)

partial def tagListArrayDeclarator (x : array_declarator) : List String :=
  match x with
  | .ADecl _ a qs _ z =>
    "ADecl" :: (tagListAttributes a
      ++ qs.map tagTypeQualifier
      ++ (match z with | none => [] | some z => tagListArrayDeclaratorSize z))

partial def tagListArrayDeclaratorSize (x : array_declarator_size) : List String :=
  match x with
  | .ADeclSize_expression e => "ADeclSize_expression" :: tagListExpression e
  | .ADeclSize_asterisk => ["ADeclSize_asterisk"]

partial def tagListPointerDeclarator (x : pointer_declarator) : List String :=
  match x with
  | .PDecl _ a qs i =>
    "PDecl" :: (tagListAttributes a
      ++ qs.map tagTypeQualifier
      ++ (match i with | none => [] | some i => tagListPointerDeclarator i))

partial def tagListParameterTypeList (x : parameter_type_list) : List String :=
  match x with
  | .Params ps _ a =>
    "Params" :: (ps.flatMap tagListParameterDeclaration ++ tagListAttributes a)

partial def tagListParameterDeclaration (x : parameter_declaration) : List String :=
  match x with
  | .PDeclaration_decl a s d =>
    "PDeclaration_decl" :: (tagListAttributes a ++ tagListSpecifiers s
      ++ tagListDeclarator d)
  | .PDeclaration_abs_decl a s d =>
    "PDeclaration_abs_decl" :: (tagListAttributes a ++ tagListSpecifiers s
      ++ (match d with | none => [] | some d => tagListAbstractDeclarator d))

partial def tagListTypeName (x : type_name) : List String :=
  match x with
  | .Type_name a ts qs gs d =>
    "Type_name" :: (tagListAttributes a
      ++ ts.flatMap tagListTypeSpecifier
      ++ qs.map tagTypeQualifier
      ++ gs.flatMap tagListAlignmentSpecifier
      ++ (match d with | none => [] | some d => tagListAbstractDeclarator d))

partial def tagListAbstractDeclarator (x : abstract_declarator) : List String :=
  match x with
  | .AbsDecl_pointer p => "AbsDecl_pointer" :: tagListPointerDeclarator p
  | .AbsDecl_direct p d =>
    "AbsDecl_direct" :: ((match p with | none => [] | some p => tagListPointerDeclarator p)
      ++ tagListDirectAbstractDeclarator d)

partial def tagListDirectAbstractDeclarator (x : direct_abstract_declarator) : List String :=
  match x with
  | .DAbs_abs_declarator d => "DAbs_abs_declarator" :: tagListAbstractDeclarator d
  | .DAbs_array d a =>
    "DAbs_array" :: ((match d with | none => [] | some d => tagListDirectAbstractDeclarator d)
      ++ tagListArrayDeclarator a)
  | .DAbs_function d p =>
    "DAbs_function" :: ((match d with | none => [] | some d => tagListDirectAbstractDeclarator d)
      ++ tagListParameterTypeList p)

partial def tagListInitializer (x : initializer_) : List String :=
  match x with
  | .Init_expr e => "Init_expr" :: tagListExpression e
  | .Init_list _ xs =>
    "Init_list" :: xs.flatMap (fun p =>
      (match p.1 with | none => [] | some ds => ds.flatMap tagListDesignator)
      ++ tagListInitializer p.2)

partial def tagListDesignator (x : designator) : List String :=
  match x with
  | .Desig_array e => "Desig_array" :: tagListExpression e
  | .Desig_member i => "Desig_member" :: tagListIdentifier i

partial def tagListStaticAssert (x : static_assert_declaration) : List String :=
  match x with
  | .Static_assert e m =>
    "Static_assert" :: (tagListExpression e ++ tagListStringLiteral m)

partial def tagListDeclaration (x : cabs_declaration) : List String :=
  match x with
  | .Declaration_base a s is =>
    "Declaration_base" :: (tagListAttributes a ++ tagListSpecifiers s
      ++ is.flatMap tagListInitDeclarator)
  | .Declaration_static_assert a =>
    "Declaration_static_assert" :: tagListStaticAssert a
  | .Declaration_attribute a => "Declaration_attribute" :: tagListAttributes a

partial def tagListInitDeclarator (x : init_declarator) : List String :=
  match x with
  | .InitDecl _ d i =>
    "InitDecl" :: (tagListDeclarator d
      ++ (match i with | none => [] | some i => tagListInitializer i))

partial def tagListStatement (x : cabs_statement) : List String :=
  match x with
  | .CabsStatement _ a s =>
    "CabsStatement" :: (tagListAttributes a ++ tagListStatement_ s)

partial def tagListStatement_ (x : cabs_statement_) : List String :=
  match x with
  | .CabsSlabel i s =>
    "CabsSlabel" :: (tagListIdentifier i ++ tagListStatement s)
  | .CabsScase e s => "CabsScase" :: (tagListExpression e ++ tagListStatement s)
  | .CabsSdefault s => "CabsSdefault" :: tagListStatement s
  | .CabsSblock ss => "CabsSblock" :: ss.flatMap tagListStatement
  | .CabsSdecl d => "CabsSdecl" :: tagListDeclaration d
  | .CabsSnull => ["CabsSnull"]
  | .CabsSexpr e => "CabsSexpr" :: tagListExpression e
  | .CabsSif c t e =>
    "CabsSif" :: (tagListExpression c ++ tagListStatement t
      ++ (match e with | none => [] | some e => tagListStatement e))
  | .CabsSswitch e s => "CabsSswitch" :: (tagListExpression e ++ tagListStatement s)
  | .CabsSwhile c b => "CabsSwhile" :: (tagListExpression c ++ tagListStatement b)
  | .CabsSdo c b => "CabsSdo" :: (tagListExpression c ++ tagListStatement b)
  | .CabsSfor i c s b =>
    "CabsSfor" :: ((match i with | none => [] | some i => tagListForClause i)
      ++ (match c with | none => [] | some c => tagListExpression c)
      ++ (match s with | none => [] | some s => tagListExpression s)
      ++ tagListStatement b)
  | .CabsSgoto i => "CabsSgoto" :: tagListIdentifier i
  | .CabsScontinue => ["CabsScontinue"]
  | .CabsSbreak => ["CabsSbreak"]
  | .CabsSreturn e =>
    "CabsSreturn" :: (match e with | none => [] | some e => tagListExpression e)
  | .CabsSpar ss => "CabsSpar" :: ss.flatMap tagListStatement
  | .CabsSasm _ _ _ => ["CabsSasm"]
  | .CabsScaseGNU l h s =>
    "CabsScaseGNU" :: (tagListExpression l ++ tagListExpression h
      ++ tagListStatement s)
  | .CabsSmarker s => "CabsSmarker" :: tagListStatement s

partial def tagListForClause (x : for_clause) : List String :=
  match x with
  | .FC_expr e => "FC_expr" :: tagListExpression e
  | .FC_decl _ d => "FC_decl" :: tagListDeclaration d

partial def tagListExpression (x : cabs_expression) : List String :=
  match x with
  | .CabsExpression _ e => "CabsExpression" :: tagListExpression_ e

partial def tagListExpression_ (x : cabs_expression_) : List String :=
  match x with
  | .CabsEident i => "CabsEident" :: tagListIdentifier i
  | .CabsEconst v => "CabsEconst" :: tagListConstant v
  | .CabsEstring v => "CabsEstring" :: tagListStringLiteral v
  | .CabsEgeneric e as =>
    "CabsEgeneric" :: (tagListExpression e ++ as.flatMap tagListGenericAssoc)
  | .CabsEsubscript a i =>
    "CabsEsubscript" :: (tagListExpression a ++ tagListExpression i)
  | .CabsEcall f as a =>
    "CabsEcall" :: (tagListExpression f ++ as.flatMap tagListExpression
      ++ (match a with | none => [] | some a => tagListAttributes a))
  | .CabsEmemberof e i =>
    "CabsEmemberof" :: (tagListExpression e ++ tagListIdentifier i)
  | .CabsEmemberofptr e i =>
    "CabsEmemberofptr" :: (tagListExpression e ++ tagListIdentifier i)
  | .CabsEpostincr e => "CabsEpostincr" :: tagListExpression e
  | .CabsEpostdecr e => "CabsEpostdecr" :: tagListExpression e
  | .CabsEcompound t inits =>
    "CabsEcompound" :: (tagListTypeName t ++ inits.flatMap (fun p =>
      (match p.1 with | none => [] | some ds => ds.flatMap tagListDesignator)
      ++ tagListInitializer p.2))
  | .CabsEpreincr e => "CabsEpreincr" :: tagListExpression e
  | .CabsEpredecr e => "CabsEpredecr" :: tagListExpression e
  | .CabsEunary o e =>
    "CabsEunary" :: (tagUnaryOperator o :: tagListExpression e)
  | .CabsEsizeof_expr e => "CabsEsizeof_expr" :: tagListExpression e
  | .CabsEsizeof_type t => "CabsEsizeof_type" :: tagListTypeName t
  | .CabsEalignof t => "CabsEalignof" :: tagListTypeName t
  | .CabsEcast t e => "CabsEcast" :: (tagListTypeName t ++ tagListExpression e)
  | .CabsEbinary o l r =>
    "CabsEbinary" :: (tagBinaryOperator o :: tagListExpression l
      ++ tagListExpression r)
  | .CabsEcond c t e =>
    "CabsEcond" :: (tagListExpression c ++ tagListExpression t
      ++ tagListExpression e)
  | .CabsEassign o l r =>
    "CabsEassign" :: (tagAssignmentOperator o :: tagListExpression l
      ++ tagListExpression r)
  | .CabsEcomma l r => "CabsEcomma" :: (tagListExpression l ++ tagListExpression r)
  | .CabsEassert e => "CabsEassert" :: tagListExpression e
  | .CabsEoffsetof t i =>
    "CabsEoffsetof" :: (tagListTypeName t ++ tagListIdentifier i)
  | .CabsEva_start e i =>
    "CabsEva_start" :: (tagListExpression e ++ tagListIdentifier i)
  | .CabsEva_copy a b =>
    "CabsEva_copy" :: (tagListExpression a ++ tagListExpression b)
  | .CabsEva_arg e t => "CabsEva_arg" :: (tagListExpression e ++ tagListTypeName t)
  | .CabsEva_end e => "CabsEva_end" :: tagListExpression e
  | .CabsEprint_type e => "CabsEprint_type" :: tagListExpression e
  | .CabsEbmc_assume e => "CabsEbmc_assume" :: tagListExpression e
  | .CabsElabel_addressGNU i => "CabsElabel_addressGNU" :: tagListIdentifier i
  | .CabsEgcc_statement ss => "CabsEgcc_statement" :: ss.flatMap tagListStatement
  | .CabsEcondGNU c e =>
    "CabsEcondGNU" :: (tagListExpression c ++ tagListExpression e)
  | .CabsEbuiltinGNU b => "CabsEbuiltinGNU" :: tagListGnuBuiltin b

partial def tagListGenericAssoc (x : cabs_generic_association) : List String :=
  match x with
  | .GA_type t e => "GA_type" :: (tagListTypeName t ++ tagListExpression e)
  | .GA_default e => "GA_default" :: tagListExpression e

partial def tagListGnuBuiltin (x : gnu_builtin_function) : List String :=
  match x with
  | .GNUbuiltin_types_compatible_p a b =>
    "GNUbuiltin_types_compatible_p" :: (tagListTypeName a ++ tagListTypeName b)
  | .GNUbuiltin_choose_expr c t e =>
    "GNUbuiltin_choose_expr" :: (tagListExpression c ++ tagListExpression t
      ++ tagListExpression e)

partial def tagListConstant (x : cabs_constant) : List String :=
  match x with
  | .CabsInteger_const (_, s) =>
    "CabsInteger_const" ::
      (match s with | none => [] | some s => [tagIntegerSuffix s])
  | .CabsFloating_const (_, s) =>
    "CabsFloating_const" ::
      (match s with | none => [] | some s => [tagFloatingSuffix s])
  | .CabsCharacter_const (p, _) =>
    "CabsCharacter_const" ::
      (match p with | none => [] | some p => [tagCharacterPrefix p])

partial def tagListStringLiteral (x : cabs_string_literal) : List String :=
  match x with
  | (enc, _) =>
    match enc with | none => [] | some e => [tagEncodingPrefix e]

partial def tagListFunctionDef (x : function_definition) : List String :=
  match x with
  | .FunDef _ a s d b =>
    "FunDef" :: (tagListAttributes a ++ tagListSpecifiers s
      ++ tagListDeclarator d ++ tagListStatement b)

partial def tagListExternalDeclaration (x : external_declaration) : List String :=
  match x with
  | .EDecl_func f => "EDecl_func" :: tagListFunctionDef f
  | .EDecl_decl d => "EDecl_decl" :: tagListDeclaration d
  | .EDecl_magic _ => ["EDecl_magic"]
  | .EDecl_funcCN _ => ["EDecl_funcCN"]
  | .EDecl_lemmaCN _ => ["EDecl_lemmaCN"]
  | .EDecl_predCN _ => ["EDecl_predCN"]
  | .EDecl_datatypeCN _ => ["EDecl_datatypeCN"]
  | .EDecl_type_synCN _ => ["EDecl_type_synCN"]
  | .EDecl_fun_specCN _ => ["EDecl_fun_specCN"]

partial def tagListTranslationUnit (x : translation_unit) : List String :=
  match x with
  | .TUnit ds => "TUnit" :: ds.flatMap tagListExternalDeclaration

end

private partial def bumpCount (t : String) : List (String × Nat) → List (String × Nat)
  | [] => [(t, 1)]
  | (k, n) :: rest =>
    if k == t then (k, n + 1) :: rest else (k, n) :: bumpCount t rest

/-- Constructor-tag histogram of a translation unit. -/
def tagCounts (tu : translation_unit) : List (String × Nat) :=
  (tagListTranslationUnit tu).foldl (fun acc t => bumpCount t acc) []

def lookupCount (tag : String) (counts : List (String × Nat)) : Nat :=
  match counts.find? (fun p => p.1 == tag) with
  | some p => p.2
  | none => 0

def totalCount (counts : List (String × Nat)) : Nat :=
  counts.foldl (fun acc p => acc + p.2) 0

def tagKeys (counts : List (String × Nat)) : List String :=
  counts.map (fun p => p.1)

private def strLe (a b : String) : Bool :=
  match compare a b with
  | .gt => false
  | _ => true

private def dedupSorted : List String → List String
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x == y then dedupSorted (x :: rest) else x :: dedupSorted (y :: rest)

/-- Sorted union of two tag-key lists. -/
def sortedUnion (xs ys : List String) : List String :=
  dedupSorted ((xs ++ ys).mergeSort strLe)

/-! ## Admitted set (plan §3.1 plus the corrected focused set)

`admittedTags` is the Cabs AST constructor vocabulary in Lean spelling. The
driver enforces three rules over a run's row tags: every observed tag is
admitted; every `focusedTags` entry is exercised by a focused row; and every
admitted tag is observed, focused, or a member of `enumFamilyTags`, the
admitted membership of the nine enum families plan §3.1 admits as families. -/

def admittedTags : List String :=
  [ "TUnit", "EDecl_decl", "EDecl_func", "FunDef",
    "Declaration_base", "Declaration_static_assert", "InitDecl",
    "specifiers", "Attrs", "attribute0", "Identifier",
    "TSpec", "TSpec_void", "TSpec_char", "TSpec_short", "TSpec_int",
    "TSpec_long", "TSpec_float", "TSpec_double", "TSpec_signed",
    "TSpec_unsigned", "TSpec_struct", "TSpec_union", "TSpec_name",
    "Struct_declaration", "SDecl_simple", "AS_expr", "AS_type",
    "Q_const", "Q_restrict", "Q_volatile",
    "SC_typedef", "SC_extern", "SC_static",
    "SC_Thread_local", "SC_auto", "SC_register",
    "FS_inline", "FS_Noreturn",
    "Declarator", "PDecl", "DDecl_identifier", "DDecl_function",
    "DDecl_array", "DDecl_declarator", "ADecl", "ADeclSize_expression",
    "Params", "PDeclaration_decl", "PDeclaration_abs_decl",
    "Type_name", "AbsDecl_pointer",
    "Init_expr", "Init_list", "Desig_member", "Static_assert",
    "CabsStatement", "CabsSblock", "CabsSdecl", "CabsSexpr", "CabsSif",
    "CabsSwhile", "CabsSdo", "CabsSfor", "CabsSreturn", "CabsScontinue",
    "CabsSbreak", "CabsSnull", "FC_expr", "FC_decl",
    "CabsExpression", "CabsEident", "CabsEconst", "CabsEstring",
    "CabsEsubscript", "CabsEcall", "CabsEmemberof", "CabsEmemberofptr",
    "CabsEpostincr", "CabsEpostdecr", "CabsEpreincr", "CabsEpredecr",
    "CabsEunary", "CabsEsizeof_expr", "CabsEsizeof_type", "CabsEalignof",
    "CabsEcast", "CabsEbinary", "CabsEcond", "CabsEassign", "CabsEcomma",
    "CabsEassert", "CabsEoffsetof",
    "CabsInteger_const", "CabsCharacter_const",
    "CabsAddress", "CabsIndirection", "CabsPlus", "CabsMinus", "CabsBnot",
    "CabsNot",
    "CabsMul", "CabsDiv", "CabsMod", "CabsAdd", "CabsSub", "CabsShl",
    "CabsShr", "CabsLt", "CabsGt", "CabsLe", "CabsGe", "CabsEq", "CabsNe",
    "CabsBand", "CabsBxor", "CabsBor", "CabsAnd", "CabsOr",
    "Assign", "Assign_Mul", "Assign_Div", "Assign_Mod", "Assign_Add",
    "Assign_Sub", "Assign_Shl", "Assign_Shr", "Assign_Band", "Assign_Bxor",
    "Assign_Bor",
    "CabsSuffix_U", "CabsSuffix_UL", "CabsSuffix_ULL", "CabsSuffix_L",
    "CabsSuffix_LL",
    "CabsPrefix_L", "CabsPrefix_u", "CabsPrefix_U",
    "CabsEncPrefix_u8", "CabsEncPrefix_u", "CabsEncPrefix_U", "CabsEncPrefix_L" ]

def focusedTags : List String :=
  ["CabsScontinue", "CabsEpredecr", "AS_type", "FC_decl",
   "SC_auto", "SC_register", "SC_Thread_local", "FS_inline"]

def enumFamilyTags : List String :=
  [ "CabsAddress", "CabsIndirection", "CabsPlus", "CabsMinus", "CabsBnot",
    "CabsNot",
    "CabsMul", "CabsDiv", "CabsMod", "CabsAdd", "CabsSub", "CabsShl",
    "CabsShr", "CabsLt", "CabsGt", "CabsLe", "CabsGe", "CabsEq", "CabsNe",
    "CabsBand", "CabsBxor", "CabsBor", "CabsAnd", "CabsOr",
    "Assign", "Assign_Mul", "Assign_Div", "Assign_Mod", "Assign_Add",
    "Assign_Sub", "Assign_Shl", "Assign_Shr", "Assign_Band", "Assign_Bxor",
    "Assign_Bor",
    "CabsSuffix_U", "CabsSuffix_UL", "CabsSuffix_ULL", "CabsSuffix_L",
    "CabsSuffix_LL",
    "CabsPrefix_L", "CabsPrefix_u", "CabsPrefix_U",
    "CabsEncPrefix_u8", "CabsEncPrefix_u", "CabsEncPrefix_U",
    "CabsEncPrefix_L",
    "SC_typedef", "SC_extern", "SC_static", "SC_Thread_local", "SC_auto",
    "SC_register",
    "Q_const", "Q_restrict", "Q_volatile",
    "FS_inline", "FS_Noreturn" ]

/-! ## Negative-control perturbation

Rename the first identifier a top-level declaration carries (its init
declarator or function declarator). The changed field is a non-location scalar,
so a comparator that accepted it would not be comparing the AST. -/

mutual

partial def renameIdentifier (x : identifier) : identifier :=
  match x with
  | .Identifier loc n => .Identifier loc (n ++ "_perturbed")

partial def renameDirectDeclarator (x : direct_declarator) : Option direct_declarator :=
  match x with
  | .DDecl_identifier a i => some (.DDecl_identifier a (renameIdentifier i))
  | .DDecl_declarator d =>
    match renameDeclarator d with
    | some d => some (.DDecl_declarator d)
    | none => none
  | .DDecl_array d a =>
    match renameDirectDeclarator d with
    | some d => some (.DDecl_array d a)
    | none => none
  | .DDecl_function d p =>
    match renameDirectDeclarator d with
    | some d => some (.DDecl_function d p)
    | none => none

partial def renameDeclarator (x : declarator) : Option declarator :=
  match x with
  | .Declarator p d =>
    match renameDirectDeclarator d with
    | some d => some (.Declarator p d)
    | none => none

end

private def perturbDeclaration (x : cabs_declaration) : Option cabs_declaration :=
  match x with
  | .Declaration_base a s (i :: rest) =>
    match i with
    | .InitDecl loc d init =>
      match renameDeclarator d with
      | some d => some (.Declaration_base a s (.InitDecl loc d init :: rest))
      | none => none
  | _ => none

private def perturbExternal (x : external_declaration) : Option external_declaration :=
  match x with
  | .EDecl_decl d =>
    match perturbDeclaration d with
    | some d => some (.EDecl_decl d)
    | none => none
  | .EDecl_func (.FunDef loc a s d b) =>
    match renameDeclarator d with
    | some d => some (.EDecl_func (.FunDef loc a s d b))
    | none => none
  | _ => none

private partial def perturbList : List external_declaration →
    Option (List external_declaration)
  | [] => none
  | d :: rest =>
    match perturbExternal d with
    | some d' => some (d' :: rest)
    | none =>
      match perturbList rest with
      | some rest' => some (d :: rest')
      | none => none

/-- Perturb one non-location scalar of a decoded unit: the first identifier
name carried by a top-level declaration. Returns `none` when the unit has no
such declaration. -/
def perturb (x : translation_unit) : Option translation_unit :=
  match x with
  | .TUnit ds =>
    match perturbList ds with
    | some ds' => some (.TUnit ds')
    | none => none

end CabsDiff
