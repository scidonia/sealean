/-
  Lexer for preprocessed C text.

  The reference grammar is the Cerberus C lexer, `parsers/c/c_lexer.mll` at
  fork commit 77229f8463f27c86b9ed1fa8d9cfbd8888b7d070 (the same revision the
  vendored `Cabs` types came from). The output here is a flat token stream for
  the recursive-descent parser: token kind, the source text of the token, and
  the position of its first character.

  Positions follow the oracle's convention (`Cerb_position.from_lexing` plus
  its line map): `file` and `line` are the source location named by the last
  cpp line marker, `col` is 1-based in the preprocessed line, `lexingFile` is
  the constant input path passed to `lex`, and `lexingLine` is the 1-based
  physical line of the preprocessed stream. A marker's number applies to the
  next line, and a later physical line without a marker of its own continues
  the count (the oracle's `LineMap.lookup`). `# 0` pseudo-files are consumed
  without remapping, as the oracle's `offset_location` skips non-positive
  numbers; before the first positive marker the file is the input path and the
  line is 1.

  Line markers are accepted as `# <line> "<file>" [tail]` and
  `#line <line> ["file"]`. The numeric form requires horizontal whitespace
  between `#`, the line number, and the filename. `#line` accepts optional
  horizontal whitespace after `#`, between the directive word and the number,
  and between the number and an optional quoted filename, whose tail is
  ignored. A positive number remaps the next physical line; a
  number of zero does not remap. A `#line` without a filename keeps the file
  of the previous positive marker, or the input path when none exists. A
  marker's filename is source spelling with no escape decoding. `#pragma` is
  accepted and consumed to the end of its physical line as inert text,
  emitting no token; it has no comment, string, or backslash-continuation
  meaning and does not change the marker. No macro expansion or conditional
  compilation is implemented.

  Refusals are structured: an unterminated comment, an unterminated string or
  character constant, a CN/cppmem magic comment (`/*@`, `/*$`), an invalid
  symbol, a bare `#`, a malformed line marker, and any other `#` directive
  (such as `#define` or `#if`) all return `Except.error` naming the construct
  and its position. A refused directive word is spelled `#` followed by the
  maximal identifier-continuation run after optional horizontal whitespace
  (`# define` names `#define`), at the `#` under the current marker mapping.
  No partial token list is returned. Literal escape sequences are not decoded
  here; the text is the source spelling.
-/
import Sealean.C.Frontend.Cabs

namespace Sealean.C.Frontend.Lexer

/-- Why a token stream could not be produced. `lexical` is a refusal at the
character level (including comments and directives); `unsupportedConstruct`
is reserved for the parser, which refuses an admitted-token construct it does
not build. -/
inductive ParseErrorKind where
  | lexical
  | unsupportedConstruct
  deriving Repr, BEq

/-- A structured refusal: what was refused, and where. `construct` is the
refused directive or token name (`"#define"`, `"comment"`, `"string"`,
`"character"`, `"symbol"`), or a Cabs constructor name from the parser. -/
structure ParseError where
  kind : ParseErrorKind
  construct : String
  file : String
  line : Nat
  col : Nat
  deriving Repr, BEq

inductive TokenKind where
  | ident
  | keyword
  | intLit
  | floatLit
  | charLit
  | stringLit
  | punct
  | eof
  deriving Repr, BEq

/-- One token. `text` is the source spelling (for the attribute opener written
with an intervening blank, `"[["`), and `pos` is its first character. -/
structure Token where
  kind : TokenKind
  text : String
  pos : CerbLocation.Pos
  deriving Repr, BEq

/-- The constant stamped into `Pos.lexingFile` on every token. -/
def lexingFile (inputPath : String) : String := inputPath

/-! ## Character classes -/

private def isDigit (c : Char) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

private def isBinDigit (c : Char) : Bool := c = '0' || c = '1'

private def isHexDigit (c : Char) : Bool :=
  decide ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 70) ∨
    (97 ≤ c.toNat ∧ c.toNat ≤ 102))

private def isUpper (c : Char) : Bool := decide (65 ≤ c.toNat ∧ c.toNat ≤ 90)

private def isLower (c : Char) : Bool := decide (97 ≤ c.toNat ∧ c.toNat ≤ 122)

private def isAlpha (c : Char) : Bool := isUpper c || isLower c

private def isIdentStart (c : Char) : Bool := isAlpha c || c = '_'

private def isIdentCont (c : Char) : Bool := isIdentStart c || isDigit c

/-- Horizontal whitespace as the oracle's `whitespace_char` (a newline is
handled separately because it advances the physical line). -/
private def isHWhitespace (c : Char) : Bool :=
  c = ' ' || c = '\t' || c.toNat = 12 || c = '\r'

private def isBlank (c : Char) : Bool := c = ' ' || c = '\t'

/-- Scan state: physical line and column of the next character, and the last
positive line marker as (physical line of the marker, source file, source
line). -/
private structure Ctx where
  line : Nat
  col : Nat
  marker : Option (Nat × String × Nat)

private def mkPos (inputPath : String) (ctx : Ctx) : CerbLocation.Pos :=
  match ctx.marker with
  | none =>
      { file := inputPath, line := 1, col := ctx.col,
        lexingFile := inputPath, lexingLine := ctx.line }
  | some (m, f, n) =>
      { file := f, line := (if ctx.line > m then n + (ctx.line - m - 1) else n),
        col := ctx.col, lexingFile := inputPath, lexingLine := ctx.line }

private def errAt (inputPath : String) (kind : ParseErrorKind) (construct : String)
    (ctx : Ctx) : ParseError :=
  let p := mkPos inputPath ctx
  { kind := kind, construct := construct, file := p.file, line := p.line, col := p.col }

/-! ## List helpers -/

private def runLen (p : Char → Bool) : List Char → Nat
  | [] => 0
  | c :: cs => if p c then 1 + runLen p cs else 0

private def splitRun (p : Char → Bool) : List Char → Nat × List Char
  | [] => (0, [])
  | c :: cs =>
      if p c then
        let (n, r) := splitRun p cs
        (n + 1, r)
      else (0, c :: cs)

private def tailOrNil : List Char → List Char
  | [] => []
  | _ :: cs => cs

private def headIs (c : Char) : List Char → Bool
  | [] => false
  | d :: _ => d = c

private def digitsNat (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs => digitsNat (acc * 10 + (c.toNat - 48)) cs

/-! ## Trivia: comments and cpp directives -/

/-- Consume a block comment body, starting just after `/*`. Nested `/*` is not
special. Newlines advance the physical line. -/
private def scanBlockComment (inputPath : String) (startCtx : Ctx) (cur : Ctx) :
    List Char → Except ParseError (Ctx × List Char)
  | [] => .error (errAt inputPath .lexical "comment" startCtx)
  | '*' :: '/' :: cs => .ok (cur, cs)
  | '\n' :: cs => scanBlockComment inputPath startCtx { cur with line := cur.line + 1, col := 1 } cs
  | _ :: cs => scanBlockComment inputPath startCtx { cur with col := cur.col + 1 } cs

/-- Consume a `//` comment body up to (not including) the newline or EOF. -/
private def dropLineComment : List Char → List Char
  | [] => []
  | '\n' :: cs => '\n' :: cs
  | _ :: cs => dropLineComment cs

/-- A CN/cppmem magic comment opener: `/*@` or `/*$`, given the text starting
at `*`. These carry CN syntax the parser does not build, so the opener is a
refusal rather than an ordinary comment. -/
private def isMagicOpen : List Char → Bool
  | '*' :: m :: _ => m = '@' || m = '$'
  | _ => false

/-- A refused directive's `construct`: `#` plus the maximal
identifier-continuation run after optional horizontal whitespace, or `#` alone
when there is none. -/
private def directiveErr (inputPath : String) (ctx : Ctx) (rest : List Char) : ParseError :=
  let afterBlanks := rest.drop (runLen isHWhitespace rest)
  let n := runLen isIdentCont afterBlanks
  let word := String.ofList (afterBlanks.take n)
  errAt inputPath .lexical (if n = 0 then "#" else "#" ++ word) ctx

/-- Scan a marker filename field starting just after the opening quote. The
filename ends at `"`, a tab, a form feed, or a newline, with no escape
decoding; returns its length and the text after the closing quote, or `none`
when the quote is unclosed. -/
private def scanMarkerFile (cs : List Char) : Option (Nat × List Char) :=
  let nfile := runLen (fun c => c ≠ '"' && c ≠ '\t' && c.toNat ≠ 12 && c ≠ '\n') cs
  match cs.drop nfile with
  | '"' :: rest => some (nfile, rest)
  | _ => none

/-- Consume a `# <line> "<file>" [flags]` marker, `rest` being the text after
`#`. Returns an error naming the directive for anything else, including a
marker missing its filename or its line number. A number of zero is accepted
but, like the oracle, does not remap. -/
private def parseMarker (inputPath : String) (hashCtx : Ctx) (rest : List Char) :
    Except ParseError (Ctx × List Char) :=
  let nsp := runLen isHWhitespace rest
  let r1 := rest.drop nsp
  let ndig := runLen isDigit r1
  let r2 := r1.drop ndig
  let nsp2 := runLen isHWhitespace r2
  let r3 := r2.drop nsp2
  if nsp = 0 || ndig = 0 || nsp2 = 0 then
    .error (directiveErr inputPath hashCtx rest)
  else
    match r3 with
    | '"' :: r4 =>
        match scanMarkerFile r4 with
        | some (nfile, r6) =>
            let ntail := runLen (fun c => c ≠ '\n') r6
            let r7 := r6.drop ntail
            let num := digitsNat 0 (r1.take ndig)
            let file := String.ofList (r4.take nfile)
            let consumed := nsp + ndig + nsp2 + nfile + ntail + 3
            let ctx' :=
              { hashCtx with
                col := hashCtx.col + consumed
                marker :=
                  if num = 0 then hashCtx.marker
                  else some (hashCtx.line, file, num) }
            .ok (ctx', r7)
        | none => .error (directiveErr inputPath hashCtx rest)
    | _ => .error (directiveErr inputPath hashCtx rest)

/-- Consume a `#line <line> ["file"]` marker, `afterWord` being the text after
`line` and `nsp`/`nword` the post-`#` whitespace and word lengths. A tail is
consumed only after a quoted filename; without one, only trailing horizontal
whitespace up to the newline or EOF is accepted. The number applies to the
next physical line; zero leaves the marker untouched, and a missing filename
keeps the previous positive marker's file or the input path. -/
private def parseLineDirective (inputPath : String) (hashCtx : Ctx) (nsp nword : Nat)
    (afterWord : List Char) : Except ParseError (Ctx × List Char) :=
  let nsp1 := runLen isHWhitespace afterWord
  let r1 := afterWord.drop nsp1
  let ndig := runLen isDigit r1
  let r2 := r1.drop ndig
  if ndig = 0 then
    .error (errAt inputPath .lexical "#line" hashCtx)
  else
    let nsp2 := runLen isHWhitespace r2
    let r3 := r2.drop nsp2
    let num := digitsNat 0 (r1.take ndig)
    let consumed := 1 + nsp + nword + nsp1 + ndig + nsp2
    match r3 with
    | '"' :: r4 =>
        match scanMarkerFile r4 with
        | some (nfile, r5) =>
            let ntail := runLen (fun c => c ≠ '\n') r5
            let r6 := r5.drop ntail
            let file := String.ofList (r4.take nfile)
            let ctx' :=
              { hashCtx with
                col := hashCtx.col + consumed + nfile + ntail + 2
                marker :=
                  if num = 0 then hashCtx.marker
                  else some (hashCtx.line, file, num) }
            .ok (ctx', r6)
        | none => .error (errAt inputPath .lexical "#line" hashCtx)
    | [] =>
        let file :=
          match hashCtx.marker with
          | some (_, f, _) => f
          | none => inputPath
        let ctx' :=
          { hashCtx with
            col := hashCtx.col + consumed
            marker :=
              if num = 0 then hashCtx.marker
              else some (hashCtx.line, file, num) }
        .ok (ctx', [])
    | '\n' :: _ =>
        let file :=
          match hashCtx.marker with
          | some (_, f, _) => f
          | none => inputPath
        let ctx' :=
          { hashCtx with
            col := hashCtx.col + consumed
            marker :=
              if num = 0 then hashCtx.marker
              else some (hashCtx.line, file, num) }
        .ok (ctx', r3)
    | _ => .error (errAt inputPath .lexical "#line" hashCtx)

/-- Handle a `#` in token position, `rest` being the text after `#`. A line
marker (`# <line> "<file>" [tail]` or `#line <line> ["file"]`) advances the
column and updates the marker; `#pragma` consumes the rest of the physical
line as inert text; any other directive word or a bare `#` refuses. No
directive emits a token. -/
private def parseDirective (inputPath : String) (hashCtx : Ctx) (rest : List Char) :
    Except ParseError (Ctx × List Char) :=
  let nsp := runLen isHWhitespace rest
  let r1 := rest.drop nsp
  if (match r1 with | c :: _ => isDigit c | [] => false) then
    parseMarker inputPath hashCtx rest
  else
    let nword := runLen isIdentCont r1
    let word := String.ofList (r1.take nword)
    if nword = 0 then
      .error (directiveErr inputPath hashCtx rest)
    else if word == "pragma" then
      let r2 := r1.drop nword
      let nbody := runLen (fun c => c ≠ '\n') r2
      .ok ({ hashCtx with col := hashCtx.col + 1 + nsp + nword + nbody }, r2.drop nbody)
    else if word == "line" then
      parseLineDirective inputPath hashCtx nsp nword (r1.drop nword)
    else
      .error (directiveErr inputPath hashCtx rest)

/-! ## Literals -/

/-- Length of a decimal or hexadecimal exponent (`e[+-]?digits` /
`p[+-]?digits`), or 0 when there is none. -/
private def expTail (cs : List Char) : Nat :=
  match cs with
  | s :: ds =>
      if s = '+' || s = '-' then
        let n := (splitRun isDigit ds).1
        if n = 0 then 0 else n + 2
      else
        let n := (splitRun isDigit cs).1
        if n = 0 then 0 else n + 1
  | [] => 0

private def expLen : List Char → Nat
  | c :: cs => if c = 'e' || c = 'E' then expTail cs else 0
  | [] => 0

private def pExpLen : List Char → Nat
  | c :: cs => if c = 'p' || c = 'P' then expTail cs else 0
  | [] => 0

/-- Legal C integer suffixes, longest first: `u`, `l`/`L`, `ll`/`LL` in the
orders the standard allows. -/
private def intSuffixLen : List Char → Nat
  | 'u' :: 'l' :: 'l' :: _ => 3
  | 'u' :: 'L' :: 'L' :: _ => 3
  | 'U' :: 'l' :: 'l' :: _ => 3
  | 'U' :: 'L' :: 'L' :: _ => 3
  | 'l' :: 'l' :: 'u' :: _ => 3
  | 'l' :: 'l' :: 'U' :: _ => 3
  | 'L' :: 'L' :: 'u' :: _ => 3
  | 'L' :: 'L' :: 'U' :: _ => 3
  | 'u' :: 'l' :: _ => 2
  | 'u' :: 'L' :: _ => 2
  | 'U' :: 'l' :: _ => 2
  | 'U' :: 'L' :: _ => 2
  | 'l' :: 'u' :: _ => 2
  | 'l' :: 'U' :: _ => 2
  | 'L' :: 'u' :: _ => 2
  | 'L' :: 'U' :: _ => 2
  | 'u' :: _ => 1
  | 'U' :: _ => 1
  | 'l' :: _ => 1
  | 'L' :: _ => 1
  | _ => 0

private def floatSuffixLen : List Char → Nat
  | c :: _ => if c = 'f' || c = 'F' || c = 'l' || c = 'L' then 1 else 0
  | [] => 0

/-- Decimal and octal constants with their fractional and exponent parts. -/
private def decNumberInfo (rest : List Char) : TokenKind × Nat :=
  match rest with
  | _ :: cs =>
      let (nd, r1) := splitRun isDigit cs
      let n := 1 + nd
      match r1 with
      | '.' :: ds =>
          let (nf, r2) := splitRun isDigit ds
          let ne := expLen r2
          (.floatLit, n + 1 + nf + ne + floatSuffixLen (r2.drop ne))
      | _ =>
          let ne := expLen r1
          if ne = 0 then (.intLit, n + intSuffixLen r1)
          else (.floatLit, n + ne + floatSuffixLen (r1.drop ne))
  | [] => (.intLit, 0)

/-- Classify a numeric token and return its kind and source length. Mirrors
the oracle's longest-match `integer_constant`/`floating_constant` families;
`c` is the first character. -/
private def numberInfo (rest : List Char) : TokenKind × Nat :=
  match rest with
  | '.' :: ds =>
      let (nf, r1) := splitRun isDigit ds
      let ne := expLen r1
      (.floatLit, 1 + nf + ne + floatSuffixLen (r1.drop ne))
  | '0' :: x :: cs =>
      if x = 'x' || x = 'X' then
        let (nh, r1) := splitRun isHexDigit cs
        if nh = 0 then (.intLit, 1)
        else
          match r1 with
          | '.' :: r2 =>
              let (nf, r3) := splitRun isHexDigit r2
              let np := pExpLen r3
              if np = 0 then (.intLit, 2 + nh + intSuffixLen r1)
              else (.floatLit, 2 + nh + 1 + nf + np + floatSuffixLen (r3.drop np))
          | _ =>
              let np := pExpLen r1
              if np = 0 then (.intLit, 2 + nh + intSuffixLen r1)
              else (.floatLit, 2 + nh + np + floatSuffixLen (r1.drop np))
      else if x = 'b' || x = 'B' then
        let (nb, r1) := splitRun isBinDigit cs
        if nb = 0 then (.intLit, 1)
        else (.intLit, 2 + nb + intSuffixLen r1)
      else decNumberInfo rest
  | _ => decNumberInfo rest

private def charOpen (rest : List Char) : Nat × List Char :=
  match rest with
  | '\'' :: cs => (1, cs)
  | _ :: '\'' :: cs => (2, cs)
  | _ => (0, rest)

private def stringOpen (rest : List Char) : Nat × List Char :=
  match rest with
  | '"' :: cs => (1, cs)
  | 'u' :: '8' :: '"' :: cs => (3, cs)
  | _ :: '"' :: cs => (2, cs)
  | _ => (0, rest)

/-- Scan character-constant content from just after the opening quote until
the closing quote. `count` is the source length consumed so far (escape
sequences are kept verbatim). -/
private def scanCharBody (inputPath : String) (startCtx : Ctx) (cur : Ctx) (count : Nat) :
    List Char → Except ParseError (Nat × Ctx × List Char)
  | [] => .error (errAt inputPath .lexical "character" startCtx)
  | q :: cs =>
      if q = '\'' then
        if count = 0 then .error (errAt inputPath .lexical "character" startCtx)
        else .ok (count + 1, { cur with col := cur.col + 1 }, cs)
      else if q = '\n' then
        .error (errAt inputPath .lexical "character" startCtx)
      else if q = '\\' then
        match cs with
        | [] => .error (errAt inputPath .lexical "character" startCtx)
        | e :: cs' =>
            if e = '\n' then
              scanCharBody inputPath startCtx { cur with line := cur.line + 1, col := 1 }
                (count + 2) cs'
            else
              scanCharBody inputPath startCtx { cur with col := cur.col + 2 } (count + 2) cs'
      else
        scanCharBody inputPath startCtx { cur with col := cur.col + 1 } (count + 1) cs

/-- Scan string-literal content from just after the opening quote until the
closing quote. An empty string is admitted. -/
private def scanStringBody (inputPath : String) (startCtx : Ctx) (cur : Ctx) (count : Nat) :
    List Char → Except ParseError (Nat × Ctx × List Char)
  | [] => .error (errAt inputPath .lexical "string" startCtx)
  | q :: cs =>
      if q = '"' then
        .ok (count + 1, { cur with col := cur.col + 1 }, cs)
      else if q = '\n' then
        .error (errAt inputPath .lexical "string" startCtx)
      else if q = '\\' then
        match cs with
        | [] => .error (errAt inputPath .lexical "string" startCtx)
        | e :: cs' =>
            if e = '\n' then
              scanStringBody inputPath startCtx { cur with line := cur.line + 1, col := 1 }
                (count + 2) cs'
            else
              scanStringBody inputPath startCtx { cur with col := cur.col + 2 } (count + 2) cs'
      else
        scanStringBody inputPath startCtx { cur with col := cur.col + 1 } (count + 1) cs

private def scanCharLit (inputPath : String) (ctx : Ctx) (rest : List Char) :
    Except ParseError (Token × Ctx × List Char) :=
  let (openLen, afterQuote) := charOpen rest
  match scanCharBody inputPath ctx { ctx with col := ctx.col + openLen } 0 afterQuote with
  | .error e => .error e
  | .ok (count, ctx', rest') =>
      let n := openLen + count
      .ok ({ kind := .charLit, text := String.ofList (rest.take n), pos := mkPos inputPath ctx },
        ctx', rest')

private def scanStringLit (inputPath : String) (ctx : Ctx) (rest : List Char) :
    Except ParseError (Token × Ctx × List Char) :=
  let (openLen, afterQuote) := stringOpen rest
  match scanStringBody inputPath ctx { ctx with col := ctx.col + openLen } 0 afterQuote with
  | .error e => .error e
  | .ok (count, ctx', rest') =>
      let n := openLen + count
      .ok ({ kind := .stringLit, text := String.ofList (rest.take n), pos := mkPos inputPath ctx },
        ctx', rest')

/-! ## Keywords and punctuators -/

/-- The C11 keyword set of the oracle lexer plus its Cerberus/CN and GNU
additions. A keyword token keeps its source text; the parser decides which of
these it builds and which it refuses. -/
private def keywordList : List String :=
  [ "auto", "break", "case", "char", "const", "continue", "default", "do",
    "double", "else", "enum", "extern", "float", "for", "goto", "if",
    "inline", "int", "long", "register", "restrict", "return", "short",
    "signed", "sizeof", "static", "struct", "switch", "typedef", "typeof",
    "union", "unsigned", "void", "volatile", "while",
    "_Alignas", "_Alignof", "_Atomic", "_Bool", "_Complex", "_Generic",
    "_Noreturn", "_Static_assert", "_Thread_local",
    "assert", "offsetof",
    "__cerb_va_start", "__cerb_va_copy", "__cerb_va_arg", "__cerb_va_end",
    "__cerb_printtype", "__BMC_ASSUME",
    "asm", "__asm__", "__volatile__",
    "__builtin_types_compatible_p", "__builtin_choose_expr" ]

private def matchesAny (text : String) : List String → Bool
  | [] => false
  | k :: ks => k == text || matchesAny text ks

private def isKeyword (text : String) : Bool := matchesAny text keywordList

private def isSinglePunct (c : Char) : Bool :=
  c = '+' || c = '-' || c = '*' || c = '/' || c = '%' || c = '&' || c = '|' ||
  c = '^' || c = '~' || c = '!' || c = '<' || c = '>' || c = '=' || c = '?' ||
  c = ':' || c = ';' || c = ',' || c = '.' || c = '(' || c = ')' || c = '[' ||
  c = ']' || c = '{' || c = '}'

/-- Length of the longest punctuator starting at `rest` (`[[` is handled by
`scanDoubleBracket`). -/
private def punctLen : List Char → Option Nat
  | '<' :: '<' :: '=' :: _ => some 3
  | '>' :: '>' :: '=' :: _ => some 3
  | '{' :: '-' :: '{' :: _ => some 3
  | '|' :: '|' :: '|' :: _ => some 3
  | '}' :: '-' :: '}' :: _ => some 3
  | '.' :: '.' :: '.' :: _ => some 3
  | '-' :: '>' :: _ => some 2
  | '+' :: '+' :: _ => some 2
  | '-' :: '-' :: _ => some 2
  | '<' :: '<' :: _ => some 2
  | '>' :: '>' :: _ => some 2
  | '<' :: '=' :: _ => some 2
  | '>' :: '=' :: _ => some 2
  | '=' :: '=' :: _ => some 2
  | '!' :: '=' :: _ => some 2
  | '&' :: '&' :: _ => some 2
  | '|' :: '|' :: _ => some 2
  | '+' :: '=' :: _ => some 2
  | '-' :: '=' :: _ => some 2
  | '*' :: '=' :: _ => some 2
  | '/' :: '=' :: _ => some 2
  | '%' :: '=' :: _ => some 2
  | '&' :: '=' :: _ => some 2
  | '^' :: '=' :: _ => some 2
  | '|' :: '=' :: _ => some 2
  | ':' :: ':' :: _ => some 2
  | '?' :: ':' :: _ => some 2
  | '<' :: ':' :: _ => some 2
  | ':' :: '>' :: _ => some 2
  | '<' :: '%' :: _ => some 2
  | '%' :: '>' :: _ => some 2
  | c :: _ => if isSinglePunct c then some 1 else none
  | [] => none

/-! ## Token scanning -/

private def scanIdent (inputPath : String) (ctx : Ctx) (c : Char) (cs : List Char) :
    Token × Ctx × List Char :=
  let n := runLen isIdentCont cs
  let text := String.ofList (c :: cs.take n)
  let kind := if isKeyword text then TokenKind.keyword else TokenKind.ident
  ({ kind := kind, text := text, pos := mkPos inputPath ctx },
    { ctx with col := ctx.col + 1 + n }, cs.drop n)

private def scanNumber (inputPath : String) (ctx : Ctx) (c : Char) (cs : List Char) :
    Token × Ctx × List Char :=
  let rest := c :: cs
  let (kind, n) := numberInfo rest
  ({ kind := kind, text := String.ofList (rest.take n), pos := mkPos inputPath ctx },
    { ctx with col := ctx.col + n }, rest.drop n)

/-- The attribute opener: one `[`, optional blanks, then `[`; the token text is
`"[["` and the blanks are consumed with it. -/
private def scanDoubleBracket (inputPath : String) (ctx : Ctx) (cs : List Char) :
    Option (Token × Ctx × List Char) :=
  let sp := runLen isBlank cs
  match cs.drop sp with
  | '[' :: cs' =>
      let n := 1 + sp + 1
      some ({ kind := .punct, text := "[[", pos := mkPos inputPath ctx },
        { ctx with col := ctx.col + n }, cs')
  | _ => none

private def punctOrRefuse (inputPath : String) (ctx : Ctx) (c : Char) (cs : List Char) :
    Except ParseError (Token × Ctx × List Char) :=
  let rest := c :: cs
  match punctLen rest with
  | some n =>
      .ok ({ kind := .punct, text := String.ofList (rest.take n), pos := mkPos inputPath ctx },
        { ctx with col := ctx.col + n }, rest.drop n)
  | none => .error (errAt inputPath .lexical "symbol" ctx)

/-- Scan one token at `rest`. The caller guarantees `rest` is nonempty and is
not trivia (whitespace, comment, or line marker). -/
private def scanToken (inputPath : String) (ctx : Ctx) (rest : List Char) :
    Except ParseError (Token × Ctx × List Char) :=
  match rest with
  | [] => .error (errAt inputPath .lexical "symbol" ctx)
  | c :: cs =>
      if c = '\'' || ((c = 'L' || c = 'u' || c = 'U') && headIs '\'' cs) then
        scanCharLit inputPath ctx rest
      else if c = '"' || ((c = 'L' || c = 'u' || c = 'U') && headIs '"' cs) ||
          (c = 'u' && (match cs with | '8' :: '"' :: _ => true | _ => false)) then
        scanStringLit inputPath ctx rest
      else if isIdentStart c then
        .ok (scanIdent inputPath ctx c cs)
      else if isDigit c then
        .ok (scanNumber inputPath ctx c cs)
      else if c = '.' && (match cs with | d :: _ => isDigit d | [] => false) then
        .ok (scanNumber inputPath ctx c cs)
      else if c = '[' then
        match scanDoubleBracket inputPath ctx cs with
        | some r => .ok r
        | none => punctOrRefuse inputPath ctx c cs
      else punctOrRefuse inputPath ctx c cs

/-! ## Driver -/

/-- Lex `src`; `inputPath` is the constant `lexingFile` of every position.
The fuel bounds the number of steps, each of which consumes at least one
character; `src.length + 1` is therefore sufficient. -/
private def go (inputPath : String) : Nat → Ctx → List Token → List Char →
    Except ParseError (List Token)
  | 0, ctx, _, _ => .error (errAt inputPath .lexical "internal lexer fuel" ctx)
  | _ + 1, ctx, tokens, [] =>
      .ok (({ kind := .eof, text := "", pos := mkPos inputPath ctx } :: tokens).reverse)
  | f + 1, ctx, tokens, '\n' :: cs =>
      go inputPath f { ctx with line := ctx.line + 1, col := 1 } tokens cs
  | f + 1, ctx, tokens, c :: cs =>
      if isHWhitespace c then
        go inputPath f { ctx with col := ctx.col + 1 } tokens cs
      else if c = '/' && headIs '/' cs then
        go inputPath f ctx tokens (dropLineComment (tailOrNil cs))
      else if c = '/' && isMagicOpen cs then
        .error (errAt inputPath .lexical "magic-comment" ctx)
      else if c = '/' && headIs '*' cs then
        match scanBlockComment inputPath ctx { ctx with col := ctx.col + 2 } (tailOrNil cs) with
        | .error e => .error e
        | .ok (ctx', rest') => go inputPath f ctx' tokens rest'
      else if c = '#' then
        match parseDirective inputPath ctx cs with
        | .error e => .error e
        | .ok (ctx', rest') => go inputPath f ctx' tokens rest'
      else
        match scanToken inputPath ctx (c :: cs) with
        | .error e => .error e
        | .ok (tok, ctx', rest') => go inputPath f ctx' (tok :: tokens) rest'

/-- Lex preprocessed C text into tokens, ending with exactly one `eof` token
at the end position. A refusal returns only the structured error. -/
def lex (inputPath : String) (src : String) : Except ParseError (List Token) :=
  go (lexingFile inputPath) (src.length + 1) { line := 1, col := 1, marker := none } []
    src.toList

end Sealean.C.Frontend.Lexer
