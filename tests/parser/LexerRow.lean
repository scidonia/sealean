/-
  Focused regression row for the preprocessed-C lexer.

  Lexes one embedded preprocessed snippet through two cpp line markers, a `//`
  comment, a multi-line `/* */` comment, an attribute opener, keywords,
  identifiers, integer/character/string literals with suffixes and prefixes,
  and multi-character punctuators. Each expected token records its kind, text,
  and full position: the source file and line from the marker mapping, the
  1-based column, the physical preprocessed line, and the constant lexing
  file. A directive check asserts that `#pragma` is consumed as inert text and
  that `# <line> "<file>"` and `#line` markers remap the following lines. A
  refusal check asserts that `#define` and a malformed `#line` are refused as
  lexical errors naming the directive at its position.

  Prints `PASS lexer-<name>` for each check and exits 0; prints the first
  mismatch and exits 1 otherwise.
-/
import Sealean.C.Frontend.Lexer

open Sealean.C.Frontend.Lexer

namespace LexerRow

def inputPath : String := "repo/c/demo.i"

def sourceFile : String := "repo/c/demo.c"

def joinLines : List String → String
  | [] => ""
  | [line] => line
  | line :: rest => line ++ "\n" ++ joinLines rest

def snippet : String := joinLines
  [ "# 0 \"repo/c/demo.c\"",
    "# 1 \"repo/c/demo.c\"",
    "// line comment",
    "/* block",
    "   comment */",
    "[[ cerb::hidden ]] int x = 0x1Fu;",
    "char c = 'a'; unsigned long long y = 42ULL; char *s = \"hi\";",
    "x <<= 1; z = x -> f + 3.5f; p ... q",
    "_Static_assert(1, \"m\");" ]

structure Expect where
  kind : TokenKind
  text : String
  line : Nat
  col : Nat
  lexingLine : Nat

def exp (kind : TokenKind) (text : String) (line col lexingLine : Nat) : Expect :=
  { kind := kind, text := text, line := line, col := col, lexingLine := lexingLine }

def expected : List Expect :=
  [ -- physical line 6, mapped to source line 4
    exp .punct "[[" 4 1 6,
    exp .ident "cerb" 4 4 6,
    exp .punct "::" 4 8 6,
    exp .ident "hidden" 4 10 6,
    exp .punct "]" 4 17 6,
    exp .punct "]" 4 18 6,
    exp .keyword "int" 4 20 6,
    exp .ident "x" 4 24 6,
    exp .punct "=" 4 26 6,
    exp .intLit "0x1Fu" 4 28 6,
    exp .punct ";" 4 33 6,
    -- physical line 7, mapped to source line 5
    exp .keyword "char" 5 1 7,
    exp .ident "c" 5 6 7,
    exp .punct "=" 5 8 7,
    exp .charLit "'a'" 5 10 7,
    exp .punct ";" 5 13 7,
    exp .keyword "unsigned" 5 15 7,
    exp .keyword "long" 5 24 7,
    exp .keyword "long" 5 29 7,
    exp .ident "y" 5 34 7,
    exp .punct "=" 5 36 7,
    exp .intLit "42ULL" 5 38 7,
    exp .punct ";" 5 43 7,
    exp .keyword "char" 5 45 7,
    exp .punct "*" 5 50 7,
    exp .ident "s" 5 51 7,
    exp .punct "=" 5 53 7,
    exp .stringLit "\"hi\"" 5 55 7,
    exp .punct ";" 5 59 7,
    -- physical line 8, mapped to source line 6
    exp .ident "x" 6 1 8,
    exp .punct "<<=" 6 3 8,
    exp .intLit "1" 6 7 8,
    exp .punct ";" 6 8 8,
    exp .ident "z" 6 10 8,
    exp .punct "=" 6 12 8,
    exp .ident "x" 6 14 8,
    exp .punct "->" 6 16 8,
    exp .ident "f" 6 19 8,
    exp .punct "+" 6 21 8,
    exp .floatLit "3.5f" 6 23 8,
    exp .punct ";" 6 27 8,
    exp .ident "p" 6 29 8,
    exp .punct "..." 6 31 8,
    exp .ident "q" 6 35 8,
    -- physical line 9, mapped to source line 7
    exp .keyword "_Static_assert" 7 1 9,
    exp .punct "(" 7 15 9,
    exp .intLit "1" 7 16 9,
    exp .punct "," 7 17 9,
    exp .stringLit "\"m\"" 7 19 9,
    exp .punct ")" 7 22 9,
    exp .punct ";" 7 23 9,
    -- end position
    exp .eof "" 7 24 9 ]

def kindName : TokenKind → String
  | .ident => "ident"
  | .keyword => "keyword"
  | .intLit => "intLit"
  | .floatLit => "floatLit"
  | .charLit => "charLit"
  | .stringLit => "stringLit"
  | .punct => "punct"
  | .eof => "eof"

def errorKindName : ParseErrorKind → String
  | .lexical => "lexical"
  | .unsupportedConstruct => "unsupportedConstruct"

def checkKindsTexts : List Token → List Expect → Nat → Option String
  | [], [], _ => none
  | t :: ts, e :: es, i =>
      if t.kind == e.kind && t.text == e.text then
        checkKindsTexts ts es (i + 1)
      else
        some s!"token {i}: expected {kindName e.kind} \"{e.text}\", got {kindName t.kind} \"{t.text}\""
  | [], _ :: _, i => some s!"token {i}: missing"
  | _, [], i => some s!"token {i}: unexpected extra token"

def checkPositions (expectedFile : String) : List Token → List Expect → Nat → Option String
  | [], [], _ => none
  | t :: ts, e :: es, i =>
      if t.pos.file == expectedFile && t.pos.line == e.line && t.pos.col == e.col &&
          t.pos.lexingLine == e.lexingLine && t.pos.lexingFile == inputPath then
        checkPositions expectedFile ts es (i + 1)
      else
        some s!"token {i} ({kindName e.kind} \"{e.text}\"): expected file={expectedFile} \
          line={e.line} col={e.col} lexingLine={e.lexingLine} lexingFile={inputPath}, got \
          file={t.pos.file} line={t.pos.line} col={t.pos.col} \
          lexingLine={t.pos.lexingLine} lexingFile={t.pos.lexingFile}"
  | [], _ :: _, i => some s!"token {i}: missing"
  | _, [], i => some s!"token {i}: unexpected extra token"

def report (name : String) (mismatch : Option String) : IO Bool :=
  match mismatch with
  | none => do
      IO.println s!"PASS lexer-{name}"
      pure true
  | some m => do
      IO.println s!"FAIL lexer-{name}: {m}"
      pure false

def refusalMismatch (src construct : String) : Option String :=
  match lex inputPath src with
  | .ok _ => some s!"expected a lexical refusal for {construct}, got tokens"
  | .error e =>
      if e.kind == ParseErrorKind.lexical && e.construct == construct &&
          e.file == inputPath && e.line == 1 && e.col == 1 then none
      else
        some s!"expected lexical {construct} at {inputPath}:1:1, got \
          kind={errorKindName e.kind} construct={e.construct} file={e.file} line={e.line} \
          col={e.col}"

def checkRefusal : Option String :=
  match refusalMismatch "#define X 1\n" "#define" with
  | some m => some m
  | none => refusalMismatch "#line\n" "#line"

/-- A magic comment opener must be refused at the `/*`, not consumed as an
ordinary comment: the snippet is marker, opener, then an identifier that would
otherwise be returned. -/
def magicMismatch (opener src : String) : Option String :=
  match lex inputPath src with
  | .ok _ => some s!"{opener}: expected a lexical refusal, got tokens"
  | .error e =>
      if e.kind == ParseErrorKind.lexical && e.construct == "magic-comment" &&
          e.file == sourceFile && e.line == 1 && e.col == 1 then none
      else
        some s!"{opener}: expected lexical magic-comment at {sourceFile}:1:1, got \
          kind={errorKindName e.kind} construct={e.construct} file={e.file} line={e.line} \
          col={e.col}"

def checkMagicComment : Option String :=
  match magicMismatch "/*@" "# 1 \"repo/c/demo.c\"\n/*@ magic @*/\nint b;\n" with
  | some m => some m
  | none => magicMismatch "/*$" "# 1 \"repo/c/demo.c\"\n/*$ magic $*/\nint b;\n"

/-- A `# 0` pseudo-file line: consumed with no token and no remapping, so the
line after it continues the previous marker's source line. -/
def zeroSource : String := joinLines
  [ "# 1 \"repo/c/demo.c\"", "int a;", "# 0 \"<built-in>\"", "int b;" ]

def zeroExpected : List Expect :=
  [ exp .keyword "int" 1 1 2,
    exp .ident "a" 1 5 2,
    exp .punct ";" 1 6 2,
    exp .keyword "int" 3 1 4,
    exp .ident "b" 3 5 4,
    exp .punct ";" 3 6 4,
    exp .eof "" 3 7 4 ]

def checkZeroMarker : IO Bool := do
  match lex inputPath zeroSource with
  | .error e => do
      let m := s!"lexer refused: {e.construct} {e.file}:{e.line}:{e.col}; expected 7 tokens"
      let _ <- report "zero-marker-tokens" (some m)
      let _ <- report "zero-marker-positions" (some m)
      pure false
  | .ok tokens => do
      let okTokens <- report "zero-marker-tokens" (checkKindsTexts tokens zeroExpected 0)
      let okPositions <- report "zero-marker-positions" (checkPositions sourceFile tokens zeroExpected 0)
      pure (okTokens && okPositions)

/-- Text before any positive marker: the file is the input path and the source
line is 1, while `lexingLine` still counts the physical lines. -/
def preSource : String := joinLines [ "int a;", "int b;" ]

def preExpected : List Expect :=
  [ exp .keyword "int" 1 1 1,
    exp .ident "a" 1 5 1,
    exp .punct ";" 1 6 1,
    exp .keyword "int" 1 1 2,
    exp .ident "b" 1 5 2,
    exp .punct ";" 1 6 2,
    exp .eof "" 1 7 2 ]

def checkPreMarker : IO Bool := do
  match lex inputPath preSource with
  | .error e => do
      let m := s!"lexer refused: {e.construct} {e.file}:{e.line}:{e.col}; expected 7 tokens"
      let _ <- report "pre-marker-tokens" (some m)
      let _ <- report "pre-marker-positions" (some m)
      pure false
  | .ok tokens => do
      let okTokens <- report "pre-marker-tokens" (checkKindsTexts tokens preExpected 0)
      let okPositions <- report "pre-marker-positions" (checkPositions inputPath tokens preExpected 0)
      pure (okTokens && okPositions)

/-- Accepted directives: `#pragma` is inert, a `# <line> "<file>"` marker
remaps the following line, a `#line <line> "<file>"` marker remaps it to the
new file, and a `# line <line>` marker changes only the source line while
keeping the previous file. -/
def directiveSource : String := joinLines
  [ "# 1 \"repo/c/demo.c\"",
    "#pragma once",
    "#line 5 \"repo/c/directive.c\"",
    "# line 7",
    "int a;" ]

def directiveExpected : List Expect :=
  [ exp .keyword "int" 7 1 5,
    exp .ident "a" 7 5 5,
    exp .punct ";" 7 6 5,
    exp .eof "" 7 7 5 ]

def checkDirectives : IO Bool := do
  match lex inputPath directiveSource with
  | .error e => do
      let m := s!"lexer refused: {e.construct} {e.file}:{e.line}:{e.col}; expected 4 tokens"
      let _ <- report "directives-tokens" (some m)
      let _ <- report "directives-positions" (some m)
      pure false
  | .ok tokens => do
      let okTokens <- report "directives-tokens" (checkKindsTexts tokens directiveExpected 0)
      let okPositions <- report "directives-positions"
        (checkPositions "repo/c/directive.c" tokens directiveExpected 0)
      pure (okTokens && okPositions)

end LexerRow

open LexerRow in
def main : IO UInt32 := do
  match lex inputPath snippet with
  | .error e => do
      IO.println s!"FAIL lexer-tokens: lexer refused at {e.file}:{e.line}:{e.col}: {e.construct}"
      pure 1
  | .ok tokens => do
      let okKinds <- report "tokens" (checkKindsTexts tokens expected 0)
      let okPositions <- report "positions" (checkPositions sourceFile tokens expected 0)
      let okRefusal <- report "refusal" checkRefusal
      let okMagic <- report "magic-comment" checkMagicComment
      let okZero <- checkZeroMarker
      let okPre <- checkPreMarker
      let okDirectives <- checkDirectives
      if okKinds && okPositions && okRefusal && okMagic && okZero && okPre &&
          okDirectives then pure 0 else pure 1
