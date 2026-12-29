/-
A concrete parser model for the SQL subset in `ParquetSpec.Sql`.

The lexer produces positioned tokens; the recursive-descent parser produces a
`SelectQuery`. Both return `Except String` rather than panicking, and the
parser is executable through `ParquetSpec.SqlMain`.
-/

import ParquetSpec.Sql

namespace ParquetSpec

inductive TokenKind where
  | ident
  | string
  | number
  | symbol
deriving Repr, DecidableEq, BEq

structure Token where
  kind : TokenKind
  text : String
  pos : Nat
deriving Repr

private def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
private def isIdentContinue (c : Char) : Bool := c.isAlpha || c.isDigit || c == '_'

private def lexStringLiteral (pos : Nat) (cs : List Char) (acc : List Char) :
    Except String (String × List Char × Nat) :=
  match cs with
  | [] => Except.error s!"unterminated string literal at {pos}"
  | '\'' :: '\'' :: rest => lexStringLiteral (pos + 2) rest ('\'' :: acc)
  | '\'' :: rest => Except.ok (String.ofList acc.reverse, rest, pos + 1)
  | c :: rest => lexStringLiteral (pos + 1) rest (c :: acc)

private def lexQuotedIdent (pos : Nat) (cs : List Char) (acc : List Char) :
    Except String (String × List Char × Nat) :=
  match cs with
  | [] => Except.error s!"unterminated quoted identifier at {pos}"
  | '"' :: '"' :: rest => lexQuotedIdent (pos + 2) rest ('"' :: acc)
  | '"' :: rest => Except.ok (String.ofList acc.reverse, rest, pos + 1)
  | c :: rest => lexQuotedIdent (pos + 1) rest (c :: acc)

private def skipLineComment (cs : List Char) : List Char :=
  match cs with
  | [] => []
  | '\n' :: rest => rest
  | _ :: rest => skipLineComment rest

private def skipBlockComment (pos : Nat) (cs : List Char) : Except String (List Char) :=
  match cs with
  | [] => Except.error s!"unterminated block comment at {pos}"
  | '*' :: '/' :: rest => Except.ok rest
  | _ :: rest => skipBlockComment (pos + 1) rest

private def takeWhileChar (p : Char → Bool) (cs : List Char) : List Char × List Char :=
  let rec go (acc : List Char) : List Char → List Char × List Char
    | [] => (acc.reverse, [])
    | c :: rest => if p c then go (c :: acc) rest else (acc.reverse, c :: rest)
  go [] cs

private def lexNumber (pos : Nat) (cs : List Char) : Except String (Token × List Char × Nat) :=
  let (intPart, rest1) := takeWhileChar Char.isDigit cs
  let (fraction, rest2, dotLen) :=
    match rest1 with
    | '.' :: r =>
        let (frac, r2) := takeWhileChar Char.isDigit r
        (frac, r2, 1)
    | _ => ([], rest1, 0)
  let (exponent, rest3, expLen) :=
    match rest2 with
    | e :: r =>
        if e == 'e' || e == 'E' then
          let (sign, r1, signLen) :=
            match r with
            | '+' :: rr => ([ '+'], rr, 1)
            | '-' :: rr => ([ '-'], rr, 1)
            | _ => ([], r, 0)
          let (digits, r2) := takeWhileChar Char.isDigit r1
          if digits.isEmpty then ([], rest2, 0)
          else (e :: sign ++ digits, r2, signLen + 1 + digits.length)
        else ([], rest2, 0)
    | _ => ([], rest2, 0)
  let text := String.ofList (intPart ++ (if dotLen == 0 then [] else '.' :: fraction) ++ exponent)
  let consumed := intPart.length + dotLen + fraction.length + expLen
  Except.ok ({ kind := .number, text := text, pos := pos }, rest3, pos + consumed)

private partial def lexChars (pos : Nat) (cs : List Char) : Except String (List Token) :=
  match cs with
  | [] => Except.ok []
  | c :: rest =>
      if c.isWhitespace then
        lexChars (pos + 1) rest
      else if c == '-' && rest.head? == some '-' then
        lexChars (pos + 2) (skipLineComment (rest.tail?.getD []))
      else if c == '/' && rest.head? == some '*' then
        match skipBlockComment (pos + 2) (rest.tail?.getD []) with
        | .error e => Except.error e
        | .ok remaining => lexChars (pos + 2) remaining
      else if c == '\'' then
        match lexStringLiteral (pos + 1) rest [] with
        | .error e => Except.error e
        | .ok (text, remaining, nextPos) =>
            match lexChars nextPos remaining with
            | .error e => Except.error e
            | .ok tokens => Except.ok ({ kind := .string, text := text, pos := pos } :: tokens)
      else if c == '"' then
        match lexQuotedIdent (pos + 1) rest [] with
        | .error e => Except.error e
        | .ok (text, remaining, nextPos) =>
            match lexChars nextPos remaining with
            | .error e => Except.error e
            | .ok tokens => Except.ok ({ kind := .ident, text := text, pos := pos } :: tokens)
      else if isIdentStart c then
        let (body, remaining) := takeWhileChar isIdentContinue rest
        let text := String.ofList (c :: body)
        match lexChars (pos + 1 + body.length) remaining with
        | .error e => Except.error e
        | .ok tokens => Except.ok ({ kind := .ident, text := text, pos := pos } :: tokens)
      else if c.isDigit then
        match lexNumber pos (c :: rest) with
        | .error e => Except.error e
        | .ok (tok, remaining, nextPos) =>
            match lexChars nextPos remaining with
            | .error e => Except.error e
            | .ok tokens => Except.ok (tok :: tokens)
      else
        let multi :=
          match c, rest with
          | '<', '=' :: _ => some "<="
          | '>', '=' :: _ => some ">="
          | '<', '>' :: _ => some "<>"
          | '!', '=' :: _ => some "!="
          | '|', '|' :: _ => some "||"
          | _, _ => none
        match multi with
        | some text =>
            match lexChars (pos + text.length) (rest.drop (text.length - 1)) with
            | .error e => Except.error e
            | .ok tokens => Except.ok ({ kind := .symbol, text := text, pos := pos } :: tokens)
        | none =>
            if "=<>+-*/%(),.;".toList.contains c then
              match lexChars (pos + 1) rest with
              | .error e => Except.error e
              | .ok tokens => Except.ok ({ kind := .symbol, text := String.ofList [c], pos := pos } :: tokens)
            else Except.error s!"unexpected character '{c}' at {pos}"

def lexSql (input : String) : Except String (List Token) :=
  lexChars 0 input.toList

private def tokenName : Option Token → String
  | none => "end of input"
  | some t => s!"'{t.text}' at {t.pos}"

private def expectKeyword (kw : String) (toks : List Token) :
    Except String (List Token) :=
  match toks with
  | t :: rest =>
      if t.kind == .ident && t.text.toLower == kw.toLower then Except.ok rest
      else Except.error s!"expected {kw}, found {tokenName (some t)}"
  | [] => Except.error s!"expected {kw}, found end of input"

private def expectSymbol (sym : String) (toks : List Token) :
    Except String (List Token) :=
  match toks with
  | t :: rest =>
      if t.kind == .symbol && t.text == sym then Except.ok rest
      else Except.error s!"expected '{sym}', found {tokenName (some t)}"
  | [] => Except.error s!"expected '{sym}', found end of input"

private def parseName (toks : List Token) : Except String (String × List Token) :=
  match toks with
  | t :: rest =>
      if t.kind == .ident then Except.ok (t.text, rest)
      else Except.error s!"expected identifier, found {tokenName (some t)}"
  | [] => Except.error "expected identifier, found end of input"

private def isReservedAliasWord (s : String) : Bool :=
  let w := s.toLower
  w == "from" || w == "where" || w == "group" || w == "having" ||
  w == "order" || w == "limit" || w == "offset" || w == "join" ||
  w == "inner" || w == "left" || w == "right" || w == "full" ||
  w == "cross" || w == "on" || w == "union" || w == "intersect" ||
  w == "except" || w == "as"

private def parseOptionalAlias (toks : List Token) :
    Except String (Option String × List Token) :=
  match toks with
  | t :: rest =>
      if t.kind == .ident && t.text.toLower == "as" then
        match rest with
        | name :: rest2 =>
            if name.kind == .ident then Except.ok (some name.text, rest2)
            else Except.error s!"expected alias after AS, found {tokenName (some name)}"
        | [] => Except.error "expected alias after AS, found end of input"
      else if t.kind == .ident && !isReservedAliasWord t.text then
        Except.ok (some t.text, rest)
      else Except.ok (none, toks)
  | [] => Except.ok (none, toks)

private partial def skipTypeArgs (ts : List Token) : Except String (List Token) :=
  match ts with
  | t :: r =>
      if t.kind == TokenKind.symbol && t.text == ")" then Except.ok r
      else skipTypeArgs r
  | [] => Except.error "unterminated type argument"

private def parseTypeName (toks : List Token) : Except String (CastTarget × List Token) :=
  match toks with
  | t :: rest =>
      if t.kind != TokenKind.ident then
        Except.error s!"expected type name, found {tokenName (some t)}"
      else
        let word := t.text.toLower
        let target : Option CastTarget :=
          if word == "boolean" || word == "bool" then some .boolean
          else if word == "integer" || word == "int" || word == "bigint" || word == "smallint" then some .integer
          else if word == "float" || word == "double" || word == "real" then some .floating
          else if word == "text" || word == "varchar" || word == "string" || word == "char" then some .text
          else if word == "binary" || word == "bytea" || word == "varbinary" then some .binary
          else none
        match target with
        | none => Except.error s!"unknown CAST target {t.text}"
        | some target =>
            match rest with
            | lp :: r1 =>
                if lp.kind == TokenKind.symbol && lp.text == "(" then
                  match skipTypeArgs r1 with
                  | .error e => Except.error e
                  | .ok r2 => Except.ok (target, r2)
                else Except.ok (target, rest)
            | [] => Except.ok (target, rest)
  | [] => Except.error "expected type name, found end of input"

mutual

partial def parseExpr (toks : List Token) : Except String (Expr × List Token) :=
  parseOr toks

partial def parseOr (toks : List Token) : Except String (Expr × List Token) :=
  match parseAnd toks with
  | .error e => Except.error e
  | .ok (left, rest) =>
      let rec go (acc : Expr) (ts : List Token) : Except String (Expr × List Token) :=
        match ts with
        | t :: r =>
            if t.kind == .ident && t.text.toLower == "or" then
              match parseAnd r with
              | .error e => Except.error e
              | .ok (right, r2) => go (Expr.binary acc .or right) r2
            else Except.ok (acc, ts)
        | [] => Except.ok (acc, ts)
      go left rest

partial def parseAnd (toks : List Token) : Except String (Expr × List Token) :=
  match parseNot toks with
  | .error e => Except.error e
  | .ok (left, rest) =>
      let rec go (acc : Expr) (ts : List Token) : Except String (Expr × List Token) :=
        match ts with
        | t :: r =>
            if t.kind == .ident && t.text.toLower == "and" then
              match parseNot r with
              | .error e => Except.error e
              | .ok (right, r2) => go (Expr.binary acc .andOp right) r2
            else Except.ok (acc, ts)
        | [] => Except.ok (acc, ts)
      go left rest

partial def parseNot (toks : List Token) : Except String (Expr × List Token) :=
  match toks with
  | t :: r =>
      if t.kind == .ident && t.text.toLower == "not" then
        match parseNot r with
        | .error e => Except.error e
        | .ok (e, r2) => Except.ok (Expr.unary .not e, r2)
      else parseComparison toks
  | [] => Except.error "expected expression, found end of input"

partial def parseComparison (toks : List Token) : Except String (Expr × List Token) :=
  match parseConcat toks with
  | .error e => Except.error e
  | .ok (left, rest) =>
      let rec go (acc : Expr) (ts : List Token) : Except String (Expr × List Token) :=
        match ts with
        | t :: r =>
            if t.kind == .symbol && (t.text == "=" || t.text == "<>" || t.text == "!=" ||
                t.text == "<" || t.text == "<=" || t.text == ">" || t.text == ">=") then
              let op :=
                if t.text == "=" then BinaryOp.eq
                else if t.text == "<>" || t.text == "!=" then BinaryOp.notEq
                else if t.text == "<" then BinaryOp.lt
                else if t.text == "<=" then BinaryOp.ltEq
                else if t.text == ">" then BinaryOp.gt
                else BinaryOp.gtEq
              match parseConcat r with
              | .error e => Except.error e
              | .ok (right, r2) => go (Expr.binary acc op right) r2
            else if t.kind == .ident then
              let word := t.text.toLower
              if word == "is" then
                match r with
                | t2 :: r2 =>
                    if t2.kind == .ident && t2.text.toLower == "not" then
                      match r2 with
                      | t3 :: r3 =>
                          if t3.kind == .ident && t3.text.toLower == "null" then
                            go (Expr.isNull acc true) r3
                          else Except.error s!"expected NULL after IS NOT, found {tokenName (some t3)}"
                      | [] => Except.error "expected NULL after IS NOT"
                    else if t2.kind == .ident && t2.text.toLower == "null" then
                      go (Expr.isNull acc false) r2
                    else Except.error s!"expected NULL after IS"
                | [] => Except.error "expected NULL after IS"
              else if word == "in" then
                match parseParenExprList r with
                | .error e => Except.error e
                | .ok (items, r2) => go (Expr.inList acc items false) r2
              else if word == "like" then
                match parseConcat r with
                | .error e => Except.error e
                | .ok (pattern, r2) => go (Expr.like acc pattern false) r2
              else if word == "between" then
                match parseConcat r with
                | .error e => Except.error e
                | .ok (low, r2) =>
                    match r2 with
                    | ta :: ra =>
                        if ta.kind == .ident && ta.text.toLower == "and" then
                          match parseConcat ra with
                          | .error e => Except.error e
                          | .ok (high, r3) => go (Expr.between acc low high false) r3
                        else Except.error s!"expected AND in BETWEEN, found {tokenName (some ta)}"
                    | [] => Except.error "expected AND in BETWEEN, found end of input"
              else if word == "not" then
                match r with
                | t2 :: r2 =>
                    if t2.kind == .ident && t2.text.toLower == "in" then
                      match parseParenExprList r2 with
                      | .error e => Except.error e
                      | .ok (items, r3) => go (Expr.inList acc items true) r3
                    else if t2.kind == .ident && t2.text.toLower == "like" then
                      match parseConcat r2 with
                      | .error e => Except.error e
                      | .ok (pattern, r3) => go (Expr.like acc pattern true) r3
                    else if t2.kind == .ident && t2.text.toLower == "between" then
                      match parseConcat r2 with
                      | .error e => Except.error e
                      | .ok (low, r3) =>
                          match r3 with
                          | ta :: ra =>
                              if ta.kind == .ident && ta.text.toLower == "and" then
                                match parseConcat ra with
                                | .error e => Except.error e
                                | .ok (high, r4) => go (Expr.between acc low high true) r4
                              else Except.error s!"expected AND in NOT BETWEEN, found {tokenName (some ta)}"
                          | [] => Except.error "expected AND in NOT BETWEEN"
                    else Except.ok (acc, ts)
                | [] => Except.ok (acc, ts)
              else Except.ok (acc, ts)
            else Except.ok (acc, ts)
        | [] => Except.ok (acc, ts)
      go left rest

partial def parseParenExprList (toks : List Token) : Except String (List Expr × List Token) :=
  match toks with
  | t :: r =>
      if t.kind == .symbol && t.text == "(" then
        match r with
        | close :: r2 =>
            if close.kind == .symbol && close.text == ")" then Except.ok ([], r2)
            else
              let rec items (acc : List Expr) (ts : List Token) : Except String (List Expr × List Token) :=
                match parseExpr ts with
                | .error e => Except.error e
                | .ok (e, r3) =>
                    match r3 with
                    | sep :: r4 =>
                        if sep.kind == .symbol && sep.text == "," then items (acc ++ [e]) r4
                        else if sep.kind == .symbol && sep.text == ")" then Except.ok (acc ++ [e], r4)
                        else Except.error s!"expected ',' or ')' in list, found {tokenName (some sep)}"
                    | [] => Except.error "unterminated expression list"
              items [] r
        | [] => Except.error "expected expression list after '('"
      else Except.error s!"expected '(', found {tokenName (some t)}"
  | [] => Except.error "expected '(', found end of input"

partial def parseConcat (toks : List Token) : Except String (Expr × List Token) :=
  match parseAdd toks with
  | .error e => Except.error e
  | .ok (left, rest) =>
      let rec go (acc : Expr) (ts : List Token) : Except String (Expr × List Token) :=
        match ts with
        | t :: r =>
            if t.kind == .symbol && t.text == "||" then
              match parseAdd r with
              | .error e => Except.error e
              | .ok (right, r2) => go (Expr.binary acc .concat right) r2
            else Except.ok (acc, ts)
        | [] => Except.ok (acc, ts)
      go left rest

partial def parseAdd (toks : List Token) : Except String (Expr × List Token) :=
  match parseMul toks with
  | .error e => Except.error e
  | .ok (left, rest) =>
      let rec go (acc : Expr) (ts : List Token) : Except String (Expr × List Token) :=
        match ts with
        | t :: r =>
            if t.kind == .symbol && (t.text == "+" || t.text == "-") then
              let op := if t.text == "+" then BinaryOp.add else BinaryOp.subtract
              match parseMul r with
              | .error e => Except.error e
              | .ok (right, r2) => go (Expr.binary acc op right) r2
            else Except.ok (acc, ts)
        | [] => Except.ok (acc, ts)
      go left rest

partial def parseMul (toks : List Token) : Except String (Expr × List Token) :=
  match parseUnary toks with
  | .error e => Except.error e
  | .ok (left, rest) =>
      let rec go (acc : Expr) (ts : List Token) : Except String (Expr × List Token) :=
        match ts with
        | t :: r =>
            if t.kind == .symbol && (t.text == "*" || t.text == "/" || t.text == "%") then
              let op :=
                if t.text == "*" then BinaryOp.multiply
                else if t.text == "/" then BinaryOp.divide
                else BinaryOp.modulo
              match parseUnary r with
              | .error e => Except.error e
              | .ok (right, r2) => go (Expr.binary acc op right) r2
            else Except.ok (acc, ts)
        | [] => Except.ok (acc, ts)
      go left rest

partial def parseUnary (toks : List Token) : Except String (Expr × List Token) :=
  match toks with
  | t :: r =>
      if t.kind == .symbol && t.text == "-" then
        match parseUnary r with
        | .error e => Except.error e
        | .ok (e, r2) => Except.ok (Expr.unary .negate e, r2)
      else if t.kind == .symbol && t.text == "+" then
        parseUnary r
      else parsePrimary toks
  | [] => Except.error "expected expression, found end of input"

partial def parsePrimary (toks : List Token) : Except String (Expr × List Token) :=
  match toks with
  | t :: r =>
      if t.kind == .symbol && t.text == "(" then
        match parseExpr r with
        | .error e => Except.error e
        | .ok (e, r2) =>
            match expectSymbol ")" r2 with
            | .error e => Except.error e
            | .ok r3 => Except.ok (e, r3)
      else if t.kind == .symbol && t.text == "*" then
        Except.ok (Expr.star, r)
      else if t.kind == .string then
        Except.ok (Expr.literal (.text t.text), r)
      else if t.kind == .number then
        if t.text.contains '.' || t.text.contains 'e' || t.text.contains 'E' then
          match parseSqlFloat t.text with
          | some f => Except.ok (Expr.literal (.float f), r)
          | none => Except.error s!"invalid numeric literal {t.text}"
        else
          match String.toInt? t.text with
          | some n => Except.ok (Expr.literal (.int n), r)
          | none => Except.error s!"invalid integer literal {t.text}"
      else if t.kind == .ident then
        let word := t.text.toLower
        if word == "null" then
          Except.ok (Expr.literal .null, r)
        else if word == "true" then
          Except.ok (Expr.literal (.bool true), r)
        else if word == "false" then
          Except.ok (Expr.literal (.bool false), r)
        else if word == "from" || word == "where" || word == "group" ||
                word == "having" || word == "order" || word == "limit" ||
                word == "offset" || word == "join" || word == "inner" ||
                word == "left" || word == "cross" || word == "on" ||
                word == "as" || word == "by" || word == "and" ||
                word == "or" || word == "not" || word == "in" ||
                word == "like" || word == "between" || word == "is" ||
                word == "asc" || word == "desc" || word == "nulls" ||
                word == "select" then
          Except.error s!"unexpected keyword {t.text}"
        else if word == "cast" then
          match r with
          | lp :: r1 =>
              if lp.kind == .symbol && lp.text == "(" then
                match parseExpr r1 with
                | .error e => Except.error e
                | .ok (e, r2) =>
                    match r2 with
                    | asTok :: r3 =>
                        if asTok.kind == .ident && asTok.text.toLower == "as" then
                          match parseTypeName r3 with
                          | .error e => Except.error e
                          | .ok (target, r4) =>
                              match expectSymbol ")" r4 with
                              | .error e => Except.error e
                              | .ok r5 => Except.ok (Expr.cast e target, r5)
                        else Except.error s!"expected AS in CAST, found {tokenName (some asTok)}"
                    | [] => Except.error "expected AS in CAST"
              else Except.error "expected '(' after CAST"
          | [] => Except.error "expected '(' after CAST"
        else
          match r with
          | lp :: r1 =>
              if lp.kind == .symbol && lp.text == "(" then
                let rec parseArgs (distinct : Bool) (ts : List Token) :
                    Except String (List Expr × List Token) :=
                  match ts with
                  | close :: r2 =>
                      if close.kind == .symbol && close.text == ")" then Except.ok ([], r2)
                      else
                        match parseExpr ts with
                        | .error e => Except.error e
                        | .ok (e, r3) =>
                            match r3 with
                            | sep :: r4 =>
                                if sep.kind == .symbol && sep.text == "," then
                                  match parseArgs distinct r4 with
                                  | .error e => Except.error e
                                  | .ok (rest, r5) => Except.ok (e :: rest, r5)
                                else if sep.kind == .symbol && sep.text == ")" then
                                  Except.ok ([e], r4)
                                else Except.error s!"expected ',' or ')' in function call, found {tokenName (some sep)}"
                            | [] => Except.error "unterminated function call"
                  | [] => Except.error "unterminated function call"
                match r1 with
                | distTok :: r2 =>
                    if distTok.kind == .ident && distTok.text.toLower == "distinct" then
                      match parseArgs true r2 with
                      | .error e => Except.error e
                      | .ok (args, r3) => Except.ok (Expr.function t.text args true, r3)
                    else
                      match parseArgs false r1 with
                      | .error e => Except.error e
                      | .ok (args, r3) => Except.ok (Expr.function t.text args false, r3)
                | [] => Except.error "unterminated function call"
              else
                match r with
                | dot :: nameTok :: r2 =>
                    if dot.kind == .symbol && dot.text == "." && nameTok.kind == .ident then
                      Except.ok (Expr.column (some t.text) nameTok.text, r2)
                    else Except.ok (Expr.column none t.text, r)
                | _ => Except.ok (Expr.column none t.text, r)
          | [] => Except.ok (Expr.column none t.text, r)
      else Except.error s!"unexpected token {tokenName (some t)}"
  | [] => Except.error "expected expression, found end of input"

end

partial def parseSelectItem (toks : List Token) : Except String (SelectItem × List Token) :=
  match toks with
  | t :: r =>
      if t.kind == .symbol && t.text == "*" then
        Except.ok (SelectItem.wildcard none, r)
      else if t.kind == .ident then
        match r with
        | dot :: starTok :: r2 =>
            if dot.kind == .symbol && dot.text == "." &&
               starTok.kind == .symbol && starTok.text == "*" then
              Except.ok (SelectItem.wildcard (some t.text), r2)
            else
              match parseExpr toks with
              | .error e => Except.error e
              | .ok (expr, r2') =>
                  match parseOptionalAlias r2' with
                  | .error e => Except.error e
                  | .ok (alias, r3) => Except.ok (SelectItem.expr expr alias, r3)
        | _ =>
            match parseExpr toks with
            | .error e => Except.error e
            | .ok (expr, r2') =>
                match parseOptionalAlias r2' with
                | .error e => Except.error e
                | .ok (alias, r3) => Except.ok (SelectItem.expr expr alias, r3)
      else
        match parseExpr toks with
        | .error e => Except.error e
        | .ok (expr, r2') =>
            match parseOptionalAlias r2' with
            | .error e => Except.error e
            | .ok (alias, r3) => Except.ok (SelectItem.expr expr alias, r3)
  | [] => Except.error "expected SELECT item, found end of input"

partial def parseProjection (toks : List Token) : Except String (List SelectItem × List Token) :=
  match parseSelectItem toks with
  | .error e => Except.error e
  | .ok (item, rest) =>
      let rec go (acc : List SelectItem) (ts : List Token) :
          Except String (List SelectItem × List Token) :=
        match ts with
        | sep :: r =>
            if sep.kind == .symbol && sep.text == "," then
              match parseSelectItem r with
              | .error e => Except.error e
              | .ok (it, r2) => go (acc ++ [it]) r2
            else Except.ok (acc, ts)
        | [] => Except.ok (acc, ts)
      go [item] rest

partial def parseTableRef (toks : List Token) : Except String (TableRef × List Token) :=
  match toks with
  | t :: r =>
      if t.kind == .string then
        match parseOptionalAlias r with
        | .error e => Except.error e
        | .ok (alias, r2) => Except.ok ({ source := .path t.text, alias := alias }, r2)
      else if t.kind == .ident then
        match r with
        | lp :: strTok :: rp :: r2 =>
            if t.text.toLower == "read_parquet" && lp.kind == .symbol && lp.text == "(" &&
               strTok.kind == .string && rp.kind == .symbol && rp.text == ")" then
              match parseOptionalAlias r2 with
              | .error e => Except.error e
              | .ok (alias, r3) => Except.ok ({ source := .path strTok.text, alias := alias }, r3)
            else
              match parseOptionalAlias r with
              | .error e => Except.error e
              | .ok (alias, r2') => Except.ok ({ source := .named t.text, alias := alias }, r2')
        | _ =>
            match parseOptionalAlias r with
            | .error e => Except.error e
            | .ok (alias, r2) => Except.ok ({ source := .named t.text, alias := alias }, r2)
      else Except.error s!"expected table reference, found {tokenName (some t)}"
  | [] => Except.error "expected table reference, found end of input"

mutual

partial def parseJoinsFrom (acc : List Join) (toks : List Token) :
    Except String (List Join × List Token) :=
  match toks with
  | comma :: r =>
      if comma.kind == TokenKind.symbol && comma.text == "," then
        match parseTableRef r with
        | .error e => Except.error e
        | .ok (ref, r2) => parseJoinsFrom (acc ++ [Join.mk .cross ref none]) r2
      else parseJoinTail acc toks
  | _ => parseJoinTail acc toks

partial def parseJoinTail (acc : List Join) (toks : List Token) :
    Except String (List Join × List Token) :=
  match toks with
  | t :: r =>
      if t.kind == TokenKind.ident && t.text.toLower == "join" then
        match parseTableRef r with
        | .error e => Except.error e
        | .ok (ref, r2) =>
            match r2 with
            | onTok :: r3 =>
                if onTok.kind == TokenKind.ident && onTok.text.toLower == "on" then
                  match parseExpr r3 with
                  | .error e => Except.error e
                  | .ok (on, r4) => parseJoinsFrom (acc ++ [Join.mk .inner ref (some on)]) r4
                else Except.error "INNER JOIN requires ON"
            | [] => Except.error "INNER JOIN requires ON"
      else if t.kind == TokenKind.ident && t.text.toLower == "cross" then
        match r with
        | joinTok :: r2 =>
            if joinTok.kind == TokenKind.ident && joinTok.text.toLower == "join" then
              match parseTableRef r2 with
              | .error e => Except.error e
              | .ok (ref, r3) => parseJoinsFrom (acc ++ [Join.mk .cross ref none]) r3
            else Except.error "expected JOIN after CROSS"
        | [] => Except.error "expected JOIN after CROSS"
      else if t.kind == TokenKind.ident && t.text.toLower == "left" then
        let r1 :=
          match r with
          | o :: rr => if o.kind == TokenKind.ident && o.text.toLower == "outer" then rr else r
          | [] => r
        match r1 with
        | joinTok :: r2 =>
            if joinTok.kind == TokenKind.ident && joinTok.text.toLower == "join" then
              match parseTableRef r2 with
              | .error e => Except.error e
              | .ok (ref, r3) =>
                  match r3 with
                  | onTok :: r4 =>
                      if onTok.kind == TokenKind.ident && onTok.text.toLower == "on" then
                        match parseExpr r4 with
                        | .error e => Except.error e
                        | .ok (on, r5) => parseJoinsFrom (acc ++ [Join.mk .left ref (some on)]) r5
                      else Except.error "LEFT JOIN requires ON"
                  | [] => Except.error "LEFT JOIN requires ON"
            else Except.error "expected JOIN after LEFT"
        | [] => Except.error "expected JOIN after LEFT"
      else if t.kind == TokenKind.ident && t.text.toLower == "inner" then
        match r with
        | joinTok :: r2 =>
            if joinTok.kind == TokenKind.ident && joinTok.text.toLower == "join" then
              match parseTableRef r2 with
              | .error e => Except.error e
              | .ok (ref, r3) =>
                  match r3 with
                  | onTok :: r4 =>
                      if onTok.kind == TokenKind.ident && onTok.text.toLower == "on" then
                        match parseExpr r4 with
                        | .error e => Except.error e
                        | .ok (on, r5) => parseJoinsFrom (acc ++ [Join.mk .inner ref (some on)]) r5
                      else Except.error "INNER JOIN requires ON"
                  | [] => Except.error "INNER JOIN requires ON"
            else Except.error "expected JOIN after INNER"
        | [] => Except.error "expected JOIN after INNER"
      else Except.ok (acc, toks)
  | [] => Except.ok (acc, toks)

end

partial def parseJoins (toks : List Token) : Except String (List Join × List Token) :=
  parseJoinsFrom [] toks

partial def parseOrderBy (toks : List Token) : Except String (List OrderByExpr × List Token) :=
  let rec item (ts : List Token) : Except String (OrderByExpr × List Token) :=
    match parseExpr ts with
    | .error e => Except.error e
    | .ok (e, r) =>
        let rec direction (desc : Bool) (nf : Option Bool) (ts2 : List Token) :
            Except String (OrderByExpr × List Token) :=
          match ts2 with
          | t :: r2 =>
              if t.kind == .ident && (t.text.toLower == "asc" || t.text.toLower == "desc") then
                let desc' := t.text.toLower == "desc"
                direction desc' nf r2
              else if t.kind == .ident && t.text.toLower == "nulls" then
                match r2 with
                | n :: r3 =>
                    if n.kind == .ident && (n.text.toLower == "first" || n.text.toLower == "last") then
                      direction desc (some (n.text.toLower == "first")) r3
                    else Except.error s!"expected FIRST or LAST after NULLS, found {tokenName (some n)}"
                | [] => Except.error "expected FIRST or LAST after NULLS"
              else Except.ok (OrderByExpr.mk e desc nf, ts2)
          | [] => Except.ok (OrderByExpr.mk e desc nf, ts2)
        direction false none r
  match item toks with
  | .error e => Except.error e
  | .ok (first, rest) =>
      let rec go (acc : List OrderByExpr) (ts : List Token) :
          Except String (List OrderByExpr × List Token) :=
        match ts with
        | comma :: r =>
            if comma.kind == .symbol && comma.text == "," then
              match item r with
              | .error e => Except.error e
              | .ok (o, r2) => go (acc ++ [o]) r2
            else Except.ok (acc, ts)
        | [] => Except.ok (acc, ts)
      go [first] rest

partial def parseExprList (toks : List Token) : Except String (List Expr × List Token) :=
  match parseExpr toks with
  | .error e => Except.error e
  | .ok (first, rest) =>
      let rec go (acc : List Expr) (ts : List Token) : Except String (List Expr × List Token) :=
        match ts with
        | comma :: r =>
            if comma.kind == .symbol && comma.text == "," then
              match parseExpr r with
              | .error e => Except.error e
              | .ok (e2, r2) => go (acc ++ [e2]) r2
            else Except.ok (acc, ts)
        | [] => Except.ok (acc, ts)
      go [first] rest

partial def parseQueryTail (q : SelectQuery) (toks : List Token) :
    Except String (SelectQuery × List Token) :=
  match toks with
  | t :: r =>
      if t.kind == .ident && t.text.toLower == "from" then
        match parseTableRef r with
        | .error e => Except.error e
        | .ok (ref, r2) =>
            match parseJoins r2 with
            | .error e => Except.error e
            | .ok (joins, r3) => parseQueryTail { q with from? := some ref, joins := joins } r3
      else if t.kind == .ident && t.text.toLower == "where" then
        match parseExpr r with
        | .error e => Except.error e
        | .ok (e, r2) => parseQueryTail { q with filter? := some e } r2
      else if t.kind == .ident && t.text.toLower == "group" then
        match r with
        | byTok :: r2 =>
            if byTok.kind == .ident && byTok.text.toLower == "by" then
              match parseExprList r2 with
              | .error e => Except.error e
              | .ok (exprs, r3) => parseQueryTail { q with groupBy := exprs } r3
            else Except.error "expected BY after GROUP"
        | [] => Except.error "expected BY after GROUP"
      else if t.kind == .ident && t.text.toLower == "having" then
        match parseExpr r with
        | .error e => Except.error e
        | .ok (e, r2) => parseQueryTail { q with having? := some e } r2
      else if t.kind == .ident && t.text.toLower == "order" then
        match r with
        | byTok :: r2 =>
            if byTok.kind == .ident && byTok.text.toLower == "by" then
              match parseOrderBy r2 with
              | .error e => Except.error e
              | .ok (orders, r3) => parseQueryTail { q with orderBy := orders } r3
            else Except.error "expected BY after ORDER"
        | [] => Except.error "expected BY after ORDER"
      else if t.kind == .ident && t.text.toLower == "limit" then
        match r with
        | n :: r2 =>
            if n.kind == .number then
              match String.toNat? n.text with
              | some value => parseQueryTail { q with limit? := some value } r2
              | none => Except.error s!"invalid LIMIT value {n.text}"
            else Except.error s!"expected number after LIMIT, found {tokenName (some n)}"
        | [] => Except.error "expected number after LIMIT"
      else if t.kind == .ident && t.text.toLower == "offset" then
        match r with
        | n :: r2 =>
            if n.kind == .number then
              match String.toNat? n.text with
              | some value => parseQueryTail { q with offset := value } r2
              | none => Except.error s!"invalid OFFSET value {n.text}"
            else Except.error s!"expected number after OFFSET, found {tokenName (some n)}"
        | [] => Except.error "expected number after OFFSET"
      else Except.ok (q, toks)
  | [] => Except.ok (q, toks)

partial def parseQuery (toks : List Token) : Except String (SelectQuery × List Token) :=
  match expectKeyword "select" toks with
  | .error e => Except.error e
  | .ok r =>
      let (distinct, r1) :=
        match r with
        | t :: rest =>
            if t.kind == .ident && t.text.toLower == "distinct" then (true, rest)
            else (false, r)
        | [] => (false, r)
      match parseProjection r1 with
      | .error e => Except.error e
      | .ok (projection, r2) =>
          if projection.isEmpty then Except.error "SELECT requires at least one projection"
          else parseQueryTail { distinct := distinct, projection := projection } r2


partial def parseExpression (input : String) : Except String Expr :=
  match lexSql input with
  | .error e => Except.error e
  | .ok toks =>
      match parseExpr toks with
      | .error e => Except.error e
      | .ok (e, rest) =>
          match rest with
          | [] => Except.ok e
          | t :: _ => Except.error s!"unexpected token {tokenName (some t)}"

def parseSql (input : String) : Except String SelectQuery :=
  match lexSql input with
  | .error e => Except.error e
  | .ok toks =>
      match parseQuery toks with
      | .error e => Except.error e
      | .ok (q, rest) =>
          match rest with
          | [] => Except.ok q
          | semi :: [] =>
              if semi.kind == .symbol && semi.text == ";" then Except.ok q
              else Except.error s!"unexpected token {tokenName (some semi)}"
          | t :: _ => Except.error s!"unexpected token {tokenName (some t)}"

end ParquetSpec
