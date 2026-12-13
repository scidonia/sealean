/-
  Importer from the printed Clang text AST into the vendored Cabs syntax.

  The input is the pair R0's inventory records: the text AST that
  `clang -Xclang -ast-dump` prints for the gcc-preprocessed text of one unit,
  read by `Sealean.C.Frontend.ClangAst`, and the record-layout dump that
  `-Xclang -fdump-record-layouts-complete` prints for the same text. The output
  is the existing Cabs vocabulary (`Sealean.C.Frontend.Cabs`), which is what the
  repository's own parser produces and what `Translate` consumes. No Cabs
  constructor is added.

  What the importer trusts Clang for, and what it re-derives, is stated for the
  item by its page and by the reader's module comment. In this module the trust
  is visible at four points: the printed syntactic shape of a node; the type a
  system typedef stands for, read from the dump's whole `TypedefDecl` stream
  before the project filter and expanded recursively, preferring the printed
  canonical part when one exists (`'size_t':'unsigned long'` and `'gid_t'` both
  expand to concrete specifiers, a project typedef stays `TSpec_name`); the
  association a `GenericSelectionExpr` marks as selected; and the bit width of
  a bitfield member, which only the layout dump prints. Every conversion, decay, fold and layout value is re-derived
  downstream.

  ## Printed type strings

  `parseTypeStringWith` is a total recursive-descent parser over the grammar
  Clang prints: qualifiers, `struct|union|enum <tag>`, the builtin keyword
  sequences, a typedef or tag name, `*` with qualifiers, `[N]` and `[]`,
  `(params)` with `...`, `typeof(expr)`/`typeof(type)`, and the parenthesised
  grouping of a function-pointer spelling such as `void (*)(void *)`. It takes
  the printed sugar and the canonical part separately, keeps a project typedef
  as `TSpec_name`, recursively expands a system typedef through the `TypeEnv`
  read from the dump's `TypedefDecl` stream (canonical part first), and maps a
  `typeof` by the rule below. A string it cannot parse is an
  `unresolvedType` refusal carrying the string, never a guess. `parseTypeString`
  is the environment-free form for a self-contained spelling.

  ## `typeof`

  A printed `typeof (<operand>)` with a canonical part takes that canonical
  spelling, which is the named trust above. Without one, the operand is parsed:
  a type spelling becomes `TSpec_typeof_type`, an expression spelling becomes
  `TSpec_typeof_expr` carrying `parsePrintedExpr`'s expression, and anything
  else is an `unresolvedType` refusal. `Translate` refuses both forms; resolving
  them needs the typed-expression channel in `Sealean/C/Source`, which this
  importer does not touch.

  ## Printed expression operands

  `parsePrintedExpr` parses the bounded expression subset the pinned units print
  as `typeof` operands: identifiers, integer/character/string constants, unary
  and prefix/postfix forms, binary operators and comma, member access, indexing,
  calls, casts, compound literals, `_Generic(<expr>, <type>: <expr>, …,
  default: <expr>)`, nested `typeof` type operands, conditional expressions and
  assignments. It shares the type grammar for every embedded type. A `_Generic`
  in operand text is emitted faithfully with every association (`CabsEgeneric`);
  the node path may instead take the association the dump marks as selected.

  ## Declarations

  The declaration pass maps `FunctionDecl` prototypes, `TypedefDecl`,
  `RecordDecl` definitions with their fields, `EnumDecl` and its enumerators,
  `StaticAssertDecl`, and file-scope `VarDecl`. A function type's parameters are
  rebuilt from the declaration's `ParmVarDecl` children, whose own printed types
  carry both the name and the spelling used; the printed `ret (params)` string
  contributes the return specifiers and the variadic flag. Attributes are
  dropped: no attribute is a typing or execution premise here, and emitting
  `Attrs` would make `Translate` refuse the declaration. Two shapes have no Cabs
  constructor and are dropped rather than emitted: a forward
  `RecordDecl`/`EnumDecl` (a binding with no members and no enumerators) and
  `EmptyDecl`/`LinkageSpecDecl`. A function with a `CompoundStmt` child is a
  definition: its parameters, storage and function specifiers are read exactly
  as for a prototype, and the body is the mapped block (`FunDef`). A statement
  node that is not a statement kind is an expression statement, so a kind with
  no mapped form is refused at the node rather than silently dropped.

  ## Expressions and statements

  `mapExpr` emits the Cabs form the syntax has and refuses a kind with none.
  `ImplicitCastExpr`, `ParenExpr` and `ConstantExpr` are wrappers dropped to
  their operand; `OpaqueValueExpr` is dropped only inside a `?:` and refused
  elsewhere. A call's callee and arguments are the bare operands of their
  implicit casts; a member access reads `.`/`->` from the printed payload; a
  `_Generic` selection emits only the association Clang marks `selected`; a
  predefined string emits its printed `StringLiteral` child after checking the
  decoded bytes against the node's own `const char[N]`. `RecoveryExpr` and
  `AtomicExpr` are explicit `unsupportedNode` refusals with their position, and
  every kind outside the table is refused by the default rule.

  `mapStmt` returns a list because one node can need several statements: a
  `DeclStmt` with two `VarDecl`s is two `CabsSdecl`s. Every container flattens
  that list, and a branch that maps to several statements becomes a block.
  `for` clauses are read from the five printed slots (a `<<<NULL>>>` line is an
  omitted slot), so `FC_expr`/`FC_decl` and the optional condition and update
  are faithful. A declaration for-initializer's `VarDecl`s become one
  `Declaration_base` carrying every `InitDecl` in printed order; a
  non-`VarDecl` declaration child is a named refusal.

  A bitfield member is `SDecl_bitfield` only when the paired layout dump prints
  a width for that member, which is `last - first + 1` from the layout's
  `<offset>:<first>-<last>` column. The text AST prints a bitfield's width as an
  expression child but never its width as a value; that child is used only as a
  consistency check, so a member the layout does not classify but Clang marks
  with a width expression is a named refusal instead of a plain field.
-/
import Sealean.C.Frontend.Cabs
import Sealean.C.Frontend.ClangAst

namespace Sealean.C.Frontend.ClangImport

open Sealean.C.Frontend.ClangAst (Pos Node Dump projectNodes)

/-! ## Errors and the entry-point types -/

/-- Why the importer refused a dump. `unresolvedType` names a printed type or
operand spelling outside the grammar, `unsupportedNode` a node kind with no
mapped Cabs form, and `malformedDump` an input whose shape contradicts the
grammar (a missing layout row, a declaration with no printed type, a dropped
subtree that held a project node). -/
inductive ImportErrorKind where
  | unresolvedType
  | unsupportedNode
  | malformedDump
  deriving Repr, BEq

/-- A structured refusal: the kind, the construct it is about (the printed
string, the node kind, or the record tag), the position the construct was read
at, and a message that names what was expected. -/
structure ImportError where
  kind : ImportErrorKind
  construct : String
  position : Pos
  message : String
  deriving Repr, BEq

/-- A position for a refusal that is not about one printed node. -/
def unknownPos : Pos := { file := "", line := 0, col := 0 }

private def errUnresolved (construct message : String) (position : Pos) :
    ImportError :=
  { kind := .unresolvedType
    construct := construct
    position := position
    message := message }

private def errUnsupported (construct message : String) (position : Pos) :
    ImportError :=
  { kind := .unsupportedNode
    construct := construct
    position := position
    message := message }

private def errMalformed (construct message : String) (position : Pos) :
    ImportError :=
  { kind := .malformedDump
    construct := construct
    position := position
    message := message }

/-- The two absolute roots of the recorded unit. The dump embeds the recording
host's paths, so they are arguments and never constants. -/
structure Roots where
  source : String
  build : String

/-- One typedef the dump declares, read before the project filter drops the
system declarations: the name, the printed type it stands for, and whether the
declaration's resolved location is a project file. -/
structure TypedefEntry where
  name : String
  sugar : String
  canonical : Option String
  project : Bool
  deriving Repr, BEq

/-- The typedef environment of one dump, read from every `TypedefDecl` node in
document order. A project entry stays `TSpec_name`; a system entry is expanded
through its printed underlying type, so a name arrives at concrete specifiers
without a guess. -/
structure TypeEnv where
  entries : List TypedefEntry := []

/-- The first entry for a name, or `none`. -/
def TypeEnv.lookup (env : TypeEnv) (name : String) : Option TypedefEntry :=
  env.entries.find? (fun e => e.name == name)

/-! ## Cabs locations and small helpers -/

private def cposOf (p : Pos) : CerbLocation.Pos :=
  { file := p.file
    line := p.line
    col := p.col
    lexingFile := p.file
    lexingLine := p.line }

private def locOf (p : Option Pos) : CerbLocation.Loc :=
  match p with
  | some p => .point (cposOf p)
  | none => .unknown

private def identAt (p : Option Pos) (name : String) : identifier :=
  Identifier (locOf p) name

private def code (c : Char) : Nat := c.toNat

private def isSpaceChar (c : Char) : Bool := code c = 32 || code c = 9

private def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def isLetter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def isIdentStart (c : Char) : Bool := isLetter c || code c = 95

private def isIdentCont (c : Char) : Bool := isIdentStart c || isDigit c

private def isIdentText (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => isIdentStart c && rest.all isIdentCont

private def isAllDigits (s : String) : Bool :=
  !s.isEmpty && s.toList.all isDigit

private def trimStr (s : String) : String :=
  let cs := s.toList.dropWhile isSpaceChar
  String.ofList (cs.reverse.dropWhile isSpaceChar).reverse

private def natOf (s : String) : Option Nat :=
  if isAllDigits s then
    some (s.toList.foldl (fun acc c => acc * 10 + (code c - 48)) 0)
  else none

/-! ## Tokens of a printed type or operand spelling -/

private inductive TKind where
  | ident
  | number
  | charLit
  | stringLit
  | punct
  deriving DecidableEq, BEq, Repr

private structure Tok where
  kind : TKind
  text : String
  deriving BEq, Repr

private def tokIs (t : Tok) (s : String) : Bool := t.kind == .punct && t.text == s

/-- The form of a prefix operator: a plain unary operator, or a prefix
`++`/`--` (`increment = true` for `++`). -/
private inductive UnaryForm where
  | plain (op : cabs_unary_operator)
  | pre (increment : Bool)

private def multiOps : List String :=
  ["<<=", ">>=", "...", "->", "++", "--", "<<", ">>", "<=", ">=", "==", "!=",
   "&&", "||", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^="]

private def matchPrefix : List Char → String → Option (String × List Char)
  | [], _ => none
  | cs, op =>
    let opCs := op.toList
    if (cs.take opCs.length) = opCs then
      some (op, cs.drop opCs.length)
    else none

private partial def readOp (cs : List Char) : String × List Char :=
  match multiOps.findSome? (fun op => matchPrefix cs op) with
  | some hit => hit
  | none =>
    match cs with
    | c :: rest => (String.singleton c, rest)
    | [] => ("", [])

private partial def readIdent (cs : List Char) : String × List Char :=
  let name := String.ofList (cs.takeWhile isIdentCont)
  (name, cs.drop name.length)

private partial def readNumber (cs : List Char) : String × List Char :=
  let num := String.ofList (cs.takeWhile isIdentCont)
  (num, cs.drop num.length)

private partial def readCharLit : List Char → String × List Char
  | [] => ("", [])
  | c :: rest =>
    if c = '\\' then
      match rest with
      | e :: rest2 =>
        let close := rest2.dropWhile (fun x => x ≠ '\'')
        ("'" ++ String.ofList ['\\', e] ++ "'", close.drop 1)
      | [] => ("'", [])
    else
      match rest with
      | _ :: rest2 => ("'" ++ String.singleton c ++ "'", rest2)
      | [] => ("'", [])

private partial def readStringLit : List Char → String × List Char
  | [] => ("", [])
  | c :: rest =>
    if c = '\\' then
      match rest with
      | e :: rest2 =>
        let (body, after) := readStringLit rest2
        ("\\" ++ String.singleton e ++ body, after)
      | [] => ("\\", [])
    else if c = '"' then ("", rest)
    else
      let (body, after) := readStringLit rest
      (String.singleton c ++ body, after)

private partial def lexChars : List Char → List Tok
  | [] => []
  | c :: rest =>
    if isSpaceChar c then lexChars rest
    else if c = '\'' then
      let (text, after) := readCharLit (c :: rest)
      { kind := .charLit, text := text } :: lexChars after
    else if c = '"' then
      let (body, after) := readStringLit rest
      { kind := .stringLit, text := body } :: lexChars after
    else if isDigit c then
      let (num, after) := readNumber (c :: rest)
      { kind := .number, text := num } :: lexChars after
    else if isIdentStart c then
      let (name, after) := readIdent (c :: rest)
      { kind := .ident, text := name } :: lexChars after
    else
      let (op, after) := readOp (c :: rest)
      { kind := .punct, text := op } :: lexChars after

private def lexTokens (s : String) : List Tok := lexChars s.toList

private def numberBody (text : String) : String :=
  String.ofList (text.toList.takeWhile (fun c =>
    isDigit c || c = 'x' || c = 'X' || c = 'b' || c = 'B' ||
      ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')))

private def numberSuffix (text : String) : Option cabs_integer_suffix :=
  let suffix := (String.ofList (text.toList.drop (numberBody text).length)).toLower
  match suffix with
  | "" => none
  | "u" => some CabsSuffix_U
  | "ul" | "lu" => some CabsSuffix_UL
  | "ull" | "llu" => some CabsSuffix_ULL
  | "l" => some CabsSuffix_L
  | "ll" => some CabsSuffix_LL
  | _ => none

/-! ## A printed line's words and type spellings -/

/-- One item of a printed line: a whitespace-separated word outside single
quotes, or the content of one single-quoted group. -/
private inductive Item where
  | word (s : String)
  | quoted (s : String)

private partial def readQuotedItem : List Char → String × List Char
  | [] => ("", [])
  | c :: rest =>
    if c = '\'' then ("", rest)
    else
      let (body, after) := readQuotedItem rest
      (String.singleton c ++ body, after)

private partial def readWordItem : List Char → String × List Char
  | [] => ("", [])
  | c :: rest =>
    if isSpaceChar c || c = '\'' then ("", c :: rest)
    else
      let (body, after) := readWordItem rest
      (String.singleton c ++ body, after)

private partial def scanItems : List Char → List Item
  | [] => []
  | c :: rest =>
    if isSpaceChar c then scanItems rest
    else if c = '\'' then
      let (body, after) := readQuotedItem rest
      Item.quoted body :: scanItems after
    else
      let (word, after) := readWordItem (c :: rest)
      Item.word word :: scanItems after

/-- The words and type spellings of one printed line: the words before the first
quoted type, the printed type spellings with their canonical parts, the words
after the first type (payload flags and values), and every quoted group in
order (a type, a referenced name, a character constant). -/
private structure LineScan where
  pre : List String
  groups : List (String × Option String)
  tailWords : List String
  quoted : List String

private structure ScanState where
  groups : List (String × Option String) := []
  current : Option (String × Option String) := none
  tail : List String := []
  quoted : List String := []

private def closeGroup (st : ScanState) : ScanState :=
  match st.current with
  | some g => { st with groups := g :: st.groups, current := none }
  | none => st

private partial def scanAfter (st : ScanState) : List Item → ScanState
  | [] => closeGroup st
  | Item.word w :: rest =>
    scanAfter { st with tail := w :: st.tail } rest
  | Item.quoted q :: rest =>
    match st.current with
    | none =>
      scanAfter { st with current := some (q, none), quoted := q :: st.quoted } rest
    | some (sugar, none) =>
      if st.tail.head? = some ":" then
        scanAfter
          ({ st with
             current := some (sugar, some q)
             quoted := q :: st.quoted
             tail := st.tail.tail }) rest
      else
        scanAfter
          ({ st with
             groups := (sugar, none) :: st.groups
             current := some (q, none)
             quoted := q :: st.quoted }) rest
    | some g =>
      scanAfter
        ({ st with
           groups := g :: st.groups
           current := some (q, none)
           quoted := q :: st.quoted }) rest

private def lineScan (line : String) : LineScan :=
  let items := scanItems line.toList
  let rec splitPrefix : List Item → List String
    | Item.word w :: rest => w :: splitPrefix rest
    | _ => []
  let rec dropPrefix : List Item → List Item
    | Item.word _ :: rest => dropPrefix rest
    | rest => rest
  let st := scanAfter {} (dropPrefix items)
  { pre := splitPrefix items
    groups := st.groups.reverse
    tailWords := st.tail.reverse
    quoted := st.quoted.reverse }

/-- The name Clang prints for a declaration: the last identifier-shaped word
before the type spelling. -/
private def lineName (scan : LineScan) : Option String :=
  scan.pre.reverse.find? isIdentText

/-- The identifier-shaped word a record or enum declaration prints after the
tag keyword (`struct commonio_entry definition`). -/
private def tailName (scan : LineScan) : Option String :=
  (scan.pre.filter (fun w => w != "definition")).reverse.find? isIdentText

/-- Every double-quoted string on a line, undecoded: the printed escapes are
kept as the source spelling the parser's literal representation carries. -/
private partial def doubleQuoted : List Char → List String
  | [] => []
  | c :: rest =>
    if c = '"' then
      let (body, after) := readStringLit rest
      body :: doubleQuoted after
    else doubleQuoted rest

private def stringLiteralsOf (line : String) : List String :=
  doubleQuoted line.toList

/-- The first single-quoted group of a text fragment. -/
private def firstSingleQuotedText (s : String) : Option String :=
  match s.splitOn "'" with
  | _ :: q :: _ => some q
  | _ => none

/-- The name a `DeclRefExpr` refers to: the quoted group after the referenced
declaration's printed address, which is the last `0x` token on the line. This
survives a canonical type part without reading it as the name. -/
private def declRefNameOfLine (line : String) : Option String :=
  match line.splitOn "0x" with
  | [] => none
  | parts =>
    match parts.reverse.head? with
    | some tail => firstSingleQuotedText tail
    | none => none

/-- One source character or one escape sequence, the representation the parser's
string and character constants carry. -/
private partial def splitBody : List Char → List String
  | [] => []
  | '\\' :: c :: rest =>
    let esc := String.ofList ['\\', c]
    match c with
    | 'x' =>
      let hex := rest.takeWhile isIdentCont
      ("\\x" ++ String.ofList hex) :: splitBody (rest.drop hex.length)
    | 'u' => ("\\u" ++ String.ofList (rest.take 4)) :: splitBody (rest.drop 4)
    | 'U' => ("\\U" ++ String.ofList (rest.take 8)) :: splitBody (rest.drop 8)
    | _ => esc :: splitBody rest
  | c :: rest => String.singleton c :: splitBody rest

private def characterBody (text : String) : String :=
  match text.toList with
  | '\'' :: rest => String.ofList (rest.take (rest.length - 1))
  | _ => text

private def hexDigitChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- The body of a character constant whose printed form is its numeric value,
in the hand parser's convention: the source-spelling text between the quotes.
Named escapes are used where C has one, other printable ASCII stands for
itself, and every other byte is a two-digit lowercase `\x` escape. A value
that is not a single byte is a multi-character constant, which has no admitted
meaning. -/
private def characterBodyOfValue (value : Nat) : Option String :=
  match value with
  | 0 => some "\\0"
  | 7 => some "\\a"
  | 8 => some "\\b"
  | 9 => some "\\t"
  | 10 => some "\\n"
  | 11 => some "\\v"
  | 12 => some "\\f"
  | 13 => some "\\r"
  | 34 => some "\\\""
  | 39 => some "\\'"
  | 92 => some "\\\\"
  | _ =>
    if 32 ≤ value && value ≤ 126 then
      some (String.singleton (Char.ofNat value))
    else if value < 256 then
      some ("\\x" ++ String.singleton (hexDigitChar (value / 16)) ++
        String.singleton (hexDigitChar (value % 16)))
    else none

private def stringLiteral (p : Option Pos) (text : String) : cabs_string_literal :=
  (none, [(locOf p, splitBody text.toList)])

/-! ## The printed type and operand grammar -/

private structure TypeCtx where
  env : TypeEnv
  source : String
  /-- Typedef names already expanded on this path, for cycle detection. -/
  visited : List String := []
  /-- Expansion depth, capped so a malformed chain cannot recurse forever. -/
  depth : Nat := 0

private structure SpecAcc where
  types : List cabs_type_specifier := []
  quals : List cabs_type_qualifier := []
  sawType : Bool := false

private def addSpec (acc : SpecAcc) (s : cabs_type_specifier_) : SpecAcc :=
  { acc with types := acc.types ++ [TSpec (locOf none) s], sawType := true }

private def addQual (acc : SpecAcc) (q : cabs_type_qualifier) : SpecAcc :=
  { acc with quals := acc.quals ++ [q] }

private def builtinSpec (t : String) : Option cabs_type_specifier_ :=
  match t with
  | "void" => some TSpec_void
  | "char" => some TSpec_char
  | "short" => some TSpec_short
  | "int" => some TSpec_int
  | "long" => some TSpec_long
  | "float" => some TSpec_float
  | "double" => some TSpec_double
  | "signed" | "__signed__" => some TSpec_signed
  | "unsigned" => some TSpec_unsigned
  | "_Bool" | "bool" => some TSpec_Bool
  | "_Complex" | "__complex__" => some TSpec_Complex
  | _ => none

private def isTypeKeyword (t : String) : Bool :=
  (builtinSpec t).isSome ||
    ["const", "volatile", "restrict", "__restrict", "__restrict__", "_Atomic",
     "struct", "union", "enum", "typeof", "__typeof__"].any (fun k => k = t)

private def isUnmappedOperandKeyword (t : String) : Bool :=
  ["sizeof", "_Alignof", "alignof", "__alignof__", "_Static_assert",
   "static_assert", "typeof", "__typeof__"].any (fun k => k = t)

private def isQualifierWord (t : String) : Option cabs_type_qualifier :=
  match t with
  | "const" => some Q_const
  | "volatile" => some Q_volatile
  | "restrict" | "__restrict" | "__restrict__" => some Q_restrict
  | "_Atomic" => some Q_Atomic
  | _ => none

private def specifiersOf (types : List cabs_type_specifier)
    (quals : List cabs_type_qualifier) (storage : List storage_class_specifier)
    (funcs : List function_specifier) : specifiers :=
  { storage_classes := storage
    type_specifiers := types
    type_qualifiers := quals
    function_specifiers := funcs
    alignment_specifiers := []
    specifier_attributes := Attrs [] }

/-- A parameter declaration from a parsed type spelling; a parameter list in a
printed type carries no names. -/
private def parameterOf (tn : type_name) : parameter_declaration :=
  match tn with
  | Type_name _ specs quals _ abs =>
    PDeclaration_abs_decl (Attrs []) (specifiersOf specs quals [] []) abs

/-- Thread a concrete innermost declarator through an abstract declarator's
direct part, keeping each pointer level where the abstract declarator put it. -/
private partial def concretizeDirect :
    direct_abstract_declarator → direct_declarator → direct_declarator
  | DAbs_abs_declarator abs, inner =>
    match abs with
    | AbsDecl_pointer p => DDecl_declarator (Declarator (some p) inner)
    | AbsDecl_direct p d => DDecl_declarator (Declarator p (concretizeDirect d inner))
  | DAbs_array none arr, inner => DDecl_array inner arr
  | DAbs_array (some d) arr, inner => DDecl_array (concretizeDirect d inner) arr
  | DAbs_function none ptl, inner => DDecl_function inner ptl
  | DAbs_function (some d) ptl, inner => DDecl_function (concretizeDirect d inner) ptl

/-- The concrete declarator for an abstract declarator and a concrete innermost
declarator. -/
private def concretize (abs : Option abstract_declarator)
    (inner : direct_declarator) : declarator :=
  match abs with
  | none => Declarator none inner
  | some (AbsDecl_pointer p) => Declarator (some p) inner
  | some (AbsDecl_direct p d) => Declarator p (concretizeDirect d inner)

private def identifierDeclarator (p : Option Pos) (name : String) : direct_declarator :=
  DDecl_identifier (Attrs []) (identAt p name)

/-- The concrete declarator for a printed type and a declared name. -/
private def declaratorOfType (tn : type_name) (name : String)
    (loc : CerbLocation.Loc) : declarator :=
  match tn with
  | Type_name _ _ _ _ abs =>
    concretize abs (DDecl_identifier (Attrs []) (Identifier loc name))

private def absOf (tn : type_name) : Option abstract_declarator :=
  match tn with
  | Type_name _ _ _ _ abs => abs

private def specsOf (tn : type_name) : List cabs_type_specifier :=
  match tn with
  | Type_name _ specs _ _ _ => specs

private def qualsOf (tn : type_name) : List cabs_type_qualifier :=
  match tn with
  | Type_name _ _ quals _ _ => quals

mutual

/-- Set a pointer chain's innermost tail. -/
  private partial def appendPointerTail (p : pointer_declarator)
      (tail : Option pointer_declarator) : pointer_declarator :=
    match p with
    | PDecl loc attrs quals none => PDecl loc attrs quals tail
    | PDecl loc attrs quals (some inner) =>
      PDecl loc attrs quals (some (appendPointerTail inner tail))

/-- Place an abstract declarator at the innermost position of a direct part. -/
  private partial def fillDirect (d : direct_abstract_declarator)
      (absO : abstract_declarator) : direct_abstract_declarator :=
    match d with
    | DAbs_abs_declarator inner => DAbs_abs_declarator (fillAbstract inner absO)
    | DAbs_array none arr => DAbs_array (some (DAbs_abs_declarator absO)) arr
    | DAbs_array (some inner) arr => DAbs_array (some (fillDirect inner absO)) arr
    | DAbs_function none ptl => DAbs_function (some (DAbs_abs_declarator absO)) ptl
    | DAbs_function (some inner) ptl => DAbs_function (some (fillDirect inner absO)) ptl

/-- Place an abstract declarator at the innermost position of another. -/
  private partial def fillAbstract (aE : abstract_declarator)
      (absO : abstract_declarator) : abstract_declarator :=
    match aE with
    | AbsDecl_pointer p =>
      match absO with
      | AbsDecl_pointer q => AbsDecl_pointer (appendPointerTail p (some q))
      | AbsDecl_direct q d => AbsDecl_direct (appendPointerTail p q) d
    | AbsDecl_direct p d => AbsDecl_direct p (fillDirect d absO)

end

/-- Compose a typedef's underlying declarator with the declarator written
around the typedef's name (`P *x` where `P` is a pointer typedef). -/
private def composeAbs (absE absO : Option abstract_declarator) :
    Option abstract_declarator :=
  match absE, absO with
  | none, absO => absO
  | absE, none => absE
  | some aE, some aO => some (fillAbstract aE aO)

/-- Remove the token list between a `(` and its matching `)`; the opening
parenthesis has already been consumed. -/
private partial def takeBalanced (depth : Nat) (acc : List Tok) :
    List Tok → Option (List Tok × List Tok)
  | [] => none
  | t :: rest =>
    if tokIs t "(" then takeBalanced (depth + 1) (t :: acc) rest
    else if tokIs t ")" then
      if depth = 1 then some (acc.reverse, rest)
      else takeBalanced (depth - 1) (t :: acc) rest
    else takeBalanced depth (t :: acc) rest

/-- Split a printed function type `ret (params)` into the return-type tokens,
the parameter-list tokens and whether a `...` is present. -/
private def splitFunctionType (toks : List Tok) :
    Option (List Tok × List Tok × Bool) :=
  let rec find : List Tok → List Tok → Option (List Tok × List Tok × Bool)
    | _, [] => none
    | acc, t :: rest =>
      if tokIs t "(" then
        match takeBalanced 1 [] rest with
        | some (inside, after) =>
          if after.isEmpty then
            some (acc.reverse, inside, inside.any (fun x => tokIs x "..."))
          else none
        | none => none
      else find (t :: acc) rest
  find [] toks

mutual

/-- Assemble an abstract declarator from a pointer chain and a direct part. -/
  private partial def assembleAbs (ptr : Option pointer_declarator)
      (direct : Option direct_abstract_declarator) : Option abstract_declarator :=
    match ptr, direct with
    | some p, some d => some (AbsDecl_direct (some p) d)
    | some p, none => some (AbsDecl_pointer p)
    | none, some d => some (AbsDecl_direct none d)
    | none, none => none

/-- Parse one printed type spelling and return the tokens left over. A base that
is exactly one system typedef name is expanded through the environment: the
typedef's own printed type becomes the specifiers and the surrounding
declarator is applied around it. -/
  private partial def parseTypeName (ctx : TypeCtx) : List Tok →
      Except ImportError (type_name × List Tok)
    | toks => do
      let (acc, rest) ← parseSpecs ctx {} toks
      if !acc.sawType then
        throw (errUnresolved ctx.source "no type specifier" unknownPos)
      match acc.types with
      | [TSpec _ (TSpec_name (Identifier _ name))] =>
        match ctx.env.lookup name with
        | some entry =>
          if entry.project then do
            let (abs, rest) ← parseOuter ctx rest
            pure (Type_name (Attrs []) acc.types acc.quals [] abs, rest)
          else expandBase ctx entry acc.quals rest
        | none => do
          let (abs, rest) ← parseOuter ctx rest
          pure (Type_name (Attrs []) acc.types acc.quals [] abs, rest)
      | _ => do
        let (abs, rest) ← parseOuter ctx rest
        pure (Type_name (Attrs []) acc.types acc.quals [] abs, rest)

/-- The surrounding declarator of a type spelling, after its specifiers. -/
  private partial def parseOuter (ctx : TypeCtx) (toks : List Tok) :
      Except ImportError (Option abstract_declarator × List Tok) := do
    let (ptr, rest) ← parsePointers ctx toks
    let (direct, rest) ← parseDirect ctx rest
    pure (assembleAbs ptr direct, rest)

/-- Expand a system typedef: parse its printed underlying type and apply the
surrounding declarator around it. A cycle or an over-deep chain is a refusal.
When the resolved spelling is outside the printed-type grammar (an anonymous
record, for example) the written name is kept instead: it is the source's own
spelling, and resolving a name is `Translate`'s business, not the import's.
The fallback is confined to this expansion; a directly printed anonymous tag is
still refused. -/
  private partial def expandBase (ctx : TypeCtx) (entry : TypedefEntry)
      (outerQuals : List cabs_type_qualifier) (rest : List Tok) :
      Except ImportError (type_name × List Tok) := do
    if ctx.visited.any (fun n => n = entry.name) then
      throw (errUnresolved ctx.source
        s!"cyclic typedef chain at '{entry.name}'" unknownPos)
    if ctx.depth > 32 then
      throw (errUnresolved ctx.source
        s!"typedef expansion deeper than 32 at '{entry.name}'" unknownPos)
    let innerText := entry.canonical.getD entry.sugar
    let innerCtx : TypeCtx :=
      { ctx with
        visited := entry.name :: ctx.visited
        depth := ctx.depth + 1
        source := innerText }
    let applyOuter (innerSpecs : List cabs_type_specifier)
        (innerQuals : List cabs_type_qualifier) (absE : Option abstract_declarator) :
        Except ImportError (type_name × List Tok) := do
      let (ptr, after) ← parsePointers ctx rest
      let (direct, after) ← parseDirect ctx after
      let absO := assembleAbs ptr direct
      pure (Type_name (Attrs []) innerSpecs (outerQuals ++ innerQuals) []
        (composeAbs absE absO), after)
    match parseTypeName innerCtx (lexTokens innerText) with
    | .ok (Type_name _ innerSpecs innerQuals _ absE, []) =>
      applyOuter innerSpecs innerQuals absE
    | .ok (_, _ :: _) =>
      throw (errUnresolved innerText
        "trailing tokens after a typedef's type" unknownPos)
    | .error _ =>
      applyOuter [TSpec (locOf none) (TSpec_name (identAt none entry.name))] [] none

  private partial def parseSpecs (ctx : TypeCtx) (acc : SpecAcc) :
      List Tok → Except ImportError (SpecAcc × List Tok)
    | [] => pure (acc, [])
    | t :: rest =>
      match t.kind with
      | .ident =>
        match t.text with
        | "struct" =>
          parseTaggedNamed ctx acc (fun i => TSpec_struct (Attrs []) i none) rest
        | "union" =>
          parseTaggedNamed ctx acc (fun i => TSpec_union (Attrs []) i none) rest
        | "enum" =>
          parseTaggedNamed ctx acc (fun i => TSpec_enum (Attrs []) i none) rest
        | "typeof" | "__typeof__" => parseTypeofSpec ctx acc rest
        | "_Atomic" =>
          match rest with
          | p :: after =>
            if tokIs p "(" then
              match takeBalanced 1 [] after with
              | some (operand, after2) => do
                let tn ← parseWholeTypeOperand ctx operand
                parseSpecs ctx (addSpec acc (TSpec_Atomic tn)) after2
              | none => failType ctx "unbalanced '_Atomic('"
            else parseSpecs ctx (addQual acc Q_Atomic) rest
          | [] => parseSpecs ctx (addQual acc Q_Atomic) rest
        | word =>
          match isQualifierWord word with
          | some q => parseSpecs ctx (addQual acc q) rest
          | none =>
            match builtinSpec word with
            | some s => parseSpecs ctx (addSpec acc s) rest
            | none =>
              if acc.sawType then pure (acc, t :: rest)
              else
                match ctx.env.lookup word with
                | some _ =>
                  parseSpecs ctx (addSpec acc (TSpec_name (identAt none word))) rest
                | none =>
                  throw (errUnresolved ctx.source
                    s!"unknown type name '{word}'" unknownPos)
      | _ => pure (acc, t :: rest)

  private partial def failType (ctx : TypeCtx) (message : String) :
      Except ImportError α :=
    .error (errUnresolved ctx.source message unknownPos)

  /-- `struct|union|enum` with its tag; the anonymous `(unnamed at …)` form has
  no Cabs spelling. -/
  private partial def parseTaggedNamed (ctx : TypeCtx) (acc : SpecAcc)
      (mk : Option identifier → cabs_type_specifier_) :
      List Tok → Except ImportError (SpecAcc × List Tok)
    | [] => failType ctx "tag keyword at the end of a type"
    | t :: rest =>
      if t.kind = .ident then
        parseSpecs ctx (addSpec acc (mk (some (identAt none t.text)))) rest
      else if t.kind == .punct && (t.text == "(" || t.text == "{") then
        throw (errUnresolved ctx.source
          "an anonymous struct or union has no Cabs spelling and no model type"
          unknownPos)
      else failType ctx "tag keyword not followed by a tag name"

  /-- `typeof (` operand `)`, resolved by the rule for the two printed cases. -/
  private partial def parseTypeofSpec (ctx : TypeCtx) (acc : SpecAcc) :
      List Tok → Except ImportError (SpecAcc × List Tok)
    | [] => failType ctx "typeof at the end of a type"
    | t :: rest =>
      if !tokIs t "(" then failType ctx "typeof without a parenthesised operand"
      else
        match takeBalanced 1 [] rest with
        | none => failType ctx "unbalanced typeof operand"
        | some (operand, after) =>
          match parseTypeName ctx operand with
          | .ok (tn, []) => parseSpecs ctx (addSpec acc (TSpec_typeof_type tn)) after
          | _ =>
            match parseExprTokens ctx operand with
            | .ok (e, []) =>
              parseSpecs ctx (addSpec acc (TSpec_typeof_expr e)) after
            | _ => failType ctx
              "typeof operand is outside the printed type and expression grammars"

  private partial def parseWholeTypeOperand (ctx : TypeCtx) (toks : List Tok) :
      Except ImportError type_name :=
    match parseTypeName ctx toks with
    | .ok (tn, []) => pure tn
    | .ok (_, _ :: _) =>
      .error (errUnresolved ctx.source "trailing tokens in a type operand" unknownPos)
    | .error e => .error e

  private partial def parsePointers (ctx : TypeCtx) :
      List Tok → Except ImportError (Option pointer_declarator × List Tok)
    | t :: rest =>
      if tokIs t "*" then do
        let (quals, rest) ← parsePtrQuals ctx rest
        let (inner, rest) ← parsePointers ctx rest
        pure (some (PDecl (locOf none) (Attrs []) quals inner), rest)
      else pure (none, t :: rest)
    | [] => pure (none, [])

  private partial def parsePtrQuals (ctx : TypeCtx) :
      List Tok → Except ImportError (List cabs_type_qualifier × List Tok)
    | t :: rest =>
      match (if t.kind = .ident then isQualifierWord t.text else none) with
      | some q => do
        let (qs, rest) ← parsePtrQuals ctx rest
        pure (q :: qs, rest)
      | none => pure ([], t :: rest)
    | [] => pure ([], [])

  private partial def parseDirect (ctx : TypeCtx) :
      List Tok → Except ImportError (Option direct_abstract_declarator × List Tok)
    | t :: rest =>
      if tokIs t "(" then
        match rest with
        | t2 :: _ =>
          if tokIs t2 "*" || tokIs t2 "(" || tokIs t2 "[" then do
            let (inner, rest) ← parseAbsDecl ctx rest
            match inner with
            | none => failType ctx "empty parenthesised declarator"
            | some a =>
              match rest with
              | c :: after =>
                if tokIs c ")" then
                  parseSuffixes ctx (some (DAbs_abs_declarator a)) after
                else failType ctx "unbalanced parenthesised declarator"
              | [] => failType ctx "unbalanced parenthesised declarator"
          else do
            let (ptl, after) ← parseParams ctx rest
            parseSuffixes ctx (some (DAbs_function none ptl)) after
        | [] => failType ctx "unbalanced parameter list"
      else if tokIs t "[" then do
        let (arr, after) ← parseArrayDecl ctx rest
        parseSuffixes ctx (some (DAbs_array none arr)) after
      else pure (none, t :: rest)
    | [] => pure (none, [])

  private partial def parseAbsDecl (ctx : TypeCtx) :
      List Tok → Except ImportError (Option abstract_declarator × List Tok)
    | toks => do
      let (ptr, rest) ← parsePointers ctx toks
      let (direct, rest) ← parseDirect ctx rest
      match ptr, direct with
      | some p, some d => pure (some (AbsDecl_direct (some p) d), rest)
      | some p, none => pure (some (AbsDecl_pointer p), rest)
      | none, some d => pure (some (AbsDecl_direct none d), rest)
      | none, none => pure (none, rest)

  private partial def parseSuffixes (ctx : TypeCtx)
      (current : Option direct_abstract_declarator) :
      List Tok → Except ImportError (Option direct_abstract_declarator × List Tok)
    | t :: rest =>
      if tokIs t "[" then do
        let (arr, after) ← parseArrayDecl ctx rest
        parseSuffixes ctx (some (DAbs_array current arr)) after
      else if tokIs t "(" then do
        let (ptl, after) ← parseParams ctx rest
        parseSuffixes ctx (some (DAbs_function current ptl)) after
      else pure (current, t :: rest)
    | [] => pure (current, [])

  /-- `[N]` or `[]`; the opening bracket has already been consumed. -/
  private partial def parseArrayDecl (ctx : TypeCtx) :
      List Tok → Except ImportError (array_declarator × List Tok)
    | t :: rest =>
      if tokIs t "]" then
        pure (ADecl (locOf none) (Attrs []) [] false none, rest)
      else if t.kind = .number then
        match rest with
        | c :: after =>
          if tokIs c "]" then
            let size := ADeclSize_expression
              (CabsExpression (locOf none)
                (CabsEconst (CabsInteger_const (t.text, none))))
            pure (ADecl (locOf none) (Attrs []) [] false (some size), after)
          else failType ctx "array bound is not a closed bracket"
        | [] => failType ctx "unbalanced array declarator"
      else failType ctx "array bound outside the printed grammar"
    | [] => failType ctx "unbalanced array declarator"

  /-- A parenthesised parameter list; the opening parenthesis has already been
  consumed. A `(void)` list keeps its lone `void` parameter, as the hand
  parser's `parseFunctionDecl` does, so the two front ends emit the same Cabs
  for a `void f(void)` declaration. -/
  private partial def parseParams (ctx : TypeCtx) :
      List Tok → Except ImportError (parameter_type_list × List Tok)
    | t :: rest =>
      if tokIs t ")" then pure (Params [] false (Attrs []), rest)
      else do
        let (ps, variadic, after) ← parseParamList ctx (t :: rest)
        match after with
        | c :: after =>
          if tokIs c ")" then
            pure (Params ps variadic (Attrs []), after)
          else failType ctx "parameter list is not closed"
        | [] => failType ctx "unbalanced parameter list"
    | [] => failType ctx "unbalanced parameter list"

  private partial def parseParamList (ctx : TypeCtx) :
      List Tok → Except ImportError (List parameter_declaration × Bool × List Tok)
    | toks => do
      let (tn, rest) ← parseTypeName ctx toks
      let ps := [parameterOf tn]
      match rest with
      | c :: after =>
        if tokIs c "," then
          match after with
          | d :: after2 =>
            if tokIs d "..." then pure (ps, true, after2)
            else do
              let (more, variadic, after3) ← parseParamList ctx (d :: after2)
              pure (ps ++ more, variadic, after3)
          | [] => failType ctx "parameter list ends after a comma"
        else pure (ps, false, rest)
      | [] => pure (ps, false, [])

  /-- A lone `void` parameter list: the `(void)` prototype's only entry. -/
  private partial def isVoidOnly (ps : List parameter_declaration) : Bool :=
    match ps with
    | [PDeclaration_abs_decl _ specs none] =>
      match specs.type_specifiers with
      | [TSpec _ TSpec_void] => specs.type_qualifiers.isEmpty
      | _ => false
    | _ => false

/- ### The printed-expression operand grammar -/

  private partial def parseExprTokens (ctx : TypeCtx) (toks : List Tok) :
      Except ImportError (cabs_expression × List Tok) := do
    let (e, rest) ← parseAssign ctx toks
    commaTail ctx e rest

  private partial def commaTail (ctx : TypeCtx) (left : cabs_expression) :
      List Tok → Except ImportError (cabs_expression × List Tok)
    | t :: rest =>
      if tokIs t "," then do
        let (right, rest) ← parseAssign ctx rest
        commaTail ctx (CabsExpression (locOf none) (CabsEcomma left right)) rest
      else pure (left, t :: rest)
    | [] => pure (left, [])

  private partial def parseAssign (ctx : TypeCtx) (toks : List Tok) :
      Except ImportError (cabs_expression × List Tok) := do
    let (c, rest) ← parseCond ctx toks
    match rest with
    | t :: after =>
      match assignOpOf t.text with
      | some op => do
        let (rhs, rest) ← parseAssign ctx after
        pure (CabsExpression (locOf none) (CabsEassign op c rhs), rest)
      | none => pure (c, rest)
    | [] => pure (c, [])

  private partial def parseCond (ctx : TypeCtx) (toks : List Tok) :
      Except ImportError (cabs_expression × List Tok) := do
    let (c, rest) ← parseBin ctx 1 toks
    match rest with
    | t :: after =>
      if tokIs t "?" then do
        let (thenE, rest) ← parseExprTokens ctx after
        match rest with
        | c2 :: after2 =>
          if tokIs c2 ":" then do
            let (elseE, rest) ← parseCond ctx after2
            pure (CabsExpression (locOf none) (CabsEcond c thenE elseE), rest)
          else failType ctx "conditional expression without ':'"
        | [] => failType ctx "conditional expression without ':'"
      else pure (c, rest)
    | [] => pure (c, [])

  private partial def parseBin (ctx : TypeCtx) (minPrec : Nat) (toks : List Tok) :
      Except ImportError (cabs_expression × List Tok) := do
    let (lhs, rest) ← parseUnary ctx toks
    binLoop ctx minPrec lhs rest

  private partial def binLoop (ctx : TypeCtx) (minPrec : Nat)
      (lhs : cabs_expression) :
      List Tok → Except ImportError (cabs_expression × List Tok)
    | t :: rest =>
      match binOpOf t.text with
      | some (prec, op) =>
        if prec < minPrec then pure (lhs, t :: rest)
        else do
          let (rhs, rest) ← parseUnary ctx rest
          let (rhs, rest) ← binLoop ctx (prec + 1) rhs rest
          binLoop ctx minPrec
            (CabsExpression (locOf none) (CabsEbinary op lhs rhs)) rest
      | none => pure (lhs, t :: rest)
    | [] => pure (lhs, [])

  private partial def binOpOf (s : String) : Option (Nat × cabs_binary_operator) :=
    match s with
    | "||" => some (1, CabsOr)
    | "&&" => some (2, CabsAnd)
    | "|" => some (3, CabsBor)
    | "^" => some (4, CabsBxor)
    | "&" => some (5, CabsBand)
    | "==" => some (6, CabsEq)
    | "!=" => some (6, CabsNe)
    | "<" => some (7, CabsLt)
    | ">" => some (7, CabsGt)
    | "<=" => some (7, CabsLe)
    | ">=" => some (7, CabsGe)
    | "<<" => some (8, CabsShl)
    | ">>" => some (8, CabsShr)
    | "+" => some (9, CabsAdd)
    | "-" => some (9, CabsSub)
    | "*" => some (10, CabsMul)
    | "/" => some (10, CabsDiv)
    | "%" => some (10, CabsMod)
    | _ => none

  private partial def assignOpOf (s : String) : Option cabs_assignment_operator :=
    match s with
    | "=" => some Assign
    | "*=" => some Assign_Mul
    | "/=" => some Assign_Div
    | "%=" => some Assign_Mod
    | "+=" => some Assign_Add
    | "-=" => some Assign_Sub
    | "<<=" => some Assign_Shl
    | ">>=" => some Assign_Shr
    | "&=" => some Assign_Band
    | "^=" => some Assign_Bxor
    | "|=" => some Assign_Bor
    | _ => none

  private partial def unaryFormOf (s : String) : Option UnaryForm :=
    match s with
    | "*" => some (.plain CabsIndirection)
    | "&" => some (.plain CabsAddress)
    | "+" => some (.plain CabsPlus)
    | "-" => some (.plain CabsMinus)
    | "!" => some (.plain CabsNot)
    | "~" => some (.plain CabsBnot)
    | "++" => some (.pre true)
    | "--" => some (.pre false)
    | _ => none

  private partial def parseUnary (ctx : TypeCtx) :
      List Tok → Except ImportError (cabs_expression × List Tok)
    | t :: rest =>
      if t.kind = .punct then
        match unaryFormOf t.text with
        | some (.plain op) => do
          let (e, rest) ← parseUnary ctx rest
          pure (CabsExpression (locOf none) (CabsEunary op e), rest)
        | some (.pre inc) => do
          let (e, rest) ← parseUnary ctx rest
          let e' := if inc then CabsEpreincr e else CabsEpredecr e
          pure (CabsExpression (locOf none) e', rest)
        | none =>
          if tokIs t "(" then
            if startsType ctx rest then castOrCompound ctx rest
            else parsePostfix ctx (t :: rest)
          else parsePostfix ctx (t :: rest)
      else parsePostfix ctx (t :: rest)
    | [] => failType ctx "expression ends before an operand"

  private partial def startsType (ctx : TypeCtx) (toks : List Tok) : Bool :=
    match toks with
    | t :: _ =>
      t.kind == .ident &&
        (isTypeKeyword t.text || (ctx.env.lookup t.text).isSome)
    | [] => false

  private partial def castOrCompound (ctx : TypeCtx) :
      List Tok → Except ImportError (cabs_expression × List Tok)
    | toks => do
      let (tn, rest) ← parseTypeName ctx toks
      match rest with
      | c :: after =>
        if tokIs c ")" then
          match after with
          | b :: _ =>
            if tokIs b "{" then do
              let (entries, rest) ← parseCompoundEntries ctx after.tail
              pure (CabsExpression (locOf none) (CabsEcompound tn entries), rest)
            else do
              let (e, rest) ← parseUnary ctx after
              pure (CabsExpression (locOf none) (CabsEcast tn e), rest)
          | [] => failType ctx "cast without an operand"
        else failType ctx "cast type is not closed"
      | [] => failType ctx "cast type is not closed"

  /-- The entries of a compound literal or initializer list; the opening brace
  has already been consumed. -/
  private partial def parseCompoundEntries (ctx : TypeCtx) :
      List Tok →
        Except ImportError (List (Option (List designator) × initializer_) × List Tok)
    | t :: rest =>
      if tokIs t "}" then pure ([], rest)
      else if tokIs t "{" then do
        let (entries, rest) ← parseCompoundEntries ctx rest
        let (more, rest) ← commaEntries ctx rest
        pure ((none, Init_list (locOf none) entries) :: more, rest)
      else do
        let (e, rest) ← parseAssign ctx (t :: rest)
        let (more, rest) ← commaEntries ctx rest
        pure ((none, Init_expr e) :: more, rest)
    | [] => failType ctx "unbalanced initializer list"

  private partial def commaEntries (ctx : TypeCtx) :
      List Tok →
        Except ImportError (List (Option (List designator) × initializer_) × List Tok)
    | t :: rest =>
      if tokIs t "," then
        match rest with
        | c :: after =>
          if tokIs c "}" then pure ([], after)
          else if tokIs c "{" then do
            let (entries, rest) ← parseCompoundEntries ctx after
            let (more, rest) ← commaEntries ctx rest
            pure ((none, Init_list (locOf none) entries) :: more, rest)
          else do
            let (e, rest) ← parseAssign ctx (c :: after)
            let (more, rest) ← commaEntries ctx rest
            pure ((none, Init_expr e) :: more, rest)
        | [] => failType ctx "unbalanced initializer list"
      else if tokIs t "}" then pure ([], rest)
      else failType ctx "initializer list is not closed"
    | [] => failType ctx "unbalanced initializer list"

  private partial def parsePostfix (ctx : TypeCtx) :
      List Tok → Except ImportError (cabs_expression × List Tok)
    | toks => do
      let (p, rest) ← parsePrimary ctx toks
      postfixTail ctx p rest

  private partial def postfixTail (ctx : TypeCtx) (e : cabs_expression) :
      List Tok → Except ImportError (cabs_expression × List Tok)
    | t :: rest =>
      if tokIs t "[" then do
        let (idx, rest) ← parseExprTokens ctx rest
        match rest with
        | c :: after =>
          if tokIs c "]" then
            postfixTail ctx (CabsExpression (locOf none) (CabsEsubscript e idx)) after
          else failType ctx "subscript is not closed"
        | [] => failType ctx "subscript is not closed"
      else if tokIs t "(" then do
        let (args, after) ← parseArgList ctx rest
        postfixTail ctx (CabsExpression (locOf none) (CabsEcall e args (Attrs []))) after
      else if tokIs t "." then
        match rest with
        | c :: after =>
          if c.kind = .ident then
            postfixTail ctx
              (CabsExpression (locOf none) (CabsEmemberof e (identAt none c.text))) after
          else failType ctx "member access without a name"
        | [] => failType ctx "member access without a name"
      else if tokIs t "->" then
        match rest with
        | c :: after =>
          if c.kind = .ident then
            postfixTail ctx
              (CabsExpression (locOf none) (CabsEmemberofptr e (identAt none c.text))) after
          else failType ctx "member access without a name"
        | [] => failType ctx "member access without a name"
      else if tokIs t "++" then
        postfixTail ctx (CabsExpression (locOf none) (CabsEpostincr e)) rest
      else if tokIs t "--" then
        postfixTail ctx (CabsExpression (locOf none) (CabsEpostdecr e)) rest
      else pure (e, t :: rest)
    | [] => pure (e, [])

  private partial def parseArgList (ctx : TypeCtx) :
      List Tok → Except ImportError (List cabs_expression × List Tok)
    | t :: rest =>
      if tokIs t ")" then pure ([], rest)
      else do
        let (first, rest) ← parseAssign ctx (t :: rest)
        argTail ctx [first] rest
    | [] => failType ctx "unbalanced argument list"

  private partial def argTail (ctx : TypeCtx) (acc : List cabs_expression) :
      List Tok → Except ImportError (List cabs_expression × List Tok)
    | t :: rest =>
      if tokIs t "," then do
        let (e, rest) ← parseAssign ctx rest
        argTail ctx (acc ++ [e]) rest
      else if tokIs t ")" then pure (acc, rest)
      else failType ctx "argument list is not closed"
    | [] => failType ctx "unbalanced argument list"

  private partial def parsePrimary (ctx : TypeCtx) :
      List Tok → Except ImportError (cabs_expression × List Tok)
    | t :: rest =>
      match t.kind with
      | .number =>
        pure (CabsExpression (locOf none)
          (CabsEconst (CabsInteger_const (numberBody t.text, numberSuffix t.text))), rest)
      | .charLit =>
        pure (CabsExpression (locOf none)
          (CabsEconst (CabsCharacter_const (none, characterBody t.text))), rest)
      | .stringLit =>
        pure (CabsExpression (locOf none) (CabsEstring (stringLiteral none t.text)), rest)
      | .ident =>
        if t.text = "_Generic" then
          match rest with
          | p :: after =>
            if tokIs p "(" then parseGeneric ctx after
            else failType ctx "_Generic without a parenthesised selection"
          | [] => failType ctx "_Generic without a parenthesised selection"
        else if isUnmappedOperandKeyword t.text then
          failType ctx s!"'{t.text}' is not in the printed-expression grammar"
        else pure (CabsExpression (locOf none) (CabsEident (identAt none t.text)), rest)
      | .punct =>
        if tokIs t "(" then do
          let (e, rest) ← parseExprTokens ctx rest
          match rest with
          | c :: after =>
            if tokIs c ")" then pure (e, after)
            else failType ctx "parenthesised expression is not closed"
          | [] => failType ctx "unbalanced parenthesised expression"
        else failType ctx "token does not start an expression"
    | [] => failType ctx "expression ends before an operand"

  /-- `_Generic (<expr>, <type>: <expr>, …, default: <expr>)`; the opening
  parenthesis has already been consumed. -/
  private partial def parseGeneric (ctx : TypeCtx) :
      List Tok → Except ImportError (cabs_expression × List Tok)
    | toks => do
      let (control, rest) ← parseAssign ctx toks
      match rest with
      | c :: after =>
        if !tokIs c "," then failType ctx "_Generic without an association"
        else do
          let (assocs, rest) ← parseAssociations ctx [] after
          pure (CabsExpression (locOf none) (CabsEgeneric control assocs), rest)
      | [] => failType ctx "unbalanced _Generic selection"

  private partial def parseAssociations (ctx : TypeCtx)
      (acc : List cabs_generic_association) :
      List Tok → Except ImportError (List cabs_generic_association × List Tok)
    | t :: rest =>
      if tokIs t ")" then pure (acc, rest)
      else if t.kind == .ident && t.text == "default" then
        match rest with
        | c :: after =>
          if tokIs c ":" then do
            let (e, rest) ← parseAssign ctx after
            continueAssociations ctx (acc ++ [GA_default e]) rest
          else failType ctx "'default' without a type association"
        | [] => failType ctx "unbalanced _Generic selection"
      else do
        let (tn, rest) ← parseTypeName ctx (t :: rest)
        match rest with
        | c :: after =>
          if tokIs c ":" then do
            let (e, rest) ← parseAssign ctx after
            continueAssociations ctx (acc ++ [GA_type tn e]) rest
          else failType ctx "association without ':'"
        | [] => failType ctx "unbalanced _Generic selection"
    | [] => failType ctx "unbalanced _Generic selection"

  private partial def continueAssociations (ctx : TypeCtx)
      (acc : List cabs_generic_association) :
      List Tok → Except ImportError (List cabs_generic_association × List Tok)
    | t :: rest =>
      if tokIs t ")" then pure (acc, rest)
      else if tokIs t "," then parseAssociations ctx acc rest
      else failType ctx "_Generic association is not closed"
    | [] => failType ctx "unbalanced _Generic selection"

end

/-- Parse a printed type spelling, expanding a system typedef by the canonical
part Clang printed when there is one and keeping a project typedef's name.
When the canonical spelling is outside the printed-type grammar but the source's
own spelling is not, the written spelling is used: it is what the source says,
and the typedef expansion's own fallback keeps a written name as `TSpec_name`
where the resolved spelling cannot be read. -/
def parseTypeStringWith (env : TypeEnv) (sugar : String) (canonical : Option String) :
    Except ImportError type_name :=
  let s := trimStr sugar
  if isIdentText s && (env.lookup s).any (fun e => e.project) then
    .ok (Type_name (Attrs [])
      [TSpec (locOf none) (TSpec_name (identAt none s))] [] [] none)
  else
    let spelling := canonical.getD s
    let ctx : TypeCtx := { env := env, source := spelling }
    match parseTypeName ctx (lexTokens spelling) with
    | .ok (tn, []) => .ok tn
    | .ok (_, _ :: _) => .error (errUnresolved ctx.source
        "trailing tokens after the type spelling" unknownPos)
    | .error e =>
      if spelling == s then .error e
      else
        let written : TypeCtx := { env := env, source := s }
        match parseTypeName written (lexTokens s) with
        | .ok (tn, []) => .ok tn
        | _ => .error e

/-- Parse one self-contained printed type spelling (no canonical part). -/
def parseTypeString (s : String) : Except ImportError type_name :=
  parseTypeStringWith {} s none

/-- Parse a printed expression spelling: the operand text Clang prints inside a
`typeof (` … `)` with no canonical part. -/
def parsePrintedExprIn (env : TypeEnv) (s : String) :
    Except ImportError cabs_expression :=
  let text := trimStr s
  let ctx : TypeCtx := { env := env, source := text }
  match parseExprTokens ctx (lexTokens text) with
  | .ok (e, []) => .ok e
  | .ok (_, _ :: _) => .error (errUnresolved ctx.source
      "trailing tokens after the expression spelling" unknownPos)
  | .error e => .error e

/-- The environment-free form of `parsePrintedExprIn`. -/
def parsePrintedExpr (s : String) : Except ImportError cabs_expression :=
  parsePrintedExprIn {} s

/-! ## The layout dump -/

/-- One member of a record the layout dump printed: its name and, for a
bitfield, the width `last - first + 1` of its bit range. -/
structure LayoutMember where
  name : String
  width : Option Nat
  deriving Repr, BEq

/-- One record block of the layout dump: the tag and its members in
declaration order. -/
structure LayoutRecord where
  tag : String
  members : List LayoutMember
  deriving Repr, BEq

private def splitBar (line : String) : Option (String × String) :=
  match line.splitOn "|" with
  | [left, right] => some (left, right)
  | _ => none

/-- Parse `<offset>` or `<offset>:<first>-<last>`; the second form is a
bitfield's bit range and its width is `last - first + 1`. -/
private def layoutWidth (offset : String) : Option (Option Nat) :=
  let offset := trimStr offset
  match offset.splitOn ":" with
  | [_, range] =>
    match range.splitOn "-" with
    | [first, last] =>
      match natOf (trimStr first), natOf (trimStr last) with
      | some a, some b => some (some (if b + 1 ≥ a then b + 1 - a else 0))
      | _, _ => none
    | _ => none
  | _ =>
    match natOf offset with
    | some _ => some none
    | none => none

private structure LayoutState where
  blocks : List LayoutRecord := []
  tag : Option String := none
  members : List LayoutMember := []

private def finishLayout (st : LayoutState) : LayoutState :=
  match st.tag with
  | some tag =>
    { blocks := st.blocks ++ [{ tag := tag, members := st.members.reverse }]
      tag := none
      members := [] }
  | none => { blocks := st.blocks, tag := none, members := [] }

private def layoutStep (st : LayoutState) (line : String) :
    Except ImportError LayoutState :=
  let line := trimStr line
  if line.isEmpty then pure (finishLayout st)
  else if line.startsWith "***" then pure (finishLayout st)
  else
    match splitBar line with
    | none => pure (finishLayout st)
    | some (offset, right) =>
      let right := trimStr right
      if right.startsWith "[" then pure (finishLayout st)
      else if (right.startsWith "struct " || right.startsWith "union " ||
          right.startsWith "class ") && st.tag.isNone then
        let words := (right.splitOn " ").filter (fun w => !w.isEmpty)
        match words.reverse with
        | tag :: _ => pure { (finishLayout st) with tag := some tag }
        | [] => pure (finishLayout st)
      else
        match layoutWidth offset with
        | none => .error (errMalformed "layout"
            s!"unreadable layout offset '{offset}'" unknownPos)
        | some width =>
          let words := (right.splitOn " ").filter (fun w => !w.isEmpty)
          match words.reverse with
          | name :: _ =>
            pure { st with members := { name := name, width := width } :: st.members }
          | [] => .error (errMalformed "layout"
              s!"layout member without a name: '{right}'" unknownPos)

/-- Parse a `-fdump-record-layouts-complete` dump into its record blocks. A
block is the `*** Dumping AST Record Layout` marker, the `struct <tag>` header,
its member lines and the `[sizeof=…]` trailer. -/
def parseLayoutDump (text : String) : Except ImportError (List LayoutRecord) :=
  let rec go (st : LayoutState) : List String → Except ImportError LayoutState
    | [] => pure (finishLayout st)
    | line :: rest =>
      match layoutStep st line with
      | .error e => .error e
      | .ok st => go st rest
  match go {} (text.splitOn "\n") with
  | .error e => .error e
  | .ok st => .ok st.blocks

private def findLayout (layouts : List LayoutRecord) (tag : String) :
    Option LayoutRecord :=
  layouts.find? (fun r => r.tag == tag)

/-! ## Node helpers -/

private def isTypeNodeKind (k : String) : Bool :=
  k.endsWith "Type" || k == "Record" || k == "Enum" || k == "Typedef"

private def isAttrKind (k : String) : Bool := k.endsWith "Attr"

private def expressionChildren (n : Node) : List Node :=
  n.children.filter (fun c => !isTypeNodeKind c.kind && !isAttrKind c.kind)

private partial def collectNodes : List Node → List Node
  | [] => []
  | n :: rest => n :: (collectNodes n.children ++ collectNodes rest)

private def dropTrailingSlashes (root : String) : String :=
  String.ofList (root.toList.reverse.dropWhile (fun c => code c = 47)).reverse

private def isUnderRoot (root file : String) : Bool :=
  let root := dropTrailingSlashes root
  if root.isEmpty then false
  else file == root || file.startsWith (root ++ "/")

private def isProjectPos (roots : Roots) (p : Pos) : Bool :=
  isUnderRoot roots.source p.file || isUnderRoot roots.build p.file

/-- The dump's typedef environment, read from every `TypedefDecl` node before
the project filter drops the system declarations. -/
private def typedefEnvOf (roots : Roots) (nodes : List Node) : TypeEnv :=
  { entries := (nodes.filter (fun n => n.kind == "TypedefDecl")).filterMap (fun n => do
      let name ← lineName (lineScan n.text)
      let (sugar, canonical) ← (lineScan n.text).groups.head?
      pure
        { name := name
          sugar := sugar
          canonical := canonical
          project := n.loc.any (fun p => isProjectPos roots p) }) }

private def nodePos (n : Node) : Pos := n.loc.getD unknownPos

private def nodeType (n : Node) : Option (String × Option String) :=
  (lineScan n.text).groups.head?

private def nodeName (n : Node) : Option String := lineName (lineScan n.text)

private def parseNodeType (env : TypeEnv) (n : Node) :
    Except ImportError type_name :=
  match nodeType n with
  | none => .error (errMalformed n.kind "no printed type on the line" (nodePos n))
  | some (sugar, canonical) =>
    match parseTypeStringWith env sugar canonical with
    | .ok tn => .ok tn
    | .error e =>
      .error { e with position :=
        if e.position == unknownPos then nodePos n else e.position }

private def storageOfNode (n : Node) : List storage_class_specifier :=
  let words := (lineScan n.text).tailWords
  if words.any (fun w => w == "static") then [SC_static]
  else if words.any (fun w => w == "extern") then [SC_extern]
  else []

private def funcSpecsOfNode (n : Node) : List function_specifier :=
  if (lineScan n.text).tailWords.any (fun w => w == "inline") then [FS_inline] else []

/-- The integer suffix a printed type spelling calls for in an integer
constant. -/
private def integerSuffixOfPrinted (sugar : String) : Option cabs_integer_suffix :=
  match trimStr sugar with
  | "unsigned long" | "long unsigned" => some CabsSuffix_UL
  | "unsigned long long" | "long long unsigned" => some CabsSuffix_ULL
  | "long long" => some CabsSuffix_LL
  | "long" => some CabsSuffix_L
  | "unsigned int" | "unsigned" => some CabsSuffix_U
  | _ => none

private def integerLiteral (n : Node) : cabs_constant :=
  let scan := lineScan n.text
  let text := scan.tailWords.find? isAllDigits |>.getD "0"
  let suffix := match scan.groups with
    | (sugar, _) :: _ => integerSuffixOfPrinted sugar
    | [] => none
  CabsInteger_const (text, suffix)

private def constantExpr (p : Option Pos) (c : cabs_constant) : cabs_expression :=
  CabsExpression (locOf p) (CabsEconst c)

/-! ## Declaration mapping -/

private structure DeclCtx where
  env : TypeEnv
  layouts : List LayoutRecord

private def soleExprChild (n : Node) : Except ImportError Node :=
  match expressionChildren n with
  | [c] => pure c
  | cs => .error (errUnsupported n.kind
      s!"expected one expression child, found {cs.length}" (nodePos n))

private def requireName (n : Node) : Except ImportError String :=
  match nodeName n with
  | some name => pure name
  | none => .error (errMalformed n.kind "no declared name on the line" (nodePos n))

private def unaryOperatorOf (s : String) : Option cabs_unary_operator :=
  match s with
  | "*" => some CabsIndirection
  | "&" => some CabsAddress
  | "+" => some CabsPlus
  | "-" => some CabsMinus
  | "!" => some CabsNot
  | "~" => some CabsBnot
  | _ => none

private def binOpNodeOf (s : String) : Option cabs_binary_operator :=
  match s with
  | "||" => some CabsOr
  | "&&" => some CabsAnd
  | "|" => some CabsBor
  | "^" => some CabsBxor
  | "&" => some CabsBand
  | "==" => some CabsEq
  | "!=" => some CabsNe
  | "<" => some CabsLt
  | ">" => some CabsGt
  | "<=" => some CabsLe
  | ">=" => some CabsGe
  | "<<" => some CabsShl
  | ">>" => some CabsShr
  | "+" => some CabsAdd
  | "-" => some CabsSub
  | "*" => some CabsMul
  | "/" => some CabsDiv
  | "%" => some CabsMod
  | _ => none

private def assignmentOpOf (s : String) : Option cabs_assignment_operator :=
  match s with
  | "=" => some Assign
  | "*=" => some Assign_Mul
  | "/=" => some Assign_Div
  | "%=" => some Assign_Mod
  | "+=" => some Assign_Add
  | "-=" => some Assign_Sub
  | "<<=" => some Assign_Shl
  | ">>=" => some Assign_Shr
  | "&=" => some Assign_Band
  | "^=" => some Assign_Bxor
  | "|=" => some Assign_Bor
  | _ => none

/-- A member access's direction and name from the printed payload: `.name` is a
direct access and `->name` an indirect one. The `bitfield` tag is not part of
the syntax and is not read. -/
private def memberAccessOf (n : Node) : Option (Bool × String) :=
  (lineScan n.text).tailWords.findSome? (fun w =>
    if w.startsWith "->" then some (true, (w.drop 2).toString)
    else if w.startsWith "." then some (false, (w.drop 1).toString)
    else none)

/-- `N` in the printed array type `... [N]`. -/
private partial def arrayBoundOfPrinted (cs : List Char) : Option Nat :=
  match cs with
  | '[' :: rest =>
    let digits := rest.takeWhile isDigit
    if digits.isEmpty then arrayBoundOfPrinted rest
    else
      match rest.drop digits.length with
      | ']' :: _ => natOf (String.ofList digits)
      | _ => arrayBoundOfPrinted rest
  | _ :: rest => arrayBoundOfPrinted rest
  | [] => none

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (code c - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (code c - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (code c - 55)
  else none

private def hexValue (s : String) : Option Nat :=
  s.toList.foldl (fun acc c =>
    match acc, hexDigit c with
    | some v, some d => some (v * 16 + d)
    | _, _ => none) (some 0)

private def utf8Length (cp : Nat) : Nat :=
  if cp < 0x80 then 1 else if cp < 0x800 then 2 else if cp < 0x10000 then 3 else 4

/-- The number of bytes a printed literal's decoded text occupies, one element
per source character or escape sequence as `splitBody` preserves them. A
universal character name is counted at its UTF-8 width; `\x` is one byte. -/
private def decodedBytesOf (parts : List String) : Nat :=
  parts.foldl (fun acc e =>
    acc + match e.toList with
    | '\\' :: 'x' :: _ => 1
    | '\\' :: 'u' :: rest => utf8Length ((hexValue (String.ofList (rest.take 4))).getD 0)
    | '\\' :: 'U' :: rest => utf8Length ((hexValue (String.ofList (rest.take 8))).getD 0)
    | '\\' :: _ :: _ => 1
    | c :: _ => utf8Length (code c)
    | [] => 0) 0

/-- Check a literal's decoded bytes plus its terminating NUL against the array
bound its printed type carries. The bound is the type of the whole initialized
array, so a literal that fills a declared `char[1024]` must fit inside it; a
literal that does not fit is a decoding error (or an invalid program Clang
would have rejected) and is refused. A missing bound is a malformed dump rather
than a guess. -/
private def checkLiteralBound (kind construct : String) (p : Option Pos)
    (sugar text : String) : Except ImportError Unit :=
  match arrayBoundOfPrinted sugar.toList with
  | none => .error (errMalformed construct
      s!"{kind} has no printed array bound: '{sugar}'" (p.getD unknownPos))
  | some n =>
    let bytes := decodedBytesOf (splitBody text.toList)
    if bytes + 1 ≤ n then pure ()
    else .error (errMalformed construct
      s!"{kind} prints {bytes} decoded bytes but its array bound is {n}; the literal does not fit"
      (p.getD unknownPos))

private def isTreePrefixChar (c : Char) : Bool :=
  code c = 124 || code c = 96 || code c = 45 || code c = 32

private def prefixDepthOfLine (line : String) : Nat :=
  (line.toList.takeWhile isTreePrefixChar).length / 2

private def bodyOfLine (line : String) : String :=
  String.ofList (line.toList.dropWhile isTreePrefixChar)

/-- A `<<<NULL>>>` placeholder at the child depth `d`: Clang prints one for an
omitted for-clause or condition-variable slot. -/
private def isNullSlotAt (d : Nat) (line : String) : Bool :=
  prefixDepthOfLine line == d && (bodyOfLine line).startsWith "<<<NULL>>>"

/-- The last node in document order within a subtree. A continuation line that
follows the whole subtree is stored on this node. -/
private partial def lastRawNode (n : Node) : Node :=
  match n.children.reverse.head? with
  | some k => lastRawNode k
  | none => n

private def nullSlotsAfter (d : Nat) (n : Node) : Nat :=
  ((lastRawNode n).continuations.filter (isNullSlotAt d)).length

/-- The five for-clause slots in printed order, with an omitted slot as `none`:
initializer, condition variable, condition, increment and body. -/
private def forSlots (n : Node) : List (Option Node) :=
  let d := n.depth + 1
  let leading := (n.continuations.filter (isNullSlotAt d)).length
  let rec go (acc : List (Option Node)) : List Node → List (Option Node)
    | [] => acc
    | k :: rest =>
      let nulls := nullSlotsAfter d k
      go (acc ++ [some k] ++ List.replicate nulls none) rest
  List.replicate leading none ++ go [] (expressionChildren n)

private def statementOf (p : Option Pos) (s : cabs_statement_) : cabs_statement :=
  CabsStatement (locOf p) (Attrs []) s

/-- A branch that a single Clang node maps to several Cabs statements keeps its
shape as a block; a one-statement result is the statement itself. -/
private def asStatement (p : Option Pos) (ss : List cabs_statement) : cabs_statement :=
  match ss with
  | [s] => s
  | _ => statementOf p (CabsSblock ss)

mutual

/-- Map one node kind to a Cabs expression. A wrapper that carries no Cabs form
is dropped and its operand mapped; a kind with no Cabs form is refused. -/
  private partial def mapExpr (ctx : DeclCtx) (n : Node) :
      Except ImportError cabs_expression :=
    match n.kind with
    | "ImplicitCastExpr" | "ParenExpr" | "ConstantExpr" => do
      let c ← soleExprChild n
      mapExpr ctx c
    | "IntegerLiteral" =>
      .ok (CabsExpression (locOf n.loc) (CabsEconst (integerLiteral n)))
    | "CharacterLiteral" =>
      match (lineScan n.text).tailWords.find? isAllDigits >>= natOf with
      | some value =>
        match characterBodyOfValue value with
        | some body =>
          .ok (CabsExpression (locOf n.loc)
            (CabsEconst (CabsCharacter_const (none, body))))
        | none => .error (errMalformed n.kind "multi-character character constant"
            (nodePos n))
      | none => .error (errMalformed n.kind "character constant without a value"
          (nodePos n))
    | "StringLiteral" =>
      match (lineScan n.text).groups.head?, stringLiteralsOf n.text with
      | some (sugar, _), text :: _ => do
        checkLiteralBound "string literal" "StringLiteral" n.loc sugar text
        .ok (CabsExpression (locOf n.loc) (CabsEstring (stringLiteral n.loc text)))
      | some _, [] => .error (errMalformed n.kind
          "string literal without a value" (nodePos n))
      | none, _ => .error (errMalformed n.kind
          "string literal without a printed type" (nodePos n))
    | "CXXBoolLiteralExpr" =>
      match (lineScan n.text).tailWords.find? (fun w => w == "true" || w == "false") with
      | some "true" => .ok (constantExpr n.loc (CabsInteger_const ("1", none)))
      | some _ => .ok (constantExpr n.loc (CabsInteger_const ("0", none)))
      | none => .error (errMalformed n.kind "boolean literal without a value" (nodePos n))
    | "PredefinedExpr" =>
      match n.children.find? (fun c => c.kind == "StringLiteral") with
      | some child =>
        match (lineScan n.text).groups.head?, stringLiteralsOf child.text with
        | some (sugar, _), text :: _ => do
          checkLiteralBound "predefined string" "PredefinedExpr" n.loc sugar text
          .ok (CabsExpression (locOf n.loc) (CabsEstring (stringLiteral child.loc text)))
        | some _, [] => .error (errMalformed n.kind
            "the predefined string has no StringLiteral value" (nodePos n))
        | none, _ => .error (errMalformed n.kind
            "the predefined string has no printed type" (nodePos n))
      | none => .error (errMalformed n.kind
          "a PredefinedExpr without its StringLiteral child has no printed value"
          (nodePos n))
    | "DeclRefExpr" =>
      match declRefNameOfLine n.text with
      | some name =>
        .ok (CabsExpression (locOf n.loc) (CabsEident (identAt n.loc name)))
      | none => .error (errMalformed n.kind "reference without a name" (nodePos n))
    | "UnaryOperator" =>
      let scan := lineScan n.text
      let op := match scan.groups with
        | _ :: (op, _) :: _ => op
        | _ => ""
      let isPrefix := scan.tailWords.any (fun w => w == "prefix")
      match expressionChildren n with
      | [child] => do
        -- `__extension__` marks an expression whose extension diagnostics GCC
        -- suppressed; it is a wrapper, not an operator the syntax carries.
        if op == "__extension__" then mapExpr ctx child
        else
          let operand ← mapExpr ctx child
          let l := locOf n.loc
          match op with
          | "++" => .ok (CabsExpression l
              (if isPrefix then CabsEpreincr operand else CabsEpostincr operand))
          | "--" => .ok (CabsExpression l
              (if isPrefix then CabsEpredecr operand else CabsEpostdecr operand))
          | _ =>
            match unaryOperatorOf op with
            | some u => .ok (CabsExpression l (CabsEunary u operand))
            | none => .error (errUnsupported n.kind
                s!"unary operator '{op}' has no Cabs form" (nodePos n))
      | ks => .error (errMalformed n.kind
          s!"expected one operand, found {ks.length}" (nodePos n))
    | "BinaryOperator" =>
      let scan := lineScan n.text
      let op := match scan.groups with
        | _ :: (op, _) :: _ => op
        | _ => ""
      match expressionChildren n with
      | [lhsN, rhsN] => do
        let lhs ← mapExpr ctx lhsN
        let rhs ← mapExpr ctx rhsN
        let l := locOf n.loc
        match op with
        | "=" => .ok (CabsExpression l (CabsEassign Assign lhs rhs))
        | "," => .ok (CabsExpression l (CabsEcomma lhs rhs))
        | _ =>
          match binOpNodeOf op with
          | some b => .ok (CabsExpression l (CabsEbinary b lhs rhs))
          | none => .error (errUnsupported n.kind
              s!"binary operator '{op}' has no Cabs form" (nodePos n))
      | ks => .error (errMalformed n.kind
          s!"expected two operands, found {ks.length}" (nodePos n))
    | "CompoundAssignOperator" =>
      let op := match (lineScan n.text).groups with
        | _ :: (op, _) :: _ => op
        | _ => ""
      match expressionChildren n with
      | [lhsN, rhsN] => do
        let lhs ← mapExpr ctx lhsN
        let rhs ← mapExpr ctx rhsN
        match assignmentOpOf op with
        | some a => .ok (CabsExpression (locOf n.loc) (CabsEassign a lhs rhs))
        | none => .error (errUnsupported n.kind
            s!"compound assignment operator '{op}' has no Cabs form" (nodePos n))
      | ks => .error (errMalformed n.kind
          s!"expected two operands, found {ks.length}" (nodePos n))
    | "CallExpr" =>
      match expressionChildren n with
      | callee :: args => do
        let f ← mapExpr ctx callee
        let args' ← args.mapM (mapExpr ctx)
        .ok (CabsExpression (locOf n.loc) (CabsEcall f args' (some (Attrs []))))
      | [] => .error (errMalformed n.kind "a call without a callee" (nodePos n))
    | "MemberExpr" =>
      match expressionChildren n, memberAccessOf n with
      | [base], some (indirect, name) => do
        let b ← mapExpr ctx base
        let id := identAt n.loc name
        .ok (CabsExpression (locOf n.loc)
          (if indirect then CabsEmemberofptr b id else CabsEmemberof b id))
      | [_], none => .error (errMalformed n.kind
          "member access without a printed name" (nodePos n))
      | ks, _ => .error (errMalformed n.kind
          s!"expected one base operand, found {ks.length}" (nodePos n))
    | "ArraySubscriptExpr" =>
      match expressionChildren n with
      | [b, i] => do
        let be ← mapExpr ctx b
        let ie ← mapExpr ctx i
        .ok (CabsExpression (locOf n.loc) (CabsEsubscript be ie))
      | ks => .error (errMalformed n.kind
          s!"expected a base and an index, found {ks.length}" (nodePos n))
    | "ConditionalOperator" =>
      match expressionChildren n with
      | [c, t, e] => do
        let ce ← mapExpr ctx c
        let te ← mapExpr ctx t
        let ee ← mapExpr ctx e
        .ok (CabsExpression (locOf n.loc) (CabsEcond ce te ee))
      | ks => .error (errMalformed n.kind
          s!"expected three operands, found {ks.length}" (nodePos n))
    | "BinaryConditionalOperator" =>
      match expressionChildren n with
      | [control, o1, o2, fals] =>
        if o1.kind != "OpaqueValueExpr" || o2.kind != "OpaqueValueExpr" then
          .error (errMalformed n.kind
            "the two hidden operands of a GNU ?: are not OpaqueValueExpr nodes"
            (nodePos n))
        else do
          let ce ← mapExpr ctx control
          let fe ← mapExpr ctx fals
          .ok (CabsExpression (locOf n.loc) (CabsEcondGNU ce fe))
      | ks => .error (errMalformed n.kind
          s!"expected four operands, found {ks.length}" (nodePos n))
    | "CompoundLiteralExpr" => do
      let tn ← parseNodeType ctx.env n
      match expressionChildren n with
      | [child] =>
        if child.kind != "InitListExpr" then
          .error (errMalformed n.kind
            s!"a compound literal's entry list is a {child.kind}, not an InitListExpr"
            (nodePos child))
        else do
          let entries ← mapInitEntries ctx child
          .ok (CabsExpression (locOf n.loc) (CabsEcompound tn entries))
      | ks => .error (errMalformed n.kind
          s!"expected one initializer list, found {ks.length}" (nodePos n))
    | "StmtExpr" =>
      match expressionChildren n with
      | [body] =>
        if body.kind != "CompoundStmt" then
          .error (errMalformed n.kind
            s!"a statement expression's body is a {body.kind}, not a CompoundStmt"
            (nodePos body))
        else do
          let ss ← mapStatements ctx
            (body.children.filter (fun c => !isTypeNodeKind c.kind && !isAttrKind c.kind))
          .ok (CabsExpression (locOf n.loc) (CabsEgcc_statement ss))
      | ks => .error (errMalformed n.kind
          s!"expected one compound-statement body, found {ks.length}" (nodePos n))
    | "GenericSelectionExpr" =>
      let selected := n.children.filter (fun c =>
        (c.kind == "case" || c.kind == "default") &&
          (lineScan c.text).tailWords.any (fun w => w == "selected"))
      match selected with
      | [c] => do
        let e ← soleExprChild c
        let mapped ← mapExpr ctx e
        .ok (CabsExpression (locOf n.loc) mapped.2)
      | [] => .error (errMalformed n.kind
          "the generic selection marks no association as selected" (nodePos n))
      | _ => .error (errMalformed n.kind
          "the generic selection marks more than one association as selected"
          (nodePos n))
    | "UnaryExprOrTypeTraitExpr" =>
      let scan := lineScan n.text
      let isAlign := scan.tailWords.any (fun w =>
        w == "alignof" || w == "_Alignof" || w == "__alignof__")
      match expressionChildren n with
      | [] =>
        match scan.groups with
        | _ :: (operand, canonical) :: _ => do
          let tn ← match parseTypeStringWith ctx.env operand canonical with
            | .ok tn => pure tn
            | .error e => .error { e with position :=
                if e.position == unknownPos then nodePos n else e.position }
          if isAlign then
            .ok (CabsExpression (locOf n.loc) (CabsEalignof tn))
          else .ok (CabsExpression (locOf n.loc) (CabsEsizeof_type tn))
        | _ => .error (errMalformed n.kind
            "a type trait without an operand type" (nodePos n))
      | [c] =>
        if isAlign then
          .error (errUnsupported n.kind
            "alignof of an expression has no Cabs form" (nodePos n))
        else do
          let e ← mapExpr ctx c
          .ok (CabsExpression (locOf n.loc) (CabsEsizeof_expr e))
      | ks => .error (errMalformed n.kind
          s!"expected zero or one operand, found {ks.length}" (nodePos n))
    | "CStyleCastExpr" => do
      let tn ← parseNodeType ctx.env n
      let child ← soleExprChild n
      let e ← mapExpr ctx child
      .ok (CabsExpression (locOf n.loc) (CabsEcast tn e))
    | "VAArgExpr" => do
      let tn ← parseNodeType ctx.env n
      let child ← soleExprChild n
      let e ← mapExpr ctx child
      .ok (CabsExpression (locOf n.loc) (CabsEva_arg e tn))
    | "RecoveryExpr" =>
      .error (errUnsupported n.kind
        "recovered subexpressions are not a term; the refusal is the plan's explicit disposition"
        (nodePos n))
    | "AtomicExpr" =>
      .error (errUnsupported n.kind
        "an atomic-builtin operation has no Cabs form" (nodePos n))
    | kind =>
      .error (errUnsupported kind
        s!"node kind '{kind}' has no mapped Cabs expression" (nodePos n))

/-- Map the positional entries of an `InitListExpr`. Designators are absent from
the profile; a `DesignatedInitExpr` is outside the table and refused. -/
  private partial def mapInitEntries (ctx : DeclCtx) (n : Node) :
      Except ImportError (List (Option (List designator) × initializer_)) :=
    let rec go : List Node →
        Except ImportError (List (Option (List designator) × initializer_))
      | [] => pure []
      | k :: rest => do
        let init ← mapInitializer ctx k
        let more ← go rest
        pure ((none, init) :: more)
    go (expressionChildren n)

/-- Map a declaration's initializer. The wrapper kinds are the same as for an
expression; a list is positional. -/
  private partial def mapInitializer (ctx : DeclCtx) (n : Node) :
      Except ImportError initializer_ :=
    match n.kind with
    | "InitListExpr" => do
      let es ← mapInitEntries ctx n
      .ok (Init_list (locOf n.loc) es)
    | "ImplicitValueInitExpr" =>
      .ok (Init_expr (constantExpr n.loc (CabsInteger_const ("0", none))))
    | "ImplicitCastExpr" | "ParenExpr" | "ConstantExpr" => do
      let c ← soleExprChild n
      mapInitializer ctx c
    | _ => do
      let e ← mapExpr ctx n
      .ok (Init_expr e)

/-- One Cabs statement list per CompoundStmt child, in document order. -/
  private partial def mapStatements (ctx : DeclCtx) (nodes : List Node) :
      Except ImportError (List cabs_statement) :=
    let rec go : List Node → Except ImportError (List cabs_statement)
      | [] => pure []
      | k :: rest => do
        let here ← mapStmt ctx k
        let more ← go rest
        pure (here ++ more)
    go nodes

/-- A block declaration: one `CabsSdecl` per `VarDecl`, and a `StaticAssertDecl`
kept as a static-assert declaration. -/
  private partial def mapDeclStmt (ctx : DeclCtx) (n : Node) :
      Except ImportError (List cabs_statement) :=
    let kids := n.children.filter (fun c => !isTypeNodeKind c.kind && !isAttrKind c.kind)
    let rec go : List Node → Except ImportError (List cabs_statement)
      | [] => pure []
      | c :: rest =>
        match c.kind with
        | "VarDecl" => do
          let d ← varDeclarationOf ctx c
          let more ← go rest
          pure (statementOf c.loc (CabsSdecl d) :: more)
        | "StaticAssertDecl" => do
          let d ← staticAssertDeclaration ctx c
          let more ← go rest
          pure (statementOf c.loc (CabsSdecl d) :: more)
        | k => .error (errUnsupported k
            "node kind inside a DeclStmt has no mapped Cabs declaration" (nodePos c))
    go kids

/-- A file-scope or block `VarDecl` as a Cabs declaration, its initializer being
the last expression child. -/
  private partial def varDeclarationOf (ctx : DeclCtx) (n : Node) :
      Except ImportError cabs_declaration := do
    let name ← requireName n
    let tn ← parseNodeType ctx.env n
    let decl := declaratorOfType tn name (locOf n.loc)
    let init ←
      match expressionChildren n with
      | [] => pure none
      | cs =>
        match cs.reverse.head? with
        | some c => do
          let i ← mapInitializer ctx c
          pure (some i)
        | none => pure none
    .ok (Declaration_base (Attrs [])
      (specifiersOf (specsOf tn) (qualsOf tn) (storageOfNode n) [])
      [InitDecl (locOf n.loc) decl init])

  private partial def staticAssertDeclaration (ctx : DeclCtx) (n : Node) :
      Except ImportError cabs_declaration := do
    let exprChild := n.children.find?
      (fun c => !isTypeNodeKind c.kind && !isAttrKind c.kind && c.kind != "StringLiteral")
    let msgChild := n.children.find? (fun c => c.kind == "StringLiteral")
    match exprChild, msgChild with
    | some e, some m => do
      let cond ← mapExpr ctx e
      let parts := match stringLiteralsOf m.text with
        | text :: _ => splitBody text.toList
        | [] => []
      .ok (Declaration_static_assert
        (Static_assert cond (none, [(locOf m.loc, parts)])))
    | _, _ => .error (errMalformed "StaticAssertDecl"
        "expected a condition and a message literal" (nodePos n))

/-- Map one statement node to the Cabs statements it produces. A `DeclStmt`
with several `VarDecl`s is several `CabsSdecl`s; a wrapper contributes none.
Any other node is an expression statement, and a kind with no Cabs form is
refused by the expression mapper's default rule. -/
  private partial def mapStmt (ctx : DeclCtx) (n : Node) :
      Except ImportError (List cabs_statement) :=
    let kids := expressionChildren n
    match n.kind with
    | "CompoundStmt" => do
      let ss ← mapStatements ctx kids
      .ok [statementOf n.loc (CabsSblock ss)]
    | "DeclStmt" => mapDeclStmt ctx n
    | "StaticAssertDecl" => do
      let d ← staticAssertDeclaration ctx n
      .ok [statementOf n.loc (CabsSdecl d)]
    | "IfStmt" =>
      match kids with
      | [c, t] => do
        let ce ← mapExpr ctx c
        let ts ← mapStmt ctx t
        .ok [statementOf n.loc (CabsSif ce (asStatement t.loc ts) none)]
      | [c, t, e] => do
        let ce ← mapExpr ctx c
        let ts ← mapStmt ctx t
        let es ← mapStmt ctx e
        .ok [statementOf n.loc
          (CabsSif ce (asStatement t.loc ts) (some (asStatement e.loc es)))]
      | ks => .error (errMalformed n.kind
          s!"expected a condition and one or two branches, found {ks.length}"
          (nodePos n))
    | "WhileStmt" =>
      match kids with
      | [c, b] => do
        let ce ← mapExpr ctx c
        let bs ← mapStmt ctx b
        .ok [statementOf n.loc (CabsSwhile ce (asStatement b.loc bs))]
      | ks => .error (errMalformed n.kind
          s!"expected two children, found {ks.length}" (nodePos n))
    | "DoStmt" =>
      match kids with
      | [b, c] => do
        let bs ← mapStmt ctx b
        let ce ← mapExpr ctx c
        .ok [statementOf n.loc (CabsSdo ce (asStatement b.loc bs))]
      | ks => .error (errMalformed n.kind
          s!"expected two children, found {ks.length}" (nodePos n))
    | "SwitchStmt" =>
      match kids with
      | [c, b] => do
        let ce ← mapExpr ctx c
        let bs ← mapStmt ctx b
        .ok [statementOf n.loc (CabsSswitch ce (asStatement b.loc bs))]
      | ks => .error (errMalformed n.kind
          s!"expected two children, found {ks.length}" (nodePos n))
    | "ForStmt" =>
      match forSlots n with
      | [initSlot, cvSlot, condSlot, incSlot, bodySlot] => do
        match cvSlot with
        | some c => .error (errUnsupported n.kind
            "a for-statement condition variable has no mapped Cabs form" (nodePos c))
        | none => pure ()
        let initClause ←
          match initSlot with
          | none => pure none
          | some i =>
            if i.kind == "DeclStmt" then
              let kids := i.children.filter (fun c =>
                !isTypeNodeKind c.kind && !isAttrKind c.kind)
              match kids.find? (fun c => c.kind != "VarDecl") with
              | some other => .error (errUnsupported other.kind
                  "node kind inside a for-initializer declaration has no mapped Cabs declaration"
                  (nodePos other))
              | none =>
                match kids with
                | [] => .error (errMalformed n.kind
                    "a declaration for-initializer holds no VarDecl" (nodePos i))
                | first :: rest => do
                  let base ← varDeclarationOf ctx first
                  match base with
                  | Declaration_base attrs specs inits => do
                    let restInits ← rest.mapM (fun c => do
                      let d ← varDeclarationOf ctx c
                      match d with
                      | Declaration_base _ _ ins => pure ins
                      | _ => .error (errUnsupported c.kind
                          "a for-initializer VarDecl did not map to a base declaration"
                          (nodePos c)))
                    pure (some (FC_decl (locOf i.loc)
                      (Declaration_base attrs specs
                        (inits ++ restInits.flatMap id))))
                  | _ => .error (errUnsupported first.kind
                      "a for-initializer VarDecl did not map to a base declaration"
                      (nodePos first))
            else do
              let e ← mapExpr ctx i
              pure (some (FC_expr e))
        let cond ← match condSlot with
          | none => pure none
          | some c => do
            let e ← mapExpr ctx c
            pure (some e)
        let inc ← match incSlot with
          | none => pure none
          | some c => do
            let e ← mapExpr ctx c
            pure (some e)
        match bodySlot with
        | some b => do
          let bs ← mapStmt ctx b
          .ok [statementOf n.loc
            (CabsSfor initClause cond inc (asStatement b.loc bs))]
        | none => .error (errMalformed n.kind
            "a for statement prints no body" (nodePos n))
      | slots => .error (errMalformed n.kind
          s!"expected five for-clause slots, found {slots.length}" (nodePos n))
    | "CaseStmt" =>
      match kids with
      | [v, b] => do
        let ve ← mapExpr ctx v
        let bs ← mapStmt ctx b
        .ok [statementOf n.loc (CabsScase ve (asStatement b.loc bs))]
      | [lo, hi, b] => do
        let loe ← mapExpr ctx lo
        let hie ← mapExpr ctx hi
        let bs ← mapStmt ctx b
        .ok [statementOf n.loc (CabsScaseGNU loe hie (asStatement b.loc bs))]
      | ks => .error (errMalformed n.kind
          s!"expected a value and a body, found {ks.length}" (nodePos n))
    | "DefaultStmt" =>
      match kids with
      | [b] => do
        let bs ← mapStmt ctx b
        .ok [statementOf n.loc (CabsSdefault (asStatement b.loc bs))]
      | ks => .error (errMalformed n.kind
          s!"expected one child, found {ks.length}" (nodePos n))
    | "LabelStmt" =>
      match kids with
      | [b] => do
        let bs ← mapStmt ctx b
        match (lineScan n.text).groups.head? with
        | some (name, _) =>
          .ok [statementOf n.loc
            (CabsSlabel (identAt n.loc name) (asStatement b.loc bs))]
        | none => .error (errMalformed n.kind "label without a name" (nodePos n))
      | ks => .error (errMalformed n.kind
          s!"expected one child, found {ks.length}" (nodePos n))
    | "GotoStmt" =>
      match (lineScan n.text).groups.head? with
      | some (name, _) => .ok [statementOf n.loc (CabsSgoto (identAt n.loc name))]
      | none => .error (errMalformed n.kind "goto without a label name" (nodePos n))
    | "BreakStmt" => .ok [statementOf n.loc CabsSbreak]
    | "ContinueStmt" => .ok [statementOf n.loc CabsScontinue]
    | "NullStmt" => .ok [statementOf n.loc CabsSnull]
    | "ReturnStmt" =>
      match kids with
      | [] => .ok [statementOf n.loc (CabsSreturn none)]
      | [e] => do
        let ee ← mapExpr ctx e
        .ok [statementOf n.loc (CabsSreturn (some ee))]
      | ks => .error (errMalformed n.kind
          s!"expected at most one return operand, found {ks.length}" (nodePos n))
    | _ => do
      let e ← mapExpr ctx n
      .ok [statementOf n.loc (CabsSexpr e)]

end

/-- A parameter declaration from a `ParmVarDecl` child: its printed type and its
name when it has one, or the abstract form when it does not. -/
private def parameterDecl (ctx : DeclCtx) (n : Node) :
    Except ImportError parameter_declaration := do
  let tn ← parseNodeType ctx.env n
  match nodeName n with
  | some name =>
    .ok (PDeclaration_decl (Attrs []) (specifiersOf (specsOf tn) (qualsOf tn) [] [])
      (declaratorOfType tn name (locOf n.loc)))
  | none =>
    .ok (PDeclaration_abs_decl (Attrs []) (specifiersOf (specsOf tn) (qualsOf tn) [] [])
      (absOf tn))

/-- The return specifiers, the return declarator and the variadic flag of a
function declaration, read from its printed `ret (params)` type. The parameter
spellings inside the printed type are discarded in favour of the declaration's
`ParmVarDecl` children, which carry the parameters and their names; a lone
`void` parameter has no child, so the printed list supplies it. -/
private def functionShape (ctx : DeclCtx) (n : Node) (name : String)
    (params : List parameter_declaration) :
    Except ImportError (List cabs_type_specifier × List cabs_type_qualifier ×
      declarator) :=
  let build (ps : List parameter_declaration) (abs : Option abstract_declarator)
      (variadic : Bool) : declarator :=
    concretize abs
      (DDecl_function (identifierDeclarator n.loc name)
        (Params ps variadic (Attrs [])))
  match nodeType n with
  | none => .error (errMalformed n.kind "no printed function type" (nodePos n))
  | some (sugar, _) =>
    let text := trimStr sugar
    let ctxT : TypeCtx := { env := ctx.env, source := text }
    match parseTypeName ctxT (lexTokens text) with
    | .ok (Type_name _ specs quals _ abs, []) =>
      match abs with
      | some (AbsDecl_direct p (DAbs_function inner ptl)) =>
        -- The whole spelling parsed: its return specifiers, a lone `void`
        -- parameter and the variadic flag are kept; a named parameter list is
        -- rebuilt from the children.
        let (printedParams, variadic) := match ptl with
          | Params ps v _ => (ps, v)
        let declParams :=
          if params.isEmpty && isVoidOnly printedParams then printedParams
          else params
        let absRet := match inner with
          | none =>
              match p with
              | some ptr => some (AbsDecl_pointer ptr)
              | none => none
          | some d => some (AbsDecl_direct p d)
        .ok (specs, quals, build declParams absRet variadic)
      | _ =>
          .error (errMalformed n.kind
            "printed type is not a function type" (nodePos n))
    | .ok (_, _ :: _) =>
      .error (errMalformed n.kind
        "trailing tokens after the function type" (nodePos n))
    | .error _ =>
      -- The parameter spellings inside the printed type may name a typedef the
      -- expansion refuses; only the return type is needed here.
      match splitFunctionType (lexTokens text) with
      | none => .error (errMalformed n.kind
          "printed type is not a function type" (nodePos n))
      | some (retToks, _inside, variadic) =>
        match parseTypeName ctxT retToks with
        | .ok (tn, []) =>
          .ok (specsOf tn, qualsOf tn, build params (absOf tn) variadic)
        | .ok (_, _ :: _) =>
          .error (errMalformed n.kind
            "trailing tokens in a function's return type" (nodePos n))
        | .error e => .error { e with position :=
            if e.position == unknownPos then nodePos n else e.position }

private def mapFunctionDecl (ctx : DeclCtx) (n : Node) :
    Except ImportError (List external_declaration) := do
  let name ← requireName n
  let kids := n.children.filter (fun c => c.kind == "ParmVarDecl")
  let params ← kids.mapM (parameterDecl ctx)
  let (retSpecs, retQuals, decl) ← functionShape ctx n name params
  let specs := specifiersOf retSpecs retQuals (storageOfNode n) (funcSpecsOfNode n)
  match n.children.find? (fun c => c.kind == "CompoundStmt") with
  | some body => do
    let stmts ← mapStmt ctx body
    .ok [EDecl_func (FunDef (locOf n.loc) (Attrs []) specs decl
      (asStatement body.loc stmts))]
  | none =>
    .ok [EDecl_decl (Declaration_base (Attrs []) specs
      [InitDecl (locOf n.loc) decl none])]

private def mapTypedefDecl (ctx : DeclCtx) (n : Node) :
    Except ImportError (List external_declaration) := do
  let name ← requireName n
  let tn ← parseNodeType ctx.env n
  let decl := declaratorOfType tn name (locOf n.loc)
  .ok [EDecl_decl (Declaration_base (Attrs [])
    (specifiersOf (specsOf tn) (qualsOf tn) [SC_typedef] [])
    [InitDecl (locOf n.loc) decl none])]

private def mapVarDecl (ctx : DeclCtx) (n : Node) :
    Except ImportError (List external_declaration) := do
  let d ← varDeclarationOf ctx n
  .ok [EDecl_decl d]

private def recordFields (n : Node) : List Node :=
  n.children.filter (fun c => c.kind == "FieldDecl")

private def fieldWidths (layouts : List LayoutRecord) (tag : Option String)
    (fields : List Node) : Except ImportError (List (Option Nat)) :=
  match tag with
  | none => pure (fields.map (fun _ => none))
  | some tag =>
    match findLayout layouts tag with
    | none => pure (fields.map (fun _ => none))
    | some lr =>
      if lr.members.length ≠ fields.length then
        .error (errMalformed tag
          s!"the record has {fields.length} fields but the layout dump prints {lr.members.length} members"
          unknownPos)
      else
        let rec go : List Node → Except ImportError (List (Option Nat))
          | [] => pure []
          | f :: rest =>
            match nodeName f with
            | none => .error (errMalformed "FieldDecl"
                "field without a name cannot be paired with a layout member"
                (nodePos f))
            | some name =>
              match lr.members.find? (fun m => m.name == name) with
              | some m => do
                let more ← go rest
                pure (m.width :: more)
              | none => .error (errMalformed tag
                  s!"the layout dump has no member '{name}'" (nodePos f))
        go fields

private def mapRecordDecl (ctx : DeclCtx) (n : Node) :
    Except ImportError (List external_declaration) := do
  let scan := lineScan n.text
  if !scan.pre.any (fun w => w == "definition") then
    -- A forward declaration binds no Cabs constructor and no semantics.
    pure []
  else do
    let tag := tailName scan
    let fields := recordFields n
    let widths ← fieldWidths ctx.layouts tag fields
    let pairs := fields.zip widths
    let groups ← pairs.mapM (fun (f, width) => do
      let tn ← parseNodeType ctx.env f
      let name ← requireName f
      let decl := declaratorOfType tn name (locOf f.loc)
      let hinted := !(expressionChildren f).isEmpty
      match width with
      | some w =>
        .ok (Struct_declaration (Attrs []) (Attrs []) (specsOf tn) (qualsOf tn) []
          [SDecl_bitfield (some decl)
            (constantExpr f.loc (CabsInteger_const (toString w, none)))])
      | none =>
        if hinted then
          .error (errMalformed "FieldDecl"
            "Clang prints a width expression for this member but the layout dump prints no bit range"
            (nodePos f))
        else
          .ok (Struct_declaration (Attrs []) (Attrs []) (specsOf tn) (qualsOf tn) []
            [SDecl_simple decl]))
    let recordSpec :=
      if scan.pre.any (fun w => w == "union") then TSpec_union else TSpec_struct
    let spec := TSpec (locOf n.loc)
      (recordSpec (Attrs []) (tag.map (identAt n.loc)) (some groups))
    .ok [EDecl_decl (Declaration_base (Attrs [])
      (specifiersOf [spec] [] (storageOfNode n) []) [])]

private def mapEnumDecl (ctx : DeclCtx) (n : Node) :
    Except ImportError (List external_declaration) := do
  let constants := n.children.filter (fun c => c.kind == "EnumConstantDecl")
  if constants.isEmpty then
    -- A forward enum declaration binds no constructor and no enumerators.
    pure []
  else do
    let enumerators ← constants.mapM (fun c => do
      let name ← requireName c
      let value ← match expressionChildren c with
        | [] => pure none
        | e :: _ => do
          let v ← mapExpr ctx e
          pure (some v)
      .ok (Identifier (locOf c.loc) name, Attrs [], value))
    let tag := tailName (lineScan n.text)
    let spec := TSpec (locOf n.loc)
      (TSpec_enum (Attrs []) (tag.map (identAt n.loc)) (some enumerators))
    .ok [EDecl_decl (Declaration_base (Attrs []) (specifiersOf [spec] [] [] []) [])]

private def mapStaticAssert (ctx : DeclCtx) (n : Node) :
    Except ImportError (List external_declaration) := do
  let d ← staticAssertDeclaration ctx n
  .ok [EDecl_decl d]

/-- Map one top-level declaration to its Cabs external declarations. -/
private def mapDecl (ctx : DeclCtx) (n : Node) :
    Except ImportError (List external_declaration) :=
  match n.kind with
  | "FunctionDecl" => mapFunctionDecl ctx n
  | "TypedefDecl" => mapTypedefDecl ctx n
  | "VarDecl" => mapVarDecl ctx n
  | "RecordDecl" => mapRecordDecl ctx n
  | "EnumDecl" => mapEnumDecl ctx n
  | "StaticAssertDecl" => mapStaticAssert ctx n
  | "EmptyDecl" | "LinkageSpecDecl" => .ok []
  | kind => .error (errUnsupported kind
      "node kind has no mapped Cabs declaration" (nodePos n))

/-! ## Entry points -/

/-- Import one dump: filter it to the project, map every project declaration in
document order, and pair record fields with the layout dump's bit ranges. -/
def importDump (roots : Roots) (layouts : List LayoutRecord) (dump : Dump) :
    Except ImportError translation_unit := do
  let proj := projectNodes roots.source roots.build dump
  match proj.violations with
  | [] => pure ()
  | v :: _ =>
    throw (errMalformed v.droppedKind
      "a non-project subtree holds a project node and would drop it"
      (v.droppedLoc.getD unknownPos))
  let env := typedefEnvOf roots (collectNodes dump.nodes)
  let ctx : DeclCtx := { env := env, layouts := layouts }
  let rec go (nodes : List Node) (acc : List external_declaration) :
      Except ImportError (List external_declaration) :=
    match nodes with
    | [] => pure acc
    | root :: rest =>
      if root.kind = "TranslationUnitDecl" then do
        let more ← mapDecls ctx root.children
        go rest (acc ++ more)
      else do
        let more ← mapDecl ctx root
        go rest (acc ++ more)
  let decls ← go proj.nodes []
  pure (TUnit decls)
where
  mapDecls (ctx : DeclCtx) (children : List Node) :
      Except ImportError (List external_declaration) := do
    let rec go (nodes : List Node) (acc : List external_declaration) :
        Except ImportError (List external_declaration) :=
      match nodes with
      | [] => pure acc
      | c :: rest => do
        let more ← mapDecl ctx c
        go rest (acc ++ more)
    go children []

/-- Read and import one unit from its two printed inputs. -/
def importUnit (roots : Roots) (astText layoutText : String) :
    Except ImportError translation_unit :=
  match Sealean.C.Frontend.ClangAst.parseDump astText with
  | .error e =>
    .error (errMalformed "dump" s!"line {e.line}: {e.message}" unknownPos)
  | .ok dump =>
    match parseLayoutDump layoutText with
    | .error e => .error e
    | .ok layouts => importDump roots layouts dump

end Sealean.C.Frontend.ClangImport
