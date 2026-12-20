/-
Translation from the Cabs syntax tree to the typed source syntax of the
admitted C subset.

`translateUnit` walks a `translation_unit` in declaration order, records the
unit's own typedef names, ignores function prototypes and `extern` object
declarations, emits one `UFunc` per function definition, runs the source
typing algorithm over the result, and returns the program only when the
kernel-decidable checker accepts it. Every other form is refused with one
`TranslateError`; there is no partial tree and no silent skip.

The admitted subset is the one `Sealean.C.Source` states: `void`, the
fixed-width integer names the unit declares, `unsigned char`, `int`, `long`,
one pointer level, a registry-backed struct tag reference, decimal,
hexadecimal and character literals, variables, blocks with scoped
declarations, local arrays with braced initializers, the null statement,
`if`/`else`, `while`, `do`/`while`, `for` (with a condition), `sizeof`,
`_Alignof`, `offsetof`, static assertions whose condition is a true constant,
assignment, `+=`/`-=`, statement-position increment and decrement,
expression-position post-increment, calls and `return`. This module maps every
admitted declaration, signature, statement
and expression form. A form outside the subset is refused with one structured
error: `unsupportedConstruct` names the refused node's outermost Cabs
constructor and carries that node's position. Type resolution failures are
`typeError` (`TSpec_name` at the type node for an unknown or opaque typedef,
`inferProgram` at the enclosing function definition for an inference failure),
and a false or non-constant static assertion is a `typeError` constructed
`Declaration_static_assert` at the declaration's position.
-/
import Sealean.C.Frontend.Cabs
import Sealean.C.Source.Typing

namespace Sealean.C.Frontend.Translate

open Sealean.C.Source

/-- The reason a `translation_unit` was refused. -/
inductive TranslateErrorKind where
  /-- A Cabs construct the translation does not admit. -/
  | unsupportedConstruct
  /-- A type-resolution or inference failure. -/
  | typeError
  /-- An internal invariant: the emitted term failed the source checker. -/
  | malformedUnit
deriving Repr, BEq

/-- A structured refusal: the kind, the refused Cabs constructor (or the named
resolver), the source position and a detail string. -/
structure TranslateError where
  kind : TranslateErrorKind
  construct : String
  file : String
  line : Nat
  col : Nat
  detail : String
deriving Repr, BEq

/-! ## Positions and errors -/

/-- The source triple of a location; the unknown convention is `("", 0, 0)`. -/
private def posOf : CerbLocation.Loc → String × Nat × Nat
  | .point p => (p.file, p.line, p.col)
  | .region b _ _ => (b.file, b.line, b.col)
  | .regions ((b, _) :: _) _ => (b.file, b.line, b.col)
  | _ => ("", 0, 0)

private def errorAt (kind : TranslateErrorKind) (construct : String)
    (loc : CerbLocation.Loc) (detail : String) : TranslateError :=
  let (file, line, col) := posOf loc
  { kind, construct, file, line, col, detail }

/-- A refusal of a form outside the admitted subset, naming the outermost Cabs
constructor of the refused node and its position. -/
private def unsupportedAt {α : Type} (construct : String)
    (loc : CerbLocation.Loc)
    (detail : String := "outside the source subset") : Except TranslateError α :=
  .error (errorAt .unsupportedConstruct construct loc detail)

/-! ## Cabs helpers -/

private def idName : identifier → String
  | .Identifier _ s => s

private def attributeList : attributes → List attribute0
  | .Attrs xs => xs

private def hasAttrs (a : attributes) : Bool := !(attributeList a).isEmpty

private def hasAtomicQual (qs : List cabs_type_qualifier) : Bool :=
  qs.any (fun q => q == .Q_Atomic)

/-! ## Constructor names

Every refusal names the outermost Cabs constructor of the refused node. -/

private def exprConstruct : cabs_expression_ → String
  | .CabsEident _ => "CabsEident"
  | .CabsEconst _ => "CabsEconst"
  | .CabsEstring _ => "CabsEstring"
  | .CabsEgeneric _ _ => "CabsEgeneric"
  | .CabsEsubscript _ _ => "CabsEsubscript"
  | .CabsEcall _ _ _ => "CabsEcall"
  | .CabsEmemberof _ _ => "CabsEmemberof"
  | .CabsEmemberofptr _ _ => "CabsEmemberofptr"
  | .CabsEpostincr _ => "CabsEpostincr"
  | .CabsEpostdecr _ => "CabsEpostdecr"
  | .CabsEcompound _ _ => "CabsEcompound"
  | .CabsEpreincr _ => "CabsEpreincr"
  | .CabsEpredecr _ => "CabsEpredecr"
  | .CabsEunary _ _ => "CabsEunary"
  | .CabsEsizeof_expr _ => "CabsEsizeof_expr"
  | .CabsEsizeof_type _ => "CabsEsizeof_type"
  | .CabsEalignof _ => "CabsEalignof"
  | .CabsEcast _ _ => "CabsEcast"
  | .CabsEbinary _ _ _ => "CabsEbinary"
  | .CabsEcond _ _ _ => "CabsEcond"
  | .CabsEassign _ _ _ => "CabsEassign"
  | .CabsEcomma _ _ => "CabsEcomma"
  | .CabsEassert _ => "CabsEassert"
  | .CabsEoffsetof _ _ => "CabsEoffsetof"
  | .CabsEva_start _ _ => "CabsEva_start"
  | .CabsEva_copy _ _ => "CabsEva_copy"
  | .CabsEva_arg _ _ => "CabsEva_arg"
  | .CabsEva_end _ => "CabsEva_end"
  | .CabsEprint_type _ => "CabsEprint_type"
  | .CabsEbmc_assume _ => "CabsEbmc_assume"
  | .CabsElabel_addressGNU _ => "CabsElabel_addressGNU"
  | .CabsEgcc_statement _ => "CabsEgcc_statement"
  | .CabsEcondGNU _ _ => "CabsEcondGNU"
  | .CabsEbuiltinGNU _ => "CabsEbuiltinGNU"

private def stmtConstruct : cabs_statement_ → String
  | .CabsSlabel _ _ => "CabsSlabel"
  | .CabsScase _ _ => "CabsScase"
  | .CabsSdefault _ => "CabsSdefault"
  | .CabsSblock _ => "CabsSblock"
  | .CabsSdecl _ => "CabsSdecl"
  | .CabsSnull => "CabsSnull"
  | .CabsSexpr _ => "CabsSexpr"
  | .CabsSif _ _ _ => "CabsSif"
  | .CabsSswitch _ _ => "CabsSswitch"
  | .CabsSwhile _ _ => "CabsSwhile"
  | .CabsSdo _ _ => "CabsSdo"
  | .CabsSfor _ _ _ _ => "CabsSfor"
  | .CabsSgoto _ => "CabsSgoto"
  | .CabsScontinue => "CabsScontinue"
  | .CabsSbreak => "CabsSbreak"
  | .CabsSreturn _ => "CabsSreturn"
  | .CabsSpar _ => "CabsSpar"
  | .CabsSasm _ _ _ => "CabsSasm"
  | .CabsScaseGNU _ _ _ => "CabsScaseGNU"
  | .CabsSmarker _ => "CabsSmarker"

private def declConstruct : cabs_declaration → String
  | .Declaration_base _ _ _ => "Declaration_base"
  | .Declaration_static_assert _ => "Declaration_static_assert"
  | .Declaration_attribute _ => "Declaration_attribute"

private def typeSpecConstruct : cabs_type_specifier_ → String
  | .TSpec_void => "TSpec_void"
  | .TSpec_char => "TSpec_char"
  | .TSpec_short => "TSpec_short"
  | .TSpec_int => "TSpec_int"
  | .TSpec_long => "TSpec_long"
  | .TSpec_float => "TSpec_float"
  | .TSpec_double => "TSpec_double"
  | .TSpec_signed => "TSpec_signed"
  | .TSpec_unsigned => "TSpec_unsigned"
  | .TSpec_Bool => "TSpec_Bool"
  | .TSpec_Complex => "TSpec_Complex"
  | .TSpec_Atomic _ => "TSpec_Atomic"
  | .TSpec_struct _ _ _ => "TSpec_struct"
  | .TSpec_union _ _ _ => "TSpec_union"
  | .TSpec_enum _ _ _ => "TSpec_enum"
  | .TSpec_name _ => "TSpec_name"
  | .TSpec_typeof_expr _ => "TSpec_typeof_expr"
  | .TSpec_typeof_type _ => "TSpec_typeof_type"

private def directDeclConstruct : direct_declarator → String
  | .DDecl_identifier _ _ => "DDecl_identifier"
  | .DDecl_declarator _ => "DDecl_declarator"
  | .DDecl_array _ _ => "DDecl_array"
  | .DDecl_function _ _ => "DDecl_function"

private def storageConstruct : storage_class_specifier → String
  | .SC_typedef => "SC_typedef"
  | .SC_extern => "SC_extern"
  | .SC_static => "SC_static"
  | .SC_Thread_local => "SC_Thread_local"
  | .SC_auto => "SC_auto"
  | .SC_register => "SC_register"

private def funcSpecConstruct : function_specifier → String
  | .FS_inline => "FS_inline"
  | .FS_Noreturn => "FS_Noreturn"

private def alignConstruct : alignment_specifier → String
  | .AS_type _ => "AS_type"
  | .AS_expr _ => "AS_expr"

private def qualConstruct : cabs_type_qualifier → String
  | .Q_const => "Q_const"
  | .Q_restrict => "Q_restrict"
  | .Q_volatile => "Q_volatile"
  | .Q_Atomic => "Q_Atomic"

private def initConstruct : initializer_ → String
  | .Init_expr _ => "Init_expr"
  | .Init_list _ _ => "Init_list"

private def unaryConstruct : cabs_unary_operator → String
  | .CabsAddress => "CabsAddress"
  | .CabsIndirection => "CabsIndirection"
  | .CabsBnot => "CabsBnot"
  | .CabsPlus => "CabsPlus"
  | .CabsMinus => "CabsMinus"
  | .CabsNot => "CabsNot"

/-- A constant expression's reported constructor: an integer literal is the
expression's own `CabsEconst`, while a floating or character constant names its
payload constructor. -/
private def constantConstruct : cabs_constant → String
  | .CabsInteger_const _ => "CabsEconst"
  | .CabsFloating_const _ => "CabsFloating_const"
  | .CabsCharacter_const _ => "CabsCharacter_const"

/-- The constructor a refused expression reports: a unary node names its
operator and a constant names its payload, so the refusal distinguishes the
forms the source subset excludes from the admitted operators and literals. -/
private def refusedExprConstruct : cabs_expression_ → String
  | .CabsEunary op _ => unaryConstruct op
  | .CabsEconst c => constantConstruct c
  | e => exprConstruct e

private def designatorConstruct : designator → String
  | .Desig_array _ => "Desig_array"
  | .Desig_member _ => "Desig_member"

private def externalConstruct : external_declaration → String
  | .EDecl_func _ => "EDecl_func"
  | .EDecl_decl _ => "EDecl_decl"
  | .EDecl_magic _ => "EDecl_magic"
  | .EDecl_funcCN _ => "EDecl_funcCN"
  | .EDecl_lemmaCN _ => "EDecl_lemmaCN"
  | .EDecl_predCN _ => "EDecl_predCN"
  | .EDecl_datatypeCN _ => "EDecl_datatypeCN"
  | .EDecl_type_synCN _ => "EDecl_type_synCN"
  | .EDecl_fun_specCN _ => "EDecl_fun_specCN"

private def hasStorage (scs : List storage_class_specifier)
    (c : storage_class_specifier) : Bool :=
  scs.any (fun s => s == c)

private def isFunctionDeclarator : declarator → Bool
  | .Declarator _ (.DDecl_function _ _) => true
  | _ => false

private def isFunctionInit : init_declarator → Bool
  | .InitDecl _ dcl _ => isFunctionDeclarator dcl

/-- The declared name of a declarator, ignoring everything else. -/
private def declaratorName : declarator → Option String
  | .Declarator _ (.DDecl_identifier _ id) => some (idName id)
  | .Declarator _ (.DDecl_declarator d) => declaratorName d
  | _ => none

/-- The position a declaration without its own location is reported at: the
first declarator's start. -/
private def firstInitLoc : List init_declarator → CerbLocation.Loc
  | .InitDecl loc _ _ :: _ => loc
  | [] => .unknown

/-! ## Typedef environment -/

/-- A typedef entry: its name, its resolved type when the type is representable,
and the reason it is opaque otherwise. -/
private abbrev TypedefEntry := String × Option STy × String

private def lookupTypedef (env : List TypedefEntry) (name : String) :
    Option (Option STy × String) :=
  match env.find? (fun e => e.1 = name) with
  | some (_, t, reason) => some (t, reason)
  | none => none

private def reasonOf (e : TranslateError) : String :=
  if e.detail.isEmpty then e.construct else e.detail

/-- The translation context: the supplied layout registry, the unit's typedef
environment, the optional extern contract registry, the return types of the
functions the unit defines, and the local type environment visible at the
current point (function parameters and enclosing-block declarations, restored
when a block exits). -/
private structure TransCtx where
  layout : LayoutRegistry
  env : List TypedefEntry
  extern : Option ExternRegistry := none
  funcReturns : List (String × STy) := []
  locals : EnvT := []

/-! ## Type specifiers -/

/-- The accumulated type specifiers of one declaration, with the Cabs
constructor and position of each type specifier in source order. -/
private structure SpecAcc where
  signed : Nat := 0
  unsigned : Nat := 0
  long : Nat := 0
  short : Nat := 0
  int : Nat := 0
  char : Nat := 0
  void : Nat := 0
  float : Nat := 0
  double : Nat := 0
  bool : Nat := 0
  name : Option identifier := none
  nameLoc : Option CerbLocation.Loc := none
  /-- A struct tag reference, with the specifier's position. -/
  structTag : Option (identifier × CerbLocation.Loc) := none
  bad : Option (String × CerbLocation.Loc) := none
  /-- The detail paired with the last `bad` entry, when it carries more than
  the default `type specifier <construct>` text. -/
  badDetail : Option String := none
  entries : List (String × CerbLocation.Loc) := []
deriving Inhabited

private def setBad (a : SpecAcc) (what : String) (loc : CerbLocation.Loc)
    (detail : Option String := none) : SpecAcc :=
  { a with bad := some (what, loc), badDetail := detail }

private def emptySpec : SpecAcc where
  signed := 0
  unsigned := 0
  long := 0
  short := 0
  int := 0
  char := 0
  void := 0
  float := 0
  double := 0
  bool := 0
  name := none
  nameLoc := none
  structTag := none
  bad := none
  badDetail := none
  entries := []

private def SpecAcc.count (a : SpecAcc) : Nat :=
  a.signed + a.unsigned + a.long + a.short + a.int + a.char + a.void +
    a.float + a.double + a.bool

private def addEntry (a : SpecAcc) (name : String)
    (loc : CerbLocation.Loc) : SpecAcc :=
  { a with entries := a.entries ++ [(name, loc)] }

private def addSpec (a : SpecAcc) : cabs_type_specifier → SpecAcc
  | .TSpec loc s =>
    let a := addEntry a (typeSpecConstruct s) loc
    match s with
    | .TSpec_signed => { a with signed := a.signed + 1 }
    | .TSpec_unsigned => { a with unsigned := a.unsigned + 1 }
    | .TSpec_long => { a with long := a.long + 1 }
    | .TSpec_short => { a with short := a.short + 1 }
    | .TSpec_int => { a with int := a.int + 1 }
    | .TSpec_char => { a with char := a.char + 1 }
    | .TSpec_void => { a with void := a.void + 1 }
    | .TSpec_float => { a with float := a.float + 1 }
    | .TSpec_double => { a with double := a.double + 1 }
    | .TSpec_name id =>
      match a.name with
      | none => { a with name := some id, nameLoc := some loc }
      | some _ => setBad a "TSpec_name" loc
    | .TSpec_Bool => { a with bool := a.bool + 1 }
    | .TSpec_Complex => setBad a "TSpec_Complex" loc
    | .TSpec_Atomic _ => setBad a "TSpec_Atomic" loc
    | .TSpec_struct attrs id fields =>
      if hasAttrs attrs then setBad a "Attrs" loc
      else
        match id, fields with
        | some id, none =>
          match a.structTag with
          | none => { a with structTag := some (id, loc) }
          | some _ => setBad a "TSpec_struct" loc
        | none, _ =>
          setBad a "TSpec_struct" loc
            (some "anonymous struct is outside the admitted source subset")
        | some _, some _ =>
          setBad a "TSpec_struct" loc
            (some "struct definition is outside the admitted source subset")
    | .TSpec_union _ _ _ => setBad a "TSpec_union" loc
    | .TSpec_enum _ _ _ => setBad a "TSpec_enum" loc
    | .TSpec_typeof_expr _ => setBad a "TSpec_typeof_expr" loc
    | .TSpec_typeof_type _ => setBad a "TSpec_typeof_type" loc

/-- The position of one named type specifier, or the enclosing declaration's
position when the specifier list does not contain it. -/
private def specLoc (a : SpecAcc) (name : String)
    (fallback : CerbLocation.Loc) : CerbLocation.Loc :=
  match a.entries.find? (fun e => e.1 = name) with
  | some e => e.2
  | none => fallback

private def firstOf (a : SpecAcc) (names : List String) :
    Option (String × CerbLocation.Loc) :=
  a.entries.find? (fun e => names.any (fun n => n = e.1))

/-- The `STy` a list of C type specifiers denotes, after dropping qualifiers. -/
private def classifySpec (a : SpecAcc) (loc : CerbLocation.Loc) :
    Except TranslateError STy :=
  if a.bool > 0 then
    if a.bool = 1 && a.count = 1 then pure .u8
    else
      match firstOf a ["TSpec_void", "TSpec_char", "TSpec_short", "TSpec_int",
          "TSpec_long", "TSpec_float", "TSpec_double", "TSpec_signed",
          "TSpec_unsigned", "TSpec_name"] with
      | some (n, l) => unsupportedAt n l "_Bool with another type specifier"
      | none => unsupportedAt "TSpec_Bool" (specLoc a "TSpec_Bool" loc)
          "_Bool with another type specifier"
  else if a.void > 0 then
    if a.void = 1 && a.count = 1 then pure .void
    else
      match firstOf a ["TSpec_char", "TSpec_short", "TSpec_int", "TSpec_long",
          "TSpec_float", "TSpec_double", "TSpec_signed", "TSpec_unsigned",
          "TSpec_name"] with
      | some (n, l) => unsupportedAt n l "void with another type specifier"
      | none => unsupportedAt "TSpec_void" (specLoc a "TSpec_void" loc)
          "void with another type specifier"
  else if a.char > 0 then
    if a.unsigned = 1 && a.signed = 0 && a.long = 0 && a.short = 0 &&
        a.int = 0 && a.float = 0 && a.double = 0 then pure .u8
    else unsupportedAt "TSpec_char" (specLoc a "TSpec_char" loc)
      "plain or signed char is outside the source subset"
  else if a.short > 0 then
    unsupportedAt "TSpec_short" (specLoc a "TSpec_short" loc)
      "short is outside the source subset"
  else if a.float > 0 || a.double > 0 then
    match firstOf a ["TSpec_float", "TSpec_double"] with
    | some (n, l) => unsupportedAt n l "a floating type is outside the source subset"
    | none => unsupportedAt "TSpec_double" loc "a floating type is outside the source subset"
  else if a.long > 0 then
    if a.unsigned > 0 then
      if a.unsigned = 1 && a.long ≤ 2 && a.int ≤ 1 && a.signed = 0 then pure .u64
      else unsupportedAt "TSpec_long" (specLoc a "TSpec_long" loc)
        "unsupported unsigned long spelling"
    else
      if a.signed ≤ 1 && a.long ≤ 2 && a.int ≤ 1 then pure .long
      else unsupportedAt "TSpec_long" (specLoc a "TSpec_long" loc)
        "unsupported long spelling"
  else if a.unsigned > 0 then
    if a.unsigned = 1 && a.int ≤ 1 && a.signed = 0 then pure .u32
    else unsupportedAt "TSpec_unsigned" (specLoc a "TSpec_unsigned" loc)
      "unsupported unsigned spelling"
  else if a.signed > 0 then
    if a.signed = 1 && a.int ≤ 1 then pure .int
    else unsupportedAt "TSpec_signed" (specLoc a "TSpec_signed" loc)
      "unsupported signed spelling"
  else if a.int > 0 then
    if a.int = 1 then pure .int
    else unsupportedAt "TSpec_int" (specLoc a "TSpec_int" loc)
      "unsupported int spelling"
  else
    unsupportedAt "TSpec" loc "no type specifier"

private def specType (ctx : TransCtx) (ts : List cabs_type_specifier)
    (loc : CerbLocation.Loc) : Except TranslateError STy :=
  let acc := ts.foldl addSpec emptySpec
  match acc.bad with
  | some (what, badLoc) =>
    unsupportedAt what badLoc (acc.badDetail.getD s!"type specifier {what}")
  | none =>
    match acc.structTag with
    | some (id, tagLoc) =>
      if acc.count > 0 || acc.name.isSome then
        unsupportedAt "TSpec_struct" tagLoc "a struct tag with another type specifier"
      else
        match ctx.layout (idName id) with
        | some (size, align, fields) =>
          match layoutError? (idName id) size align fields with
          | some msg => unsupportedAt "TSpec_struct" tagLoc msg
          | none => pure (.struct (idName id) size align)
        | none =>
          unsupportedAt "TSpec_struct" tagLoc
            s!"struct tag {idName id} is outside the layout registry"
    | none =>
      match acc.name with
      | some id =>
        if acc.count > 0 then
          unsupportedAt "TSpec_name" (acc.nameLoc.getD loc)
            "a typedef name with another type specifier"
        else
          let nameLoc := acc.nameLoc.getD loc
          match lookupTypedef ctx.env (idName id) with
          | some (some t, _) => pure t
          | some (none, reason) =>
            .error (errorAt .typeError "TSpec_name" nameLoc
              s!"opaque typedef {idName id}: {reason}")
          | none =>
            .error (errorAt .typeError "TSpec_name" nameLoc
              s!"unknown typedef {idName id}")
      | none => classifySpec acc loc

/-- The base type of a translated declaration: its specifiers are checked and
its qualifiers dropped. -/
private def baseTypeOf (ctx : TransCtx) (specs : specifiers)
    (loc : CerbLocation.Loc) : Except TranslateError STy :=
  if hasAttrs specs.specifier_attributes then
    unsupportedAt "Attrs" loc "specifier attributes"
  else
    match specs.function_specifiers with
    | fs :: _ => unsupportedAt (funcSpecConstruct fs) loc "function specifier"
    | [] =>
      match specs.alignment_specifiers with
      | a :: _ => unsupportedAt (alignConstruct a) loc "alignment specifier"
      | [] =>
        match specs.type_qualifiers.find? (fun q => q == .Q_Atomic) with
        | some _ => unsupportedAt "Q_Atomic" loc "Q_Atomic"
        | none => specType ctx specs.type_specifiers loc

/-! ## Declarators -/

/-- The type a pointer declarator chain applies to its base. One `PDecl` maps to
one `STy.ptr`; two or more nested pointers are outside the source subset. -/
private def pointerType (annLoc : CerbLocation.Loc) (base : STy) :
    Option pointer_declarator → Except TranslateError STy
  | none => pure base
  | some (.PDecl loc attrs quals inner) =>
    if hasAttrs attrs then
      unsupportedAt "Attrs" annLoc "pointer attribute"
    else if hasAtomicQual quals then
      unsupportedAt "Q_Atomic" loc "Q_Atomic"
    else
      match inner with
      | some (.PDecl innerLoc _ _ _) =>
        unsupportedAt "PDecl" innerLoc "pointer depth two or more"
      | none => pure (.ptr base)

/-- The binding a declarator introduces: its name and its type. -/
private def declaratorBinding (_ctx : TransCtx) (base : STy)
    (declLoc : CerbLocation.Loc) : declarator → Except TranslateError (String × STy)
  | .Declarator p dd =>
    match dd with
    | .DDecl_identifier attrs id =>
      if hasAttrs attrs then unsupportedAt "Attrs" declLoc "declarator attribute"
      else do
        let t ← pointerType declLoc base p
        pure (idName id, t)
    | .DDecl_declarator _ =>
      unsupportedAt "DDecl_declarator" declLoc "parenthesised declarator"
    | .DDecl_array _ _ =>
      unsupportedAt "DDecl_array" declLoc "array declarator"
    | .DDecl_function _ _ =>
      unsupportedAt "DDecl_function" declLoc "function declarator in object position"

/-- The name of a function definition's direct declarator. -/
private def functionName (declLoc : CerbLocation.Loc) :
    direct_declarator → Except TranslateError String
  | .DDecl_identifier attrs id =>
    if hasAttrs attrs then unsupportedAt "Attrs" declLoc "declarator attribute"
    else pure (idName id)
  | .DDecl_declarator _ =>
    unsupportedAt "DDecl_declarator" declLoc "parenthesised declarator"
  | .DDecl_array _ _ =>
    unsupportedAt "DDecl_array" declLoc "array declarator"
  | .DDecl_function _ _ =>
    unsupportedAt "DDecl_function" declLoc "function returning a function"

/-- The parameters of a function definition, in declaration order. -/
private def paramsOf (ctx : TransCtx) (declLoc : CerbLocation.Loc) :
    parameter_type_list → Except TranslateError (List (String × STy))
  | .Params decls variadic attrs =>
    if hasAttrs attrs then
      unsupportedAt "Attrs" declLoc "parameter-list attribute"
    else if variadic then
      unsupportedAt "Params" declLoc "variadic function"
    else
      match decls with
      | [] => unsupportedAt "Params" declLoc "unprototyped parameter list"
      | [.PDeclaration_abs_decl pattrs specs none] =>
        if hasAttrs pattrs then
          unsupportedAt "Attrs" declLoc "parameter attribute"
        else do
          let t ← baseTypeOf ctx specs declLoc
          if t == .void then pure []
          else unsupportedAt "PDeclaration_abs_decl" declLoc "unnamed parameter"
      | _ => decls.mapM (paramOf ctx declLoc)
where
  paramOf (ctx : TransCtx) (declLoc : CerbLocation.Loc) :
      parameter_declaration → Except TranslateError (String × STy)
    | .PDeclaration_decl attrs specs dcl =>
      if hasAttrs attrs then
        unsupportedAt "Attrs" declLoc "parameter attribute"
      else do
        let base ← baseTypeOf ctx specs declLoc
        let (name, t) ← declaratorBinding ctx base declLoc dcl
        match t with
        | .struct _ _ _ =>
          unsupportedAt "Declaration_base" declLoc
            "a struct-typed object declaration"
        | _ => pure (name, t)
    | .PDeclaration_abs_decl _ _ _ =>
      unsupportedAt "PDeclaration_abs_decl" declLoc "unnamed parameter"

/-- The name, return type and parameters of a function definition. -/
private def functionShape (ctx : TransCtx) (base : STy)
    (declLoc : CerbLocation.Loc) (d : declarator) :
    Except TranslateError (String × STy × List (String × STy)) :=
  match d with
  | .Declarator p (.DDecl_function dd params) => do
    let ret ← pointerType declLoc base p
    let name ← functionName declLoc dd
    let ps ← paramsOf ctx declLoc params
    pure (name, ret, ps)
  | _ => unsupportedAt "Declarator" declLoc "not a function definition"

/-! ## Expressions -/

private def hexDigitValue (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + (c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then some (10 + (c.toNat - 'A'.toNat))
  else none

private def parseHex (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else
    cs.foldl (fun acc c =>
      match acc with
      | none => none
      | some a => (hexDigitValue c).map (fun d => a * 16 + d)) (some 0)

private def parseDecimal (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else if cs.all (fun c => c.isDigit) then
    some (cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)
  else none

private def integerLiteral (loc : CerbLocation.Loc) (text : String) :
    Except TranslateError UExpr :=
  match text.toList with
  | '0' :: x :: rest =>
    if x = 'x' || x = 'X' then
      match parseHex rest with
      | some n => pure (.hexNum n)
      | none => unsupportedAt "CabsEconst" loc "malformed hexadecimal literal"
    else
      unsupportedAt "CabsEconst" loc "an octal literal is outside the source subset"
  | cs =>
    match parseDecimal cs with
    | some n => pure (.num n)
    | none => unsupportedAt "CabsEconst" loc "malformed decimal literal"

/-- The value of a standard single-character escape sequence. -/
private def charEscapeValue : Char → Option Nat
  | 'n' => some 10
  | 't' => some 9
  | 'r' => some 13
  | '0' => some 0
  | '\\' => some 92
  | '\'' => some 39
  | '"' => some 34
  | 'a' => some 7
  | 'b' => some 8
  | 'f' => some 12
  | 'v' => some 11
  | '?' => some 63
  | _ => none

/-- The value of a character constant's undecoded body: one basic ASCII
character or one standard escape sequence, and nothing else. -/
private def charValue (body : String) : Option Nat :=
  match body.toList with
  | [c] => if c.toNat < 128 && c ≠ '\\' && c ≠ '\'' then some c.toNat else none
  | ['\\', c] => charEscapeValue c
  | _ => none

/-- The bytes of a string literal: its `s_char` chunks decoded with the
character-constant rules. A non-empty encoding prefix is refused. -/
private def stringBytes (loc : CerbLocation.Loc) (lit : cabs_string_literal) :
    Except TranslateError (List UExpr) :=
  match lit.1 with
  | some _ => unsupportedAt "CabsEstring" loc "a prefixed string literal"
  | none =>
    (lit.2.foldl (fun acc c => acc ++ c.2) []).mapM (fun body =>
      match charValue body with
      | some v => pure (.num v)
      | none => unsupportedAt "CabsEstring" loc
          "a non-standard character in a string literal")

/-- A string literal in call-argument position: a hoisted local byte array with
its terminating NUL, and the address of its first element. -/
private def translateStringArg (loc : CerbLocation.Loc)
    (lit : cabs_string_literal) :
    Except TranslateError (List UStmt × UExpr) := do
  let bytes ← stringBytes loc lit
  let (_, line, col) := posOf loc
  let name := s!"@str:{line}:{col}"
  pure ([.declArray name .u8 (bytes.length + 1) (some (bytes ++ [.num 0]))],
    .addrOfIndex (.var name) (.num 0))

/-- The `STy` a cast's type name denotes: its specifiers after qualifiers are
dropped, then at most one pointer level. The type name itself carries no
location, so a refusal is reported at the enclosing cast. -/
private def typeNameType (ctx : TransCtx) (loc : CerbLocation.Loc) :
    type_name → Except TranslateError STy
  | .Type_name attrs specs quals aligns abs =>
    if hasAttrs attrs then
      unsupportedAt "Attrs" loc "type-name attribute"
    else
      match aligns with
      | a :: _ => unsupportedAt (alignConstruct a) loc "alignment specifier"
      | [] =>
        match quals.find? (fun q => q == .Q_Atomic) with
        | some _ => unsupportedAt "Q_Atomic" loc "Q_Atomic"
        | none => do
          let base ← specType ctx specs loc
          match abs with
          | none => pure base
          | some (.AbsDecl_pointer p) => pointerType loc base (some p)
          | some (.AbsDecl_direct _ _) =>
            unsupportedAt "AbsDecl_direct" loc "abstract declarator"

/-- `sizeof t`: the type is resolved and `void` is refused. -/
private def sizeofTypeExpr (ctx : TransCtx) (loc : CerbLocation.Loc)
    (tn : type_name) : Except TranslateError UExpr := do
  let t ← typeNameType ctx loc tn
  if t = .void then unsupportedAt "CabsEsizeof_type" loc "sizeof of void"
  else pure (.sizeofType t)

/-- `_Alignof t`: the type is resolved and `void` is refused. -/
private def alignofTypeExpr (ctx : TransCtx) (loc : CerbLocation.Loc)
    (tn : type_name) : Except TranslateError UExpr := do
  let t ← typeNameType ctx loc tn
  if t = .void then unsupportedAt "CabsEalignof" loc "_Alignof of void"
  else pure (.alignofType t)

/-- `offsetof(t, field)`: the base must be a registered struct, the entry must
pass `layoutOK`, the field must be in the registry, and the base's size and
alignment must match the entry. -/
private def offsetofExpr (ctx : TransCtx) (loc : CerbLocation.Loc) (t : STy)
    (fname : String) : Except TranslateError UExpr :=
  match t with
  | .struct name size align =>
    match ctx.layout name with
    | some (rSize, rAlign, fields) =>
      match layoutError? name rSize rAlign fields with
      | some msg => unsupportedAt "TSpec_struct" loc msg
      | none =>
        if size = rSize && align = rAlign then
          match fieldOf? fields fname with
          | some (off, _) => pure (.offsetofField t fname off)
          | none => unsupportedAt "CabsEoffsetof" loc
              s!"offsetof of field {fname} in struct {name} is outside the layout registry"
        else unsupportedAt "TSpec_struct" loc
          s!"struct {name} layout size {size} align {align} disagrees with registry size {rSize} align {rAlign}"
    | none => unsupportedAt "TSpec_struct" loc
        s!"struct {name} is outside the layout registry"
  | _ => unsupportedAt "CabsEoffsetof" loc "offsetof of a non-struct type"

/-- The read form of an lvalue: the expression that loads the object the
lvalue names. -/
private def lvalueRead (lv : ULValue) : UExpr :=
  match lv with
  | .var x => .var x
  | .index a i => .index a i
  | .field base fname => .fieldLoad base fname

/-- The excluded-context detail when value-position post-increment is not
admitted here, or `none` when it is admitted. -/
private abbrev PostCtx := Option String

private def loopCondPostDetail : String :=
  "post-increment in a loop condition (while/do/for) is outside the admitted expression subset"

private def shortCircuitPostDetail : String :=
  "post-increment in a short-circuit right operand (&&/||) is outside the admitted expression subset"

private def conditionalArmPostDetail : String :=
  "post-increment in a conditional arm (?:) is outside the admitted expression subset"

private def sizeofPostDetail : String :=
  "post-increment in a sizeof operand is outside the admitted expression subset"

private def nestedLValuePostDetail : String :=
  "post-increment nested in an lvalue subexpression is outside the admitted expression subset"

private def staticAssertPostDetail : String :=
  "post-increment in a static assertion condition is outside the admitted expression subset"

private def dotMemberDetail : String :=
  "dot member access is outside the admitted source subset"

private def arraySizePostDetail : String :=
  "post-increment in an array size expression is outside the admitted expression subset"

/-- Keep an already-excluded context's detail; otherwise exclude with the
given detail. -/
private def excludePost (detail : String) : PostCtx → PostCtx
  | some d => some d
  | none => some detail


/-- Translate one expression of the admitted subset, returning the statements
its lowerings hoist before the expression. Hoists propagate left-to-right; a
value-position post-increment is admitted in unconditionally evaluated
contexts and lowered to existing untyped statement forms with a fresh
`@post:<line>:<col>` temporary. -/
private def translateExpr (ctx : TransCtx) (post : PostCtx) :
    cabs_expression → Except TranslateError (List UStmt × UExpr)
  | .CabsExpression loc e =>
    match e with
    | .CabsEident id => pure ([], .var (idName id))
    | .CabsEconst c =>
      match c with
      | .CabsInteger_const (text, suffix) =>
        match suffix with
        | some _ => unsupportedAt "CabsEconst" loc "suffixed integer literal"
        | none => do
          let u ← integerLiteral loc text
          pure ([], u)
      | .CabsCharacter_const (pref, body) =>
        match pref with
        | some _ => unsupportedAt "CabsCharacter_const" loc
            "a prefixed character constant"
        | none =>
          match charValue body with
          | some v => pure ([], .num v)
          | none => unsupportedAt "CabsCharacter_const" loc
              "a multi-character or non-standard character constant"
      | other =>
        unsupportedAt (constantConstruct other) loc
          "a non-integer constant is outside the source subset"
    | .CabsEsubscript a i => do
      let (ha, a') ← translateExpr ctx post a
      let (hi, i') ← translateExpr ctx post i
      pure (ha ++ hi, .index a' i')
    | .CabsEunary op a =>
      match op with
      | .CabsPlus => translateExpr ctx post a
      | .CabsMinus => do
        let (h, a') ← translateExpr ctx post a
        pure (h, .un .neg a')
      | .CabsNot => do
        let (h, a') ← translateExpr ctx post a
        pure (h, .un .not a')
      | .CabsAddress =>
        match a with
        | .CabsExpression _ (.CabsEsubscript b i) => do
          let (hb, b') ← translateExpr ctx post b
          let (hi, i') ← translateExpr ctx post i
          pure (hb ++ hi, .addrOfIndex b' i')
        | .CabsExpression _ (.CabsEmemberofptr base id) => do
          let (hb, b') ← translateExpr ctx post base
          pure (hb, .addrOfField b' (idName id))
        | .CabsExpression mloc (.CabsEmemberof _ _) =>
          unsupportedAt "CabsEmemberof" mloc dotMemberDetail
        | _ => unsupportedAt (unaryConstruct op) loc "address-of operand"
      | _ => unsupportedAt (unaryConstruct op) loc "unary operator"
    | .CabsEcast tn a => do
      let t ← typeNameType ctx loc tn
      let (h, a') ← translateExpr ctx post a
      pure (h, .cast a' t)
    | .CabsEbinary op a b => do
      let (ha, a') ← translateExpr ctx post a
      let bPost :=
        match op with
        | .CabsAnd | .CabsOr => excludePost shortCircuitPostDetail post
        | _ => post
      let (hb, b') ← translateExpr ctx bPost b
      match op with
      | .CabsMul => pure (ha ++ hb, .arith .mul a' b')
      | .CabsDiv => pure (ha ++ hb, .arith .div a' b')
      | .CabsMod => pure (ha ++ hb, .arith .mod a' b')
      | .CabsAdd => pure (ha ++ hb, .arith .add a' b')
      | .CabsSub => pure (ha ++ hb, .arith .sub a' b')
      | .CabsShl => pure (ha ++ hb, .shift .shl a' b')
      | .CabsShr => pure (ha ++ hb, .shift .shr a' b')
      | .CabsLt => pure (ha ++ hb, .cmp .lt a' b')
      | .CabsGt => pure (ha ++ hb, .cmp .gt a' b')
      | .CabsLe => pure (ha ++ hb, .cmp .le a' b')
      | .CabsGe => pure (ha ++ hb, .cmp .ge a' b')
      | .CabsEq => pure (ha ++ hb, .cmp .eq a' b')
      | .CabsNe => pure (ha ++ hb, .cmp .ne a' b')
      | .CabsBand => pure (ha ++ hb, .arith .band a' b')
      | .CabsBxor => pure (ha ++ hb, .arith .bxor a' b')
      | .CabsBor => pure (ha ++ hb, .arith .bor a' b')
      | .CabsAnd => pure (ha ++ hb, .land a' b')
      | .CabsOr => pure (ha ++ hb, .lor a' b')
    | .CabsEcond c a b => do
      let (hc, c') ← translateExpr ctx post c
      let armPost := excludePost conditionalArmPostDetail post
      let (ha, a') ← translateExpr ctx armPost a
      let (hb, b') ← translateExpr ctx armPost b
      pure (hc ++ ha ++ hb, .cond c' a' b')
    | .CabsEsizeof_type tn => do
      let u ← sizeofTypeExpr ctx loc tn
      pure ([], u)
    | .CabsEsizeof_expr e => do
      let (h, e') ← translateExpr ctx (excludePost sizeofPostDetail post) e
      pure (h, .sizeofExpr e')
    | .CabsEalignof tn => do
      let u ← alignofTypeExpr ctx loc tn
      pure ([], u)
    | .CabsEoffsetof tn id => do
      let t ← typeNameType ctx loc tn
      let u ← offsetofExpr ctx loc t (idName id)
      pure ([], u)
    | .CabsEmemberofptr base id => do
      let (hb, b') ← translateExpr ctx post base
      pure (hb, .fieldLoad b' (idName id))
    | .CabsEmemberof _ _ => unsupportedAt "CabsEmemberof" loc dotMemberDetail
    | .CabsEpostincr lv =>
      match post with
      | some detail => unsupportedAt "CabsEpostincr" loc detail
      | none => do
        let nested := some nestedLValuePostDetail
        let (lvHoists, lv') ←
          match lv with
          | .CabsExpression lloc le =>
            match le with
            | .CabsEident id => pure ([], .var (idName id))
            | .CabsEsubscript a i => do
              let (ha, a') ← translateExpr ctx nested a
              let (hi, i') ← translateExpr ctx nested i
              pure (ha ++ hi, .index a' i')
            | .CabsEmemberofptr base id => do
              let (hb, b') ← translateExpr ctx nested base
              pure (hb, .field b' (idName id))
            | .CabsEmemberof _ _ =>
              unsupportedAt "CabsEmemberof" lloc dotMemberDetail
            | other =>
              unsupportedAt (refusedExprConstruct other) lloc "assignment target"
        let lvTy ←
          match inferLValueWith ctx.layout ctx.locals lv' with
          | .ok s => pure s.ty
          | .error msg =>
            .error (errorAt .typeError "CabsEpostincr" loc
              s!"post-increment operand: {msg}")
        let (_, line, col) := posOf loc
        let tmp := s!"@post:{line}:{col}"
        pure (lvHoists ++
          [.decl tmp lvTy (lvalueRead lv'),
            .assignOp .add lv' (.num 1)],
          .var tmp)
    | other => unsupportedAt (refusedExprConstruct other) loc "expression form"

/-- An assignment target: a variable, an indexed element, or a field. The
index/base expressions are translated with the supplied post-increment context
and their hoists propagate left-to-right. -/
private def translateLValue (ctx : TransCtx) (post : PostCtx) :
    cabs_expression → Except TranslateError (List UStmt × ULValue)
  | .CabsExpression loc e =>
    match e with
    | .CabsEident id => pure ([], .var (idName id))
    | .CabsEsubscript a i => do
      let (ha, a') ← translateExpr ctx post a
      let (hi, i') ← translateExpr ctx post i
      pure (ha ++ hi, .index a' i')
    | .CabsEmemberofptr base id => do
      let (hb, b') ← translateExpr ctx post base
      pure (hb, .field b' (idName id))
    | .CabsEmemberof _ _ => unsupportedAt "CabsEmemberof" loc dotMemberDetail
    | other => unsupportedAt (refusedExprConstruct other) loc "assignment target"

/-- The statements of a list, joined by `seq`. -/
private def seqOf : List UStmt → UStmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (seqOf rest)

/-- A statement list emitted as one statement: a block when the list hoists a
declaration alongside its core statement, the bare statement otherwise. -/
private def wrapHoists : List UStmt → UStmt
  | [] => .skip
  | [s] => s
  | s :: rest => .block (seqOf (s :: rest))

/-- Whether a call's attribute list is empty. -/
private def noAttrs : Option attributes → Bool
  | none => true
  | some a => !(hasAttrs a)

/-- A call's arguments: a string literal is lowered to a hoisted byte array;
every other argument is an ordinary expression. -/
private def translateCallArgs (ctx : TransCtx) (loc : CerbLocation.Loc) :
    List cabs_expression → Except TranslateError (List UStmt × List UExpr)
  | [] => pure ([], [])
  | a :: rest => do
    let (hoists, arg) ←
      match a with
      | .CabsExpression sloc (.CabsEstring lit) => translateStringArg sloc lit
      | _ => translateExpr ctx none a
    let (hoists', args') ← translateCallArgs ctx loc rest
    pure (hoists ++ hoists', arg :: args')

/-- Whether a call to `name` is lowered to an extern call: a name in the frozen
library table, or a name registered in the supplied extern registry when one
is present. -/
private def isExternCall (ctx : TransCtx) (name : String) : Bool :=
  (libSig name).isSome ||
    match ctx.extern with
    | some R => (R.lookup name).isSome
    | none => false

/-- A call statement whose result is discarded: the hoisted declarations of its
arguments followed by the call, dispatched on the library table and the
optional extern registry. -/
private def translateCall (ctx : TransCtx) (loc : CerbLocation.Loc)
    (f : cabs_expression) (args : List cabs_expression) :
    Except TranslateError (List UStmt) :=
  match f with
  | .CabsExpression _ (.CabsEident id) =>
    let name := idName id
    if isExternCall ctx name then do
      let (hoists, args') ← translateCallArgs ctx loc args
      pure (hoists ++ [.externCall name args' none])
    else do
      let (hoists, args') ← translateCallArgs ctx loc args
      pure (hoists ++ [.call name args' none])
  | _ => unsupportedAt "CabsEcall" loc "call callee"

/-- A call statement that stores its result in a local. -/
private def translateCallDest (ctx : TransCtx) (loc : CerbLocation.Loc)
    (lhs f : cabs_expression) (args : List cabs_expression) :
    Except TranslateError (List UStmt) :=
  match lhs, f with
  | .CabsExpression mloc (.CabsEmemberof _ _), _ =>
    unsupportedAt "CabsEmemberof" mloc dotMemberDetail
  | .CabsExpression _ (.CabsEident x), .CabsExpression _ (.CabsEident fy) =>
    let name := idName fy
    if isExternCall ctx name then do
      let (hoists, args') ← translateCallArgs ctx loc args
      pure (hoists ++ [.externCall name args' (some (idName x))])
    else do
      let (hoists, args') ← translateCallArgs ctx loc args
      pure (hoists ++ [.call name args' (some (idName x))])
  | _, _ => unsupportedAt "CabsEassign" loc "call destination"

/-- A condition that is wholly a library call with a scalar result, hoisted to a
fresh local: the argument declarations, the destination's uninitialized local,
and the call storing into it. Under a registry, a registry-only name resolves
through `resolveTypedCall`; resolution failure is a type error at the call. -/
private def hoistIfCall (ctx : TransCtx) (c : cabs_expression) :
    Except TranslateError (Option (UExpr × List UStmt)) :=
  match c with
  | .CabsExpression cloc (.CabsEcall f args attrs) =>
    match f with
    | .CabsExpression _ (.CabsEident id) =>
      let name := idName id
      let hoistScalar (ret : STy) : Except TranslateError (Option (UExpr × List UStmt)) :=
        if noAttrs attrs && ret.isScalar then do
          let (hoists, args') ← translateCallArgs ctx cloc args
          let (_, line, col) := posOf cloc
          let tmp := s!"@{name}:{line}:{col}"
          pure (some (.var tmp,
            hoists ++ [.declUninit tmp ret,
              .externCall name args' (some tmp)]))
        else pure none
      match libSig name with
      | some (_, ret) => hoistScalar ret
      | none =>
        match ctx.extern with
        | none => pure none
        | some R =>
          match R.lookup name with
          | none => pure none
          | some _ =>
            match resolveTypedCall R name with
            | .ok (_, ret) => hoistScalar ret
            | .error e =>
              .error (errorAt .typeError "resolveTypedCall" cloc e.message)
    | _ => pure none
  | _ => pure none

/-- An `if` condition and the declarations its hoist introduces, if any. -/
private def translateIfHead (ctx : TransCtx) (c : cabs_expression) :
    Except TranslateError (UExpr × List UStmt) := do
  match ← hoistIfCall ctx c with
  | some head => pure head
  | none => do
    let (hoists, c') ← translateExpr ctx none c
    pure (c', hoists)

/-- An expression statement: the call and assignment shapes the source admits. -/
private def translateExprStatement (ctx : TransCtx) (e : cabs_expression) :
    Except TranslateError UStmt :=
  match e with
  | .CabsExpression eloc e_ =>
    match e_ with
    | .CabsEcall f args attrs =>
      if noAttrs attrs then do
        let ss ← translateCall ctx eloc f args
        pure (wrapHoists ss)
      else unsupportedAt "Attrs" eloc "call attribute"
    | .CabsEassign .Assign lhs rhs =>
      match rhs with
      | .CabsExpression _ (.CabsEcall f args attrs) =>
        if noAttrs attrs then do
          let ss ← translateCallDest ctx eloc lhs f args
          pure (wrapHoists ss)
        else unsupportedAt "Attrs" eloc "call attribute"
      | _ => do
        let (hl, lv) ← translateLValue ctx none lhs
        let (hr, r) ← translateExpr ctx none rhs
        pure (wrapHoists (hl ++ hr ++ [.assign lv r]))
    | .CabsEassign .Assign_Add lhs rhs => do
      let (hl, lv) ← translateLValue ctx none lhs
      let (hr, r) ← translateExpr ctx none rhs
      pure (wrapHoists (hl ++ hr ++ [.assignOp .add lv r]))
    | .CabsEassign .Assign_Sub lhs rhs => do
      let (hl, lv) ← translateLValue ctx none lhs
      let (hr, r) ← translateExpr ctx none rhs
      pure (wrapHoists (hl ++ hr ++ [.assignOp .sub lv r]))
    | .CabsEpostincr lv => do
      let (hl, lv') ← translateLValue ctx (some nestedLValuePostDetail) lv
      pure (wrapHoists (hl ++ [.assignOp .add lv' (.num 1)]))
    | .CabsEpostdecr lv => do
      let (hl, lv') ← translateLValue ctx (some nestedLValuePostDetail) lv
      pure (wrapHoists (hl ++ [.assignOp .sub lv' (.num 1)]))
    | .CabsEassign _ _ _ => unsupportedAt "CabsEassign" eloc "assignment operator"
    | .CabsEmemberof _ _ => unsupportedAt "CabsEmemberof" eloc dotMemberDetail
    | .CabsEunary .CabsAddress (.CabsExpression mloc (.CabsEmemberof _ _)) =>
      unsupportedAt "CabsEmemberof" mloc dotMemberDetail
    | other => unsupportedAt (refusedExprConstruct other) eloc "expression statement"

/-! ## Statements -/

/-- Check a static assertion at translation time: its condition is translated,
inferred in the empty type environment, checked, and constant-folded. A true
condition emits no statement; a false or non-constant one is a type error at
the declaration's position. The message string is not translated. -/
private def checkStaticAssert (ctx : TransCtx)
    (loc : CerbLocation.Loc) (sa : static_assert_declaration) :
    Except TranslateError Unit :=
  match sa with
  | .Static_assert cond _ => do
    let (_, u) ← translateExpr ctx (some staticAssertPostDetail) cond
    let s ←
      match inferExprWith ctx.layout [] u with
      | .ok s => pure s
      | .error msg =>
        .error (errorAt .typeError "Declaration_static_assert" loc
          s!"static assertion condition: {msg}")
    if !checkExprWith ctx.layout [] s then
      .error (errorAt .typeError "Declaration_static_assert" loc
        "static assertion condition does not type-check")
    else if constTrue s then pure ()
    else .error (errorAt .typeError "Declaration_static_assert" loc
      "static assertion condition is false or not constant")

/-- The constant length of a local array declarator. A missing, asterisk,
non-constant or non-positive size is refused as `DDecl_array`. -/
private def arraySizeOf (ctx : TransCtx) (aloc : CerbLocation.Loc)
    (size : Option array_declarator_size) : Except TranslateError Nat :=
  match size with
  | none => unsupportedAt "DDecl_array" aloc "array size is not a constant expression"
  | some .ADeclSize_asterisk =>
    unsupportedAt "DDecl_array" aloc "array size is not a constant expression"
  | some (.ADeclSize_expression e) => do
    let (_, u) ← translateExpr ctx (some arraySizePostDetail) e
    let s ←
      match inferExprWith ctx.layout [] u with
      | .ok s => pure s
      | .error _ =>
        unsupportedAt "DDecl_array" aloc "array size is not a constant expression"
    match checkExprWith ctx.layout [] s, constEval s with
    | true, some v =>
      if 0 < v then pure v.toNat
      else unsupportedAt "DDecl_array" aloc "array size is not positive"
    | _, _ =>
      unsupportedAt "DDecl_array" aloc "array size is not a constant expression"

/-- A local array declarator: one dimension, a plain identifier, an optional
initializer, and a positive constant size. The base type is the element type. -/
private def arrayBinding (ctx : TransCtx) (base : STy)
    (declLoc : CerbLocation.Loc) (dcl : declarator) :
    Except TranslateError (String × STy × Nat) :=
  match dcl with
  | .Declarator none (.DDecl_array inner (.ADecl aloc attrs quals isStatic size)) =>
    if hasAttrs attrs then
      unsupportedAt "Attrs" aloc "array declarator attribute"
    else if !quals.isEmpty then
      unsupportedAt "DDecl_array" aloc "qualified array declarator"
    else if isStatic then
      unsupportedAt "DDecl_array" aloc "static array declarator"
    else
      match inner with
      | .DDecl_identifier iattrs id =>
        if hasAttrs iattrs then unsupportedAt "Attrs" aloc "declarator attribute"
        else do
          let n ← arraySizeOf ctx aloc size
          pure (idName id, base, n)
      | _ => unsupportedAt "DDecl_array" aloc "multi-dimensional array declarator"
  | _ => unsupportedAt "DDecl_array" declLoc "array declarator"

/-- A declaration with hoisted initializer temporaries: the prelude is
sequenced before the outward declaration in the enclosing block sequence, so
the declared name stays visible after the statement while the hoist stays in
the same block's scope. -/
private def declWithHoists (hoists : List UStmt) (decl : UStmt) : UStmt :=
  if hoists.isEmpty then decl
  else .seq (seqOf hoists) decl

/-- One initialized declarator of a block declaration: a scalar object with or
without an initializer, or a local array with a braced initializer. The
returned context extends the local type environment with the declared name. -/
private def translateInit (ctx : TransCtx) (base : STy)
    (iloc : CerbLocation.Loc) (dcl : declarator) (init : Option initializer_) :
    Except TranslateError (UStmt × TransCtx) :=
  match dcl with
  | .Declarator none (.DDecl_array _ _) => do
    let (name, elem, n) ← arrayBinding ctx base iloc dcl
    let ctx' := { ctx with locals := (name, .array elem n) :: ctx.locals }
    match init with
    | none => pure (.declArray name elem n none, ctx')
    | some (.Init_expr _) =>
      unsupportedAt "Init_expr" iloc
        "an array initializer must be a braced list"
    | some (.Init_list llist entries) => do
      if !elem.isIntegral then
        unsupportedAt "Init_list" llist "an array element type is not integral"
      if entries.length > n then
        unsupportedAt "Init_list" llist "too many array initializers"
      let pairs ← entries.mapM (fun entry =>
        match entry with
        | (none, .Init_expr e) => translateExpr ctx none e
        | (some _, _) =>
          unsupportedAt "Init_list" llist "designated array initializer"
        | (none, .Init_list _ _) =>
          unsupportedAt "Init_list" llist "nested array initializer list")
      let hoists := pairs.foldl (fun acc p => acc ++ p.1) []
      let xs := pairs.map (·.2)
      pure (declWithHoists hoists (.declArray name elem n (some xs)), ctx')
  | _ => do
    let (name, t) ← declaratorBinding ctx base iloc dcl
    let ctx' := { ctx with locals := (name, t) :: ctx.locals }
    match t with
    | .struct _ _ _ =>
      unsupportedAt "Declaration_base" iloc "a struct-typed object declaration"
    | _ =>
      match init with
      | none => pure (.declUninit name t, ctx')
      | some (.Init_expr e) => do
        let (hoists, e') ← translateExpr ctx none e
        pure (declWithHoists hoists (.decl name t e'), ctx')
      | some (.Init_list loc entries) =>
        match entries with
        | [(none, .Init_expr e)] => do
          let (hoists, e') ← translateExpr ctx none e
          pure (declWithHoists hoists (.decl name t e'), ctx')
        | _ =>
          unsupportedAt "Init_list" loc
            "a scalar initializer list must have exactly one expression"

/-- The declarations of one block declaration statement, in order, threading
the local type environment through them. -/
private def translateInits (ctx : TransCtx) (base : STy) :
    List init_declarator → Except TranslateError (List UStmt × TransCtx)
  | [] => pure ([], ctx)
  | .InitDecl iloc dcl init :: rest => do
    let (head, ctx₁) ← translateInit ctx base iloc dcl init
    let (tail, ctx₂) ← translateInits ctx₁ base rest
    pure (head :: tail, ctx₂)

private def translateDecl (ctx : TransCtx) (loc : CerbLocation.Loc)
    (d : cabs_declaration) : Except TranslateError (UStmt × TransCtx) :=
  match d with
  | .Declaration_base attrs specs ids =>
    if hasAttrs attrs then
      unsupportedAt "Attrs" loc "declaration attribute"
    else
      match specs.storage_classes with
      | sc :: _ =>
        unsupportedAt (storageConstruct sc) loc
          "a storage class in a block declaration"
      | [] =>
        if ids.isEmpty then
          unsupportedAt "Declaration_base" loc "empty declarator list"
        else do
          let base ← baseTypeOf ctx specs loc
          let (ss, ctx') ← translateInits ctx base ids
          pure (seqOf ss, ctx')
  | .Declaration_static_assert sa => do
    checkStaticAssert ctx loc sa
    pure (.skip, ctx)
  | .Declaration_attribute _ =>
    unsupportedAt "Declaration_attribute" loc "attribute declaration"

/-- A `for` initializer expression: a plain assignment of an lvalue. -/
private def translateForInitExpr (ctx : TransCtx)
    (e : cabs_expression) : Except TranslateError UStmt :=
  match e with
  | .CabsExpression _ (.CabsEassign .Assign lhs rhs) => do
    let (hl, lv) ← translateLValue ctx none lhs
    let (hr, r) ← translateExpr ctx none rhs
    pure (wrapHoists (hl ++ hr ++ [.assign lv r]))
  | .CabsExpression eloc _ =>
    unsupportedAt "CabsSfor" eloc "for-clause initializer"

/-- A `for` update expression: a post-increment of an lvalue. -/
private def translateForUpdateExpr (ctx : TransCtx)
    (e : cabs_expression) : Except TranslateError UStmt :=
  match e with
  | .CabsExpression _ (.CabsEpostincr lv) => do
    let (hl, lv') ← translateLValue ctx (some nestedLValuePostDetail) lv
    pure (wrapHoists (hl ++ [.assignOp .add lv' (.num 1)]))
  | .CabsExpression _ (.CabsEcomma a b) => do
    let a' ← translateForUpdateExpr ctx a
    let b' ← translateForUpdateExpr ctx b
    pure (.seq a' b')
  | .CabsExpression eloc _ =>
    unsupportedAt "CabsSfor" eloc "for-clause update"

/-- Translate a `for` initializer: a plain assignment of an lvalue. -/
private def translateForInit (ctx : TransCtx)
    (init : Option for_clause) : Except TranslateError (Option UStmt) :=
  match init with
  | none => pure none
  | some (.FC_expr e) => do
    let s ← translateForInitExpr ctx e
    pure (some s)
  | some (.FC_decl dloc _) =>
    unsupportedAt "CabsSfor" dloc "for initializer declaration"

/-- Translate a `for` update: a post-increment of an lvalue. -/
private def translateForPost (ctx : TransCtx)
    (post : Option cabs_expression) : Except TranslateError (Option UStmt) :=
  match post with
  | none => pure none
  | some e => do
    let s ← translateForUpdateExpr ctx e
    pure (some s)

/-- Whether a statement list is a block whose direct children include an object
declaration; such a block must be emitted as a `.block` so its names are scoped
to it. A static-assert-only block has no such declaration and flattens. -/
private def hasDirectObjectDecl : List cabs_statement → Bool
  | [] => false
  | .CabsStatement _ _ (.CabsSdecl (.Declaration_base _ _ (_ :: _))) :: _ => true
  | _ :: rest => hasDirectObjectDecl rest

/-- The return type of a library or extern-registry call: the frozen `libSig`
result when the name is in that table, otherwise the supplied registry's entry
result. -/
private def externReturnType? (ctx : TransCtx) (name : String) : Option STy :=
  match libSig name with
  | some (_, ret) => some ret
  | none =>
    match ctx.extern with
    | some R => (R.lookup name).map (fun e => e.contract.result)
    | none => none

/-- The return type of a program function the unit defines, from the prepass
over the external declarations. -/
private def programReturnType? (ctx : TransCtx) (name : String) : Option STy :=
  (ctx.funcReturns.find? (fun p => p.1 = name)).map (·.2)

/-- A `return` expression: a direct call to an identifier is lowered to
existing untyped statement forms with its argument hoists around it. A
non-void result is bound by a fresh scoped temporary `@ret:<callee>:<line>:<col>`
and returned; a void result is the call followed by a value-less return. An
undefined or prototype-only program callee stays refused as `CabsEcall`, a
non-identifier callee as `CabsEcall`, and call attributes as `Attrs`. -/
private def translateReturnExpr (ctx : TransCtx) (e : cabs_expression) :
    Except TranslateError UStmt :=
  match e with
  | .CabsExpression cloc (.CabsEcall f args attrs) =>
    match f with
    | .CabsExpression _ (.CabsEident id) =>
      if noAttrs attrs then do
        let name := idName id
        let ret : STy ←
          match externReturnType? ctx name with
          | some t => pure t
          | none =>
            match programReturnType? ctx name with
            | some t => pure t
            | none =>
              unsupportedAt "CabsEcall" cloc
                s!"return call to undefined function {name}"
        let (hoists, args') ← translateCallArgs ctx cloc args
        let callStmt (dest : Option VarName) : UStmt :=
          if isExternCall ctx name then .externCall name args' dest
          else .call name args' dest
        if ret = .void then
          pure (wrapHoists (hoists ++ [callStmt none, .ret none]))
        else
          let (_, line, col) := posOf cloc
          let tmp := s!"@ret:{name}:{line}:{col}"
          pure (wrapHoists (hoists ++
            [.declUninit tmp ret, callStmt (some tmp),
              .ret (some (.var tmp))]))
      else unsupportedAt "Attrs" cloc "call attribute"
    | _ => unsupportedAt "CabsEcall" cloc "call callee"
  | _ => do
    let (hoists, e') ← translateExpr ctx none e
    pure (wrapHoists (hoists ++ [.ret (some e')]))

mutual
  /-- Translate a block's statements in order, threading the local type
  environment through declarations. The caller restores the enclosing
  environment at block exit. -/
  private def translateStmtList (ctx : TransCtx) :
      List cabs_statement → Except TranslateError (List UStmt × TransCtx)
    | [] => pure ([], ctx)
    | s :: rest => do
      let (u, ctx₁) ← translateStmt ctx true s
      let (us, ctx₂) ← translateStmtList ctx₁ rest
      pure (u :: us, ctx₂)

  /-- Translate one statement, returning the local type environment after it:
  only a top-level declaration extends the environment, and a compound block
  restores its enclosing environment as it exits. -/
  private def translateStmt (ctx : TransCtx) (top : Bool) :
      cabs_statement → Except TranslateError (UStmt × TransCtx)
    | .CabsStatement loc attrs body =>
      if hasAttrs attrs then
        unsupportedAt "Attrs" loc "statement attribute"
      else
        match body with
        | .CabsSblock ss => do
          let (ss', _) ← translateStmtList ctx ss
          let body' := seqOf ss'
          let stmt := if hasDirectObjectDecl ss then .block body' else body'
          pure (stmt, ctx)
        | .CabsSnull => pure (.skip, ctx)
        | .CabsSexpr e => do
          let s ← translateExprStatement ctx e
          pure (s, ctx)
        | .CabsSif c t none => do
          let (c', hoists) ← translateIfHead ctx c
          let (t', _) ← translateStmt ctx false t
          pure (wrapHoists (hoists ++ [.ite c' t' .skip]), ctx)
        | .CabsSif c t (some e) => do
          let (c', hoists) ← translateIfHead ctx c
          let (t', _) ← translateStmt ctx false t
          let (e', _) ← translateStmt ctx false e
          pure (wrapHoists (hoists ++ [.ite c' t' e']), ctx)
        | .CabsSwhile c b => do
          let (hc, c') ← translateExpr ctx (some loopCondPostDetail) c
          let (b', _) ← translateStmt ctx false b
          pure (wrapHoists (hc ++ [.loop c' b']), ctx)
        | .CabsSdo c b => do
          let (hc, c') ← translateExpr ctx (some loopCondPostDetail) c
          let (b', _) ← translateStmt ctx false b
          pure (wrapHoists (hc ++ [.doWhile b' c']), ctx)
        | .CabsSfor init cond post b => do
          let (hc, c') ←
            match cond with
            | none => unsupportedAt "CabsSfor" loc "for statement without a condition"
            | some c => translateExpr ctx (some loopCondPostDetail) c
          let init' ← translateForInit ctx init
          let post' ← translateForPost ctx post
          let (b', _) ← translateStmt ctx false b
          pure (wrapHoists (hc ++ [UStmt.forLoop init' c' post' b']), ctx)
        | .CabsSreturn none => pure (.ret none, ctx)
        | .CabsSreturn (some e) => do
          let s ← translateReturnExpr ctx e
          pure (s, ctx)
        | .CabsSdecl d =>
          if top then do
            let (s, ctx') ← translateDecl ctx loc d
            pure (s, ctx')
          else unsupportedAt "CabsSdecl" loc "declaration inside a nested statement"
        | other => unsupportedAt (stmtConstruct other) loc "statement form"
end

/-- A function body, whose direct declarations are at the body's top level. -/
private def translateBody (ctx : TransCtx) :
    cabs_statement → Except TranslateError UStmt
  | .CabsStatement loc attrs body =>
    if hasAttrs attrs then
      unsupportedAt "Attrs" loc "function-body attribute"
    else
      match body with
      | .CabsSblock ss => do
        let (ss', _) ← translateStmtList ctx ss
        pure (seqOf ss')
      | other =>
        unsupportedAt (stmtConstruct other) loc
          "a function body is not a compound statement"

/-- Whether a statement's right spine ends in a value-less `return`. A `void`
body whose last statement is not such a return faults `fellOffEnd` at the body
boundary, so the reader's fall-off normalization is observable here. -/
private def endsWithRetNone : UStmt → Bool
  | .ret none => true
  | .seq _ b => endsWithRetNone b
  | .block body => endsWithRetNone body
  | _ => false

/-- A `void` function body normalized to end in `.ret none`: an empty body
becomes `.ret none` and a non-empty body whose right spine does not already end
in `.ret none` is wrapped as `.seq body (.ret none)`. -/
private def normalizeVoidBody (body : UStmt) : UStmt :=
  if endsWithRetNone body then body
  else
    match body with
    | .skip => .ret none
    | _ => .seq body (.ret none)

/-! ## External declarations -/

/-- A function definition paired with its position, for error reporting. -/
private structure FuncAt where
  loc : CerbLocation.Loc
  fn : UFunc

private def translateTypedefs (ctx : TransCtx) (specs : specifiers) :
    List init_declarator → Except TranslateError (List TypedefEntry)
  | [] => pure []
  | .InitDecl iloc dcl init :: rest => do
    let name ←
      match declaratorName dcl with
      | some n => pure n
      | none => unsupportedAt "Declarator" iloc "typedef without a declared name"
    let entry ←
      match init with
      | some (.Init_list _ _) =>
        unsupportedAt "Init_list" iloc "typedef with an initializer"
      | some _ =>
        unsupportedAt "Init_expr" iloc "typedef with an initializer"
      | none =>
        match specType ctx specs.type_specifiers iloc with
        | .error e => pure (name, none, reasonOf e)
        | .ok base =>
          match declaratorBinding ctx base iloc dcl with
          | .error e => pure (name, none, reasonOf e)
          | .ok (_, t) => pure (name, some t, "")
    let entries ← translateTypedefs ctx specs rest
    pure (entry :: entries)

private def translateFunDef (ctx : TransCtx) :
    function_definition → Except TranslateError FuncAt
  | .FunDef loc attrs specs dcl body =>
    if hasAttrs attrs then
      unsupportedAt "Attrs" loc "function attribute"
    else
      match specs.storage_classes.find?
          (fun s => !(s == .SC_static || s == .SC_extern)) with
      | some sc =>
        unsupportedAt (storageConstruct sc) loc
          "storage class on a function definition"
      | none => do
        let base ← baseTypeOf ctx specs loc
        let (name, ret, params) ← functionShape ctx base loc dcl
        let body' ← translateBody { ctx with locals := params } body
        let body'' :=
          if ret = .void then normalizeVoidBody body' else body'
        pure { loc := loc,
               fn := { name := name, ret := ret, params := params, body := body'' } }

/-- The first function whose inference fails under the supplied registry, with
its definition position. -/
private def firstInferErrorWith (L : LayoutRegistry) (sigs : List FuncSig) :
    List FuncAt → Option (CerbLocation.Loc × String)
  | [] => none
  | f :: rest =>
    match inferFuncWith L sigs f.fn with
    | .error msg => some (f.loc, msg)
    | .ok _ => firstInferErrorWith L sigs rest

/-- The first function whose inference fails under the supplied layout and
extern contract registries, with its definition position. -/
private def firstInferErrorWithExtern (L : LayoutRegistry) (R : ExternRegistry)
    (sigs : List FuncSig) : List FuncAt → Option (CerbLocation.Loc × String)
  | [] => none
  | f :: rest =>
    match inferFuncWithExtern L R sigs f.fn with
    | .error msg => some (f.loc, msg)
    | .ok _ => firstInferErrorWithExtern L R sigs rest

private def translateExternal (ctx : TransCtx) :
    List external_declaration →
      Except TranslateError (TransCtx × List FuncAt)
  | [] => pure (ctx, [])
  | d :: rest =>
    match d with
    | .EDecl_func fd => do
      let f ← translateFunDef ctx fd
      let (ctx', fs) ← translateExternal ctx rest
      pure (ctx', f :: fs)
    | .EDecl_decl (.Declaration_base attrs specs ids) =>
      let loc := firstInitLoc ids
      if ids.isEmpty then
        unsupportedAt "Declaration_base" loc "empty declarator list"
      else if hasStorage specs.storage_classes .SC_typedef then
        if hasAttrs attrs then
          unsupportedAt "Attrs" loc "declaration attribute"
        else if hasAttrs specs.specifier_attributes then
          unsupportedAt "Attrs" loc "specifier attributes"
        else
          match specs.function_specifiers with
          | fs :: _ => unsupportedAt (funcSpecConstruct fs) loc "function specifier"
          | [] =>
            match specs.alignment_specifiers with
            | a :: _ => unsupportedAt (alignConstruct a) loc "alignment specifier"
            | [] =>
              match specs.type_qualifiers.find? (fun q => q == .Q_Atomic) with
              | some _ => unsupportedAt "Q_Atomic" loc "Q_Atomic"
              | none =>
                match specs.storage_classes.find?
                    (fun s => !(s == .SC_typedef)) with
                | some sc =>
                  unsupportedAt (storageConstruct sc) loc
                    "storage class on a typedef"
                | none => do
                  let entries ← translateTypedefs ctx specs ids
                  translateExternal { ctx with env := ctx.env ++ entries } rest
      else if ids.all isFunctionInit then
        translateExternal ctx rest
      else if hasStorage specs.storage_classes .SC_extern then
        translateExternal ctx rest
      else
        unsupportedAt "Declaration_base" loc "file-scope object definition"
    | .EDecl_decl (.Declaration_static_assert sa) => do
      checkStaticAssert ctx .unknown sa
      translateExternal ctx rest
    | .EDecl_decl (.Declaration_attribute _) =>
      unsupportedAt "Declaration_attribute" .unknown "attribute declaration"
    | .EDecl_magic (loc, _) =>
      unsupportedAt "EDecl_magic" loc "magic comment"
    | other =>
      unsupportedAt (externalConstruct other) .unknown "external declaration"

/-- The return types of the functions a unit defines, in declaration order,
for return-call lowering. A read-only prepass that mirrors the main walk's
typedef environment; prepass errors are ignored so the main walk keeps its
error order and diagnostics. -/
private partial def collectFuncReturns (ctx : TransCtx) :
    List external_declaration → List (String × STy)
  | [] => []
  | d :: rest =>
    match d with
    | .EDecl_func (.FunDef loc _attrs specs dcl _body) =>
      let found :=
        match baseTypeOf ctx specs loc with
        | .ok base =>
          match functionShape ctx base loc dcl with
          | .ok (name, ret, _) => [(name, ret)]
          | .error _ => []
        | .error _ => []
      found ++ collectFuncReturns ctx rest
    | .EDecl_decl (.Declaration_base _attrs specs ids) =>
      if hasStorage specs.storage_classes .SC_typedef then
        match translateTypedefs ctx specs ids with
        | .ok entries =>
          collectFuncReturns { ctx with env := ctx.env ++ entries } rest
        | .error _ => collectFuncReturns ctx rest
      else
        collectFuncReturns ctx rest
    | _ => collectFuncReturns ctx rest

/-! ## Entry point -/

/-- Translate one Cabs translation unit under an optional extern registry,
sharing every path with the legacy entry points when no registry is supplied. -/
private def translateUnitCore (L : LayoutRegistry) (extern? : Option ExternRegistry)
    (tu : translation_unit) : Except TranslateError Program := do
  let ds ←
    match tu with
    | .TUnit ds => pure ds
  let funcReturns := collectFuncReturns
    { layout := L, env := [], extern := extern? } ds
  let (_, fs) ← translateExternal
    { layout := L, env := [], extern := extern?, funcReturns := funcReturns } ds
  let us := fs.map (fun f => f.fn)
  let loc := match fs with
    | f :: _ => f.loc
    | [] => .unknown
  match extern? with
  | none =>
    match inferProgramWith L us with
    | .ok p =>
      if checkProgramWith L p then
        pure p
      else
        .error (errorAt .malformedUnit "checkProgram" loc
          "inferred program does not pass checkProgram")
    | .error msg =>
      let sigs := sigsOf us
      match firstInferErrorWith L sigs fs with
      | some (loc, m) => .error (errorAt .typeError "inferProgram" loc m)
      | none => .error (errorAt .typeError "inferProgram" .unknown msg)
  | some R =>
    match inferProgramWithExtern L R us with
    | .ok p =>
      match checkProgramWithExtern L R p with
      | .ok () => pure p
      | .error _ =>
        .error (errorAt .malformedUnit "checkProgram" loc
          "inferred program does not pass checkProgramWithExtern")
    | .error msg =>
      let sigs := sigsOf us
      match firstInferErrorWithExtern L R sigs fs with
      | some (loc, m) => .error (errorAt .typeError "inferProgram" loc m)
      | none => .error (errorAt .typeError "inferProgram" .unknown msg)

/-- Translate one Cabs translation unit to the typed source program of the
admitted subset under a supplied layout registry. The result is returned only
when the source checker accepts it at that registry. -/
def translateUnitWith (L : LayoutRegistry) (tu : translation_unit) :
    Except TranslateError Program :=
  translateUnitCore L none tu

/-- Translate one Cabs translation unit under a supplied layout registry and
extern contract registry. A call to a name the registry declares is lowered to
an `.externCall` and the result is returned only when the registry-aware source
checker accepts it. -/
def translateUnitWithExtern (L : LayoutRegistry) (R : ExternRegistry)
    (tu : translation_unit) : Except TranslateError Program :=
  translateUnitCore L (some R) tu

/-- Translate one Cabs translation unit to the typed source program of the
admitted subset at the shipped layout registry. The result is returned only
when the source checker accepts it. -/
def translateUnit (tu : translation_unit) : Except TranslateError Program :=
  translateUnitWith shippedRegistry tu

end Sealean.C.Frontend.Translate
