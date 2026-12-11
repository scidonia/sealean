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
one pointer level, decimal and hexadecimal integer literals, variables,
blocks, the null statement, declarations at a body's top level, and `return`.
This module maps every admitted declaration, signature, statement and
expression form. A form outside the subset is refused with a single
`unsupportedConstruct` error; the error names the construct only as
`"unsupported"` and carries the node's position.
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

/-- A refusal of a form outside the admitted subset. -/
private def unsupported {α : Type} (loc : CerbLocation.Loc)
    (detail : String := "") : Except TranslateError α :=
  .error (errorAt .unsupportedConstruct "unsupported" loc detail)

/-! ## Cabs helpers -/

private def idName : identifier → String
  | .Identifier _ s => s

private def attributeList : attributes → List attribute0
  | .Attrs xs => xs

private def hasAttrs (a : attributes) : Bool := !(attributeList a).isEmpty

private def hasAtomicQual : List cabs_type_qualifier → Bool
  | [] => false
  | .Q_Atomic :: _ => true
  | _ :: qs => hasAtomicQual qs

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

/-! ## Type specifiers -/

/-- The accumulated type specifiers of one declaration. -/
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
  name : Option identifier := none
  nameLoc : Option CerbLocation.Loc := none
  bad : Option (String × CerbLocation.Loc) := none
deriving Inhabited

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
  name := none
  nameLoc := none
  bad := none

private def SpecAcc.count (a : SpecAcc) : Nat :=
  a.signed + a.unsigned + a.long + a.short + a.int + a.char + a.void +
    a.float + a.double

private def addSpec (a : SpecAcc) : cabs_type_specifier → SpecAcc
  | .TSpec loc s =>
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
      | some _ => { a with bad := some ("a second typedef name", loc) }
    | .TSpec_Bool => { a with bad := some ("TSpec_Bool", loc) }
    | .TSpec_Complex => { a with bad := some ("TSpec_Complex", loc) }
    | .TSpec_Atomic _ => { a with bad := some ("TSpec_Atomic", loc) }
    | .TSpec_struct _ _ _ => { a with bad := some ("TSpec_struct", loc) }
    | .TSpec_union _ _ _ => { a with bad := some ("TSpec_union", loc) }
    | .TSpec_enum _ _ _ => { a with bad := some ("TSpec_enum", loc) }
    | .TSpec_typeof_expr _ => { a with bad := some ("TSpec_typeof_expr", loc) }
    | .TSpec_typeof_type _ => { a with bad := some ("TSpec_typeof_type", loc) }

/-- The `STy` a list of C type specifiers denotes, after dropping qualifiers. -/
private def classifySpec (a : SpecAcc) (loc : CerbLocation.Loc) :
    Except TranslateError STy :=
  if a.void > 0 then
    if a.void = 1 && a.count = 1 then pure .void
    else unsupported loc "void with another type specifier"
  else if a.char > 0 then
    if a.unsigned = 1 && a.signed = 0 && a.long = 0 && a.short = 0 &&
        a.int = 0 && a.float = 0 && a.double = 0 then pure .u8
    else unsupported loc "plain or signed char is outside the source subset"
  else if a.short > 0 then
    unsupported loc "short is outside the source subset"
  else if a.float > 0 || a.double > 0 then
    unsupported loc "a floating type is outside the source subset"
  else if a.long > 0 then
    if a.unsigned > 0 then
      if a.unsigned = 1 && a.long ≤ 2 && a.int ≤ 1 && a.signed = 0 then pure .u64
      else unsupported loc "unsupported unsigned long spelling"
    else
      if a.signed ≤ 1 && a.long ≤ 2 && a.int ≤ 1 then pure .long
      else unsupported loc "unsupported long spelling"
  else if a.unsigned > 0 then
    if a.unsigned = 1 && a.int ≤ 1 && a.signed = 0 then pure .u32
    else unsupported loc "unsupported unsigned spelling"
  else if a.signed > 0 then
    if a.signed = 1 && a.int ≤ 1 then pure .int
    else unsupported loc "unsupported signed spelling"
  else if a.int > 0 then
    if a.int = 1 then pure .int
    else unsupported loc "unsupported int spelling"
  else
    unsupported loc "no type specifier"

private def specType (env : List TypedefEntry) (ts : List cabs_type_specifier)
    (loc : CerbLocation.Loc) : Except TranslateError STy :=
  let acc := ts.foldl addSpec emptySpec
  match acc.bad with
  | some (what, badLoc) => unsupported badLoc s!"type specifier {what}"
  | none =>
    match acc.name with
    | some id =>
      if acc.count > 0 then
        unsupported loc "a typedef name with another type specifier"
      else
        let nameLoc := acc.nameLoc.getD loc
        match lookupTypedef env (idName id) with
        | some (some t, _) => pure t
        | some (none, reason) => unsupported nameLoc s!"opaque typedef {idName id}: {reason}"
        | none => unsupported nameLoc s!"unknown typedef {idName id}"
    | none => classifySpec acc loc

/-- The base type of a translated declaration: its specifiers are checked and
its qualifiers dropped. -/
private def baseTypeOf (env : List TypedefEntry) (specs : specifiers)
    (loc : CerbLocation.Loc) : Except TranslateError STy :=
  if hasAttrs specs.specifier_attributes then
    unsupported loc "specifier attributes"
  else if !specs.function_specifiers.isEmpty then
    unsupported loc "function specifier"
  else if !specs.alignment_specifiers.isEmpty then
    unsupported loc "alignment specifier"
  else if hasAtomicQual specs.type_qualifiers then
    unsupported loc "Q_Atomic"
  else
    specType env specs.type_specifiers loc

/-! ## Declarators -/

/-- The type a pointer declarator chain applies to its base. One `PDecl` maps to
one `STy.ptr`; two or more nested pointers are outside the source subset. -/
private def pointerType (base : STy) : Option pointer_declarator → Except TranslateError STy
  | none => pure base
  | some (.PDecl loc attrs quals inner) =>
    if hasAttrs attrs then
      unsupported loc "pointer attribute"
    else if hasAtomicQual quals then
      unsupported loc "Q_Atomic"
    else
      match inner with
      | some _ => unsupported loc "pointer depth two or more"
      | none => pure (.ptr base)

/-- The binding a declarator introduces: its name and its type. -/
private def declaratorBinding (_env : List TypedefEntry) (base : STy)
    (declLoc : CerbLocation.Loc) : declarator → Except TranslateError (String × STy)
  | .Declarator p dd =>
    match dd with
    | .DDecl_identifier attrs id =>
      if hasAttrs attrs then unsupported declLoc "declarator attribute"
      else do
        let t ← pointerType base p
        pure (idName id, t)
    | .DDecl_declarator _ =>
      unsupported declLoc "parenthesised declarator"
    | .DDecl_array _ _ =>
      unsupported declLoc "array declarator"
    | .DDecl_function _ _ =>
      unsupported declLoc "function declarator in object position"

/-- The name of a function definition's direct declarator. -/
private def functionName (declLoc : CerbLocation.Loc) :
    direct_declarator → Except TranslateError String
  | .DDecl_identifier attrs id =>
    if hasAttrs attrs then unsupported declLoc "declarator attribute"
    else pure (idName id)
  | .DDecl_declarator _ => unsupported declLoc "parenthesised declarator"
  | .DDecl_array _ _ => unsupported declLoc "array declarator"
  | .DDecl_function _ _ => unsupported declLoc "function returning a function"

/-- The parameters of a function definition, in declaration order. -/
private def paramsOf (env : List TypedefEntry) (declLoc : CerbLocation.Loc) :
    parameter_type_list → Except TranslateError (List (String × STy))
  | .Params decls variadic attrs =>
    if hasAttrs attrs then
      unsupported declLoc "parameter-list attribute"
    else if variadic then
      unsupported declLoc "variadic function"
    else
      match decls with
      | [] => unsupported declLoc "unprototyped parameter list"
      | [.PDeclaration_abs_decl attrs specs none] =>
        if hasAttrs attrs then
          unsupported declLoc "parameter attribute"
        else do
          let t ← baseTypeOf env specs declLoc
          if t == .void then pure [] else unsupported declLoc "unnamed parameter"
      | _ => decls.mapM (paramOf env declLoc)
where
  paramOf (env : List TypedefEntry) (declLoc : CerbLocation.Loc) :
      parameter_declaration → Except TranslateError (String × STy)
    | .PDeclaration_decl attrs specs dcl =>
      if hasAttrs attrs then
        unsupported declLoc "parameter attribute"
      else do
        let base ← baseTypeOf env specs declLoc
        declaratorBinding env base declLoc dcl
    | .PDeclaration_abs_decl _ _ _ =>
      unsupported declLoc "unnamed parameter"

/-- The name, return type and parameters of a function definition. -/
private def functionShape (env : List TypedefEntry) (base : STy)
    (declLoc : CerbLocation.Loc) (d : declarator) :
    Except TranslateError (String × STy × List (String × STy)) :=
  match d with
  | .Declarator p (.DDecl_function dd params) => do
    let ret ← pointerType base p
    let name ← functionName declLoc dd
    let ps ← paramsOf env declLoc params
    pure (name, ret, ps)
  | _ => unsupported declLoc "not a function definition"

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
      | none => unsupported loc "malformed hexadecimal literal"
    else
      unsupported loc "an octal literal is outside the source subset"
  | cs =>
    match parseDecimal cs with
    | some n => pure (.num n)
    | none => unsupported loc "malformed decimal literal"

/-- The `STy` a cast's type name denotes: its specifiers after qualifiers are
dropped, then at most one pointer level. The type name itself carries no
location, so a refusal is reported at the enclosing cast. -/
private def typeNameType (env : List TypedefEntry) (loc : CerbLocation.Loc) :
    type_name → Except TranslateError STy
  | .Type_name attrs specs quals aligns abs =>
    if hasAttrs attrs then
      unsupported loc "type-name attribute"
    else if !aligns.isEmpty then
      unsupported loc "alignment specifier"
    else if hasAtomicQual quals then
      unsupported loc "Q_Atomic"
    else do
      let base ← specType env specs loc
      match abs with
      | none => pure base
      | some (.AbsDecl_pointer p) => pointerType base (some p)
      | some (.AbsDecl_direct _ _) => unsupported loc "abstract declarator"

/-- Translate one expression of the admitted subset. -/
private def translateExpr (env : List TypedefEntry) :
    cabs_expression → Except TranslateError UExpr
  | .CabsExpression loc e =>
    match e with
    | .CabsEident id => pure (.var (idName id))
    | .CabsEconst (.CabsInteger_const (text, suffix)) =>
      match suffix with
      | some _ => unsupported loc "suffixed integer literal"
      | none => integerLiteral loc text
    | .CabsEsubscript a i => do
      let a' ← translateExpr env a
      let i' ← translateExpr env i
      pure (.index a' i')
    | .CabsEunary op a =>
      match op with
      | .CabsPlus => translateExpr env a
      | .CabsMinus => do
        let a' ← translateExpr env a
        pure (.un .neg a')
      | .CabsNot => do
        let a' ← translateExpr env a
        pure (.un .not a')
      | .CabsAddress =>
        match a with
        | .CabsExpression _ (.CabsEsubscript b i) => do
          let b' ← translateExpr env b
          let i' ← translateExpr env i
          pure (.addrOfIndex b' i')
        | _ => unsupported loc "address-of operand"
      | _ => unsupported loc "unary operator"
    | .CabsEcast tn a => do
      let t ← typeNameType env loc tn
      let a' ← translateExpr env a
      pure (.cast a' t)
    | .CabsEbinary op a b => do
      let a' ← translateExpr env a
      let b' ← translateExpr env b
      match op with
      | .CabsMul => pure (.arith .mul a' b')
      | .CabsDiv => pure (.arith .div a' b')
      | .CabsMod => pure (.arith .mod a' b')
      | .CabsAdd => pure (.arith .add a' b')
      | .CabsSub => pure (.arith .sub a' b')
      | .CabsShl => pure (.shift .shl a' b')
      | .CabsShr => pure (.shift .shr a' b')
      | .CabsLt => pure (.cmp .lt a' b')
      | .CabsGt => pure (.cmp .gt a' b')
      | .CabsLe => pure (.cmp .le a' b')
      | .CabsGe => pure (.cmp .ge a' b')
      | .CabsEq => pure (.cmp .eq a' b')
      | .CabsNe => pure (.cmp .ne a' b')
      | .CabsBand => pure (.arith .band a' b')
      | .CabsBxor => pure (.arith .bxor a' b')
      | .CabsBor => pure (.arith .bor a' b')
      | .CabsAnd => pure (.land a' b')
      | .CabsOr => pure (.lor a' b')
    | .CabsEcond c a b => do
      let c' ← translateExpr env c
      let a' ← translateExpr env a
      let b' ← translateExpr env b
      pure (.cond c' a' b')
    | _ => unsupported loc "expression form"

/-- An assignment target: a variable or an indexed element. -/
private def translateLValue (env : List TypedefEntry) :
    cabs_expression → Except TranslateError ULValue
  | .CabsExpression loc e =>
    match e with
    | .CabsEident id => pure (.var (idName id))
    | .CabsEsubscript a i => do
      let a' ← translateExpr env a
      let i' ← translateExpr env i
      pure (.index a' i')
    | _ => unsupported loc "assignment target"

/-- Whether a call's attribute list is empty. -/
private def noAttrs : Option attributes → Bool
  | none => true
  | some a => !(hasAttrs a)

/-- A call statement whose result is discarded. -/
private def translateCall (env : List TypedefEntry) (loc : CerbLocation.Loc)
    (f : cabs_expression) (args : List cabs_expression) :
    Except TranslateError UStmt :=
  match f with
  | .CabsExpression _ (.CabsEident id) => do
    let args' ← args.mapM (translateExpr env)
    pure (.call (idName id) args' none)
  | _ => unsupported loc "call callee"

/-- A call statement that stores its result in a local. -/
private def translateCallDest (env : List TypedefEntry) (loc : CerbLocation.Loc)
    (lhs f : cabs_expression) (args : List cabs_expression) :
    Except TranslateError UStmt :=
  match lhs, f with
  | .CabsExpression _ (.CabsEident x), .CabsExpression _ (.CabsEident fy) => do
    let args' ← args.mapM (translateExpr env)
    pure (.call (idName fy) args' (some (idName x)))
  | _, _ => unsupported loc "call destination"

/-- An expression statement: the call and assignment shapes the source admits. -/
private def translateExprStatement (env : List TypedefEntry) (e : cabs_expression) :
    Except TranslateError UStmt :=
  match e with
  | .CabsExpression eloc e_ =>
    match e_ with
    | .CabsEcall f args attrs =>
      if noAttrs attrs then translateCall env eloc f args
      else unsupported eloc "call attribute"
    | .CabsEassign .Assign lhs rhs =>
      match rhs with
      | .CabsExpression _ (.CabsEcall f args attrs) =>
        if noAttrs attrs then translateCallDest env eloc lhs f args
        else unsupported eloc "call attribute"
      | _ => do
        let lv ← translateLValue env lhs
        let r ← translateExpr env rhs
        pure (.assign lv r)
    | .CabsEassign .Assign_Add lhs rhs => do
      let lv ← translateLValue env lhs
      let r ← translateExpr env rhs
      pure (.assignOp .add lv r)
    | .CabsEassign _ _ _ => unsupported eloc "assignment operator"
    | _ => unsupported eloc "expression statement"

/-! ## Statements -/

private def seqOf : List UStmt → UStmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (seqOf rest)

/-- The declarations of one block declaration statement, in order. -/
private def translateInits (env : List TypedefEntry) (base : STy) :
    List init_declarator → Except TranslateError (List UStmt)
  | [] => pure []
  | .InitDecl iloc dcl init :: rest => do
    let (name, t) ← declaratorBinding env base iloc dcl
    let head ←
      match init with
      | none => pure (.declUninit name t)
      | some (.Init_expr e) => do
        let e' ← translateExpr env e
        pure (.decl name t e')
      | some (.Init_list loc _) => unsupported loc "initializer list"
    let tail ← translateInits env base rest
    pure (head :: tail)

private def translateDecl (env : List TypedefEntry) (loc : CerbLocation.Loc)
    (d : cabs_declaration) : Except TranslateError UStmt :=
  match d with
  | .Declaration_base attrs specs ids =>
    if hasAttrs attrs then
      unsupported loc "declaration attribute"
    else if !specs.storage_classes.isEmpty then
      unsupported loc "a storage class in a block declaration"
    else if ids.isEmpty then
      unsupported loc "empty declarator list"
    else do
      let base ← baseTypeOf env specs loc
      let ss ← translateInits env base ids
      pure (seqOf ss)
  | .Declaration_static_assert _ =>
    unsupported loc "static assertion"
  | .Declaration_attribute _ =>
    unsupported loc "attribute declaration"

private def translateStmt (env : List TypedefEntry) (top : Bool) :
    cabs_statement → Except TranslateError UStmt
  | .CabsStatement loc attrs body =>
    if hasAttrs attrs then
      unsupported loc "statement attribute"
    else
      match body with
      | .CabsSblock ss => do
        let ss' ← ss.mapM (translateStmt env false)
        pure (seqOf ss')
      | .CabsSnull => pure .skip
      | .CabsSexpr e => translateExprStatement env e
      | .CabsSif c t none => do
        let c' ← translateExpr env c
        let t' ← translateStmt env false t
        pure (.ite c' t' .skip)
      | .CabsSif c t (some e) => do
        let c' ← translateExpr env c
        let t' ← translateStmt env false t
        let e' ← translateStmt env false e
        pure (.ite c' t' e')
      | .CabsSwhile c b => do
        let c' ← translateExpr env c
        let b' ← translateStmt env false b
        pure (.loop c' b')
      | .CabsSdo c b => do
        let c' ← translateExpr env c
        let b' ← translateStmt env false b
        pure (.doWhile b' c')
      | .CabsSreturn none => pure (.ret none)
      | .CabsSreturn (some e) => do
        let e' ← translateExpr env e
        pure (.ret (some e'))
      | .CabsSdecl d =>
        if top then translateDecl env loc d
        else unsupported loc "declaration inside a nested statement"
      | _ => unsupported loc "statement form"

/-- A function body, whose direct declarations are at the body's top level. -/
private def translateBody (env : List TypedefEntry) :
    cabs_statement → Except TranslateError UStmt
  | .CabsStatement loc attrs body =>
    if hasAttrs attrs then
      unsupported loc "function-body attribute"
    else
      match body with
      | .CabsSblock ss => do
        let ss' ← ss.mapM (translateStmt env true)
        pure (seqOf ss')
      | _ => unsupported loc "a function body is not a compound statement"

/-! ## External declarations -/

/-- A function definition paired with its position, for error reporting. -/
private structure FuncAt where
  loc : CerbLocation.Loc
  fn : UFunc

private def translateTypedefs (env : List TypedefEntry) (specs : specifiers) :
    List init_declarator → Except TranslateError (List TypedefEntry)
  | [] => pure []
  | .InitDecl iloc dcl init :: rest => do
    let name ←
      match declaratorName dcl with
      | some n => pure n
      | none => unsupported iloc "typedef without a declared name"
    let entry ←
      match init with
      | some _ => unsupported iloc "typedef with an initializer"
      | none =>
        match specType env specs.type_specifiers iloc with
        | .error e => pure (name, none, reasonOf e)
        | .ok base =>
          match declaratorBinding env base iloc dcl with
          | .error e => pure (name, none, reasonOf e)
          | .ok (_, t) => pure (name, some t, "")
    let entries ← translateTypedefs env specs rest
    pure (entry :: entries)

private def translateFunDef (env : List TypedefEntry) :
    function_definition → Except TranslateError FuncAt
  | .FunDef loc attrs specs dcl body =>
    if hasAttrs attrs then
      unsupported loc "function attribute"
    else if !specs.storage_classes.all
        (fun s => s == .SC_static || s == .SC_extern) then
      unsupported loc "storage class on a function definition"
    else do
      let base ← baseTypeOf env specs loc
      let (name, ret, params) ← functionShape env base loc dcl
      let body' ← translateBody env body
      pure { loc := loc, fn := { name := name, ret := ret, params := params, body := body' } }

/-- The first function whose inference fails, with its definition position. -/
private def firstInferError (sigs : List FuncSig) :
    List FuncAt → Option (CerbLocation.Loc × String)
  | [] => none
  | f :: rest =>
    match inferFunc sigs f.fn with
    | .error msg => some (f.loc, msg)
    | .ok _ => firstInferError sigs rest

private def translateExternal (env : List TypedefEntry) :
    List external_declaration →
      Except TranslateError (List TypedefEntry × List FuncAt)
  | [] => pure (env, [])
  | d :: rest =>
    match d with
    | .EDecl_func fd => do
      let f ← translateFunDef env fd
      let (env', fs) ← translateExternal env rest
      pure (env', f :: fs)
    | .EDecl_decl (.Declaration_base attrs specs ids) =>
      let loc := firstInitLoc ids
      if ids.isEmpty then
        unsupported loc "empty declarator list"
      else if hasStorage specs.storage_classes .SC_typedef then
        if hasAttrs attrs then
          unsupported loc "declaration attribute"
        else if hasAttrs specs.specifier_attributes then
          unsupported loc "specifier attributes"
        else if !specs.function_specifiers.isEmpty then
          unsupported loc "function specifier"
        else if !specs.alignment_specifiers.isEmpty then
          unsupported loc "alignment specifier"
        else if hasAtomicQual specs.type_qualifiers then
          unsupported loc "Q_Atomic"
        else if !specs.storage_classes.all (fun s => s == .SC_typedef) then
          unsupported loc "storage class on a typedef"
        else do
          let entries ← translateTypedefs env specs ids
          translateExternal (env ++ entries) rest
      else if ids.all isFunctionInit then
        translateExternal env rest
      else if hasStorage specs.storage_classes .SC_extern then
        translateExternal env rest
      else
        unsupported loc "file-scope object definition"
    | .EDecl_decl (.Declaration_static_assert _) =>
      unsupported .unknown "static assertion"
    | .EDecl_decl (.Declaration_attribute _) =>
      unsupported .unknown "attribute declaration"
    | .EDecl_magic _ =>
      unsupported .unknown "magic comment"
    | _ =>
      unsupported .unknown "external declaration"

/-! ## Entry point -/

/-- Translate one Cabs translation unit to the typed source program of the
admitted subset. The result is returned only when the source checker accepts
it. -/
def translateUnit (tu : translation_unit) : Except TranslateError Program := do
  let ds ←
    match tu with
    | .TUnit ds => pure ds
  let (_, fs) ← translateExternal [] ds
  let us := fs.map (fun f => f.fn)
  match inferProgram us with
  | .ok p =>
    if checkProgram p then
      pure p
    else
      let loc := match fs with
        | f :: _ => f.loc
        | [] => .unknown
      .error (errorAt .malformedUnit "checkProgram" loc
        "inferred program does not pass checkProgram")
  | .error msg =>
    let sigs := sigsOf us
    match firstInferError sigs fs with
    | some (loc, m) => .error (errorAt .typeError "inferProgram" loc m)
    | none => .error (errorAt .typeError "inferProgram" .unknown msg)

end Sealean.C.Frontend.Translate
