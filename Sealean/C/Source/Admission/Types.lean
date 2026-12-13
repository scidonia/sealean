/-
Whole-program C types for the admission checker.

The source subset's `STy` cannot spell what the closure's recorded declarations
use: plain and signed `char`, `short`, enums, function pointers, arrays of
records, bitfields, and records the build's headers only forward-declare. This
module carries that vocabulary (`CTy`), the environments the checker resolves
names in (`ProgramCtx`, `Ctx`), the declarator and specifier resolution that
turns the importer's `Cabs` type forms into a `CTy`, and the two relations the
expression rules need (`assignableC`, `commonType`).

A record's layout is never fabricated. The nine project records come from the
object model's pinned definitions (`Sealean.C.Source.recordDefs`), packed by
`Sealean.C.Obj.packRecord`; their emitted struct definitions must pack to the
same rows. The eight system-header records the closure reads come from
`tests/newuidmap/refinement/admission/system-layouts.tsv`, transcribed below
with the offsets that file records. A tag in neither table is `.opaque`: a
pointer to it is an ordinary eight-byte pointer, and a by-value object, member
access or aggregate initializer on it is refused by the checker.

Refusals are structured: `AdmitError` names the unit, the outermost `Cabs`
constructor, the source location and a reason. The resolver is total: it takes
an explicit fuel so every recursive call is structurally decreasing, and an
exhausted budget is itself a named refusal (the driver's budget is the term's
own `sizeOf`, so the case is defensive).
-/
import Sealean.C.Source.Typing
import Sealean.C.Source.Abi
import Sealean.C.Frontend.Cabs

namespace Sealean.C.Source.Admission

open Sealean.C.Obj

/-! ## Object types -/

/-- A whole-program C type. The integer types are LP64 widths; a plain or
signed `char` is `.i8`, `unsigned char` and `_Bool` are `.u8`; `.record` carries
the size and alignment its definition packed to; `.opaque` is a record tag with
no known field table (legal only behind a pointer); `.func` is a function type,
which is an object only through `.ptr`. -/
inductive CTy where
  | void
  | i8 | u8 | i16 | u16 | i32 | u32 | i64 | u64
  | ptr (t : CTy)
  | array (t : CTy) (n : Nat)
  | record (name : String) (size align : Nat)
  | opaque (name : String)
  | enum (name : String) (base : CTy)
  | func (ret : CTy) (params : List CTy) (variadic : Bool)
deriving Repr

mutual

/-- Structural equality of types. -/
def CTy.beq : CTy → CTy → Bool
  | .void, .void => true
  | .i8, .i8 => true
  | .u8, .u8 => true
  | .i16, .i16 => true
  | .u16, .u16 => true
  | .i32, .i32 => true
  | .u32, .u32 => true
  | .i64, .i64 => true
  | .u64, .u64 => true
  | .ptr a, .ptr b => CTy.beq a b
  | .array a n, .array b m => CTy.beq a b && n == m
  | .record n1 s1 a1, .record n2 s2 a2 => n1 == n2 && s1 == s2 && a1 == a2
  | .opaque n1, .opaque n2 => n1 == n2
  | .enum n1 b1, .enum n2 b2 => n1 == n2 && CTy.beq b1 b2
  | .func r1 p1 v1, .func r2 p2 v2 =>
      CTy.beq r1 r2 && listCTyBeq p1 p2 && v1 == v2
  | _, _ => false

/-- Structural equality of type lists, for function parameters. -/
def listCTyBeq : List CTy → List CTy → Bool
  | [], [] => true
  | a :: as, b :: bs => CTy.beq a b && listCTyBeq as bs
  | _, _ => false

end

instance : BEq CTy := ⟨CTy.beq⟩
instance : Inhabited CTy := ⟨.void⟩

namespace CTy

/-- Size in bytes; zero for `void`, an opaque record and a function type. -/
def sizeOf : CTy → Nat
  | .void => 0
  | .i8 | .u8 => 1
  | .i16 | .u16 => 2
  | .i32 | .u32 => 4
  | .i64 | .u64 => 8
  | .ptr _ => 8
  | .array t n => sizeOf t * n
  | .record _ size _ => size
  | .opaque _ => 0
  | .enum _ base => sizeOf base
  | .func _ _ _ => 0

/-- Alignment in bytes; one for `void`, an opaque record and a function type. -/
def alignOf : CTy → Nat
  | .void => 1
  | .i8 | .u8 => 1
  | .i16 | .u16 => 2
  | .i32 | .u32 => 4
  | .i64 | .u64 => 8
  | .ptr _ => 8
  | .array t _ => alignOf t
  | .record _ _ align => align
  | .opaque _ => 1
  | .enum _ base => alignOf base
  | .func _ _ _ => 1

/-- The memory chunk of a scalar type. -/
def chunkOf? : CTy → Option Chunk
  | .i8 => some .i8
  | .u8 => some .u8
  | .i16 => some .i16
  | .u16 => some .u16
  | .i32 => some .i32
  | .u32 => some .u32
  | .i64 => some .i64
  | .u64 => some .u64
  | .ptr _ => some .ptr
  | .enum _ base => chunkOf? base
  | _ => none

/-- Embed an object-model type. -/
def ofOTy : OTy → CTy
  | .void => .void
  | .i8 => .i8
  | .u8 => .u8
  | .i16 => .i16
  | .u16 => .u16
  | .i32 => .i32
  | .u32 => .u32
  | .i64 => .i64
  | .u64 => .u64
  | .ptr t => .ptr (ofOTy t)
  | .array t n => .array (ofOTy t) n
  | .record name size align => .record name size align
  | .enum name base => .enum name (ofOTy base)
  | .func ret params variadic => .func (ofOTy ret) (params.map ofOTy) variadic

/-- Embed a source-subset type. -/
def ofSTy : STy → CTy
  | .void => .void
  | .u8 => .u8
  | .u32 => .u32
  | .u64 => .u64
  | .int => .i32
  | .long => .i64
  | .ptr t => .ptr (ofSTy t)
  | .array t n => .array (ofSTy t) n
  | .struct name size align => .record name size align

/-- Project into the object model. A pointer whose target is an opaque record
projects to a `void` pointer: the pointer itself is an ordinary eight-byte
object, and the checker refuses every dereference of it, so the object model
never needs the missing target. -/
def toOTy? : CTy → Option OTy
  | .void => some .void
  | .i8 => some .i8
  | .u8 => some .u8
  | .i16 => some .i16
  | .u16 => some .u16
  | .i32 => some .i32
  | .u32 => some .u32
  | .i64 => some .i64
  | .u64 => some .u64
  | .ptr t =>
      match toOTy? t with
      | some u => some (.ptr u)
      | none => some (.ptr .void)
  | .array t n => (toOTy? t).map (fun u => .array u n)
  | .record name size align => some (.record name size align)
  | .opaque _ => none
  | .enum name base => (toOTy? base).map (fun b => .enum name b)
  | .func ret params variadic =>
      match toOTy? ret, params.mapM toOTy? with
      | some r, some ps => some (.func r ps variadic)
      | _, _ => none

/-- The type a value of this type has after array-to-pointer and
function-to-pointer decay. -/
def decay : CTy → CTy
  | .array t _ => .ptr t
  | .func ret params variadic => .ptr (.func ret params variadic)
  | t => t

/-- Whether the type is an integer type (enums through their base). -/
def isInteger : CTy → Bool
  | .i8 | .u8 | .i16 | .u16 | .i32 | .u32 | .i64 | .u64 => true
  | .enum _ base => isInteger base
  | _ => false

/-- Whether the type is a pointer. -/
def isPointer : CTy → Bool
  | .ptr _ => true
  | _ => false

/-- Whether the type is a scalar: an integer or a pointer. -/
def isScalar (t : CTy) : Bool := t.isInteger || t.isPointer

/-- Whether the type is `void`. -/
def isVoid : CTy → Bool
  | .void => true
  | _ => false

/-- Whether the type is a function type. -/
def isFunc : CTy → Bool
  | .func _ _ _ => true
  | _ => false

/-- Whether the type is a record (known or opaque), an array or an enum. -/
def isAggregate : CTy → Bool
  | .record _ _ _ | .opaque _ | .array _ _ | .enum _ _ => true
  | _ => false

/-- The pointer target, if the type is a pointer. -/
def target? : CTy → Option CTy
  | .ptr t => some t
  | _ => none

/-- Integer conversion rank: `u8` below `int`, `int` below `u64`/`long` (which
share the 64-bit rank); a pointer has the 64-bit rank; `void`, arrays and
records are outside the ranks. -/
def rank : CTy → Nat
  | .i8 | .u8 => 1
  | .i16 | .u16 => 2
  | .i32 | .u32 => 3
  | .i64 | .u64 => 4
  | .ptr _ => 4
  | .enum _ base => rank base
  | _ => 0

/-- Whether the integer type is unsigned. -/
def isUnsigned : CTy → Bool
  | .u8 | .u16 | .u32 | .u64 => true
  | .enum _ base => isUnsigned base
  | _ => false

/-- The integer type of a rank and signedness. -/
def intLike (rank : Nat) (unsigned : Bool) : CTy :=
  match rank, unsigned with
  | 1, false => .i8
  | 1, true => .u8
  | 2, false => .i16
  | 2, true => .u16
  | 3, false => .i32
  | 3, true => .u32
  | _, false => .i64
  | _, true => .u64

/-- Integer promotion: a type of rank below `int` promotes to `int`. -/
def promote (t : CTy) : CTy :=
  if t.isInteger && t.rank < 3 then .i32 else t

/-- The usual arithmetic conversion of two integer types. -/
def commonArith (a b : CTy) : CTy :=
  let a := a.promote
  let b := b.promote
  if a.rank < b.rank then b
  else if b.rank < a.rank then a
  else intLike a.rank (a.isUnsigned || b.isUnsigned)

mutual

/-- Whether two types are compatible in an assignment or a function
signature: identical, or two pointers whose targets are compatible. -/
def typeCompatible (a b : CTy) : Bool :=
  a == b ||
    (match a, b with
     | .ptr x, .ptr y => ptrCompatible x y
     | _, _ => false)

/-- Whether two pointer targets are compatible for assignment and conditional
merging. `void *` interchanges with every pointer; the two byte spellings
`.i8` and `.u8` interchange because the frozen library signatures spell
`char *` as `.ptr .u8` while the source's plain `char` is `.i8`; a record tag
interchanges with its own opaque spelling; function types compare
parameter-wise under the same relation (the recorded operations table erases
`FILE *` to `void *`). -/
def ptrCompatible (a b : CTy) : Bool :=
  if a == b then true
  else if a.isVoid || b.isVoid then true
  else if (a == .i8 && b == .u8) || (a == .u8 && b == .i8) then true
  else match a, b with
    | .record n _ _, .opaque m => n = m
    | .opaque m, .record n _ _ => n = m
    | .func r1 p1 v1, .func r2 p2 v2 =>
        typeCompatible r1 r2 && v1 = v2 && listTypeCompatible p1 p2
    | _, _ => false

/-- Pairwise type compatibility of two lists. -/
def listTypeCompatible : List CTy → List CTy → Bool
  | [], [] => true
  | a :: as, b :: bs => typeCompatible a b && listTypeCompatible as bs
  | _, _ => false

end

/-- The type of a conditional's two value arms, where both are arithmetic or
both are pointers. A pointer/null-constant pair is the caller's case. -/
def commonType (a b : CTy) : Option CTy :=
  let a := a.decay
  let b := b.decay
  if a.isInteger && b.isInteger then some (commonArith a b)
  else match a, b with
    | .ptr x, .ptr y =>
        if x == y then some (.ptr x)
        else if ptrCompatible x y then some (.ptr (if x.isVoid then y else x))
        else none
    | .void, .void => some .void
    | _, _ => none

/-- C assignment compatibility after decay: identical types convert; an
integer converts to any integer; `void *` converts to and from every pointer;
a record pointer converts to and from the pointer to the same opaque tag. A
function pointer converts only to an identical function pointer and to
`void *`, which the recorded code uses for the untyped library objects. -/
def assignable (src dst : CTy) : Bool :=
  let src := src.decay
  if src == dst then true
  else if src.isInteger && dst.isInteger then true
  else match src, dst with
    | .ptr x, .ptr y => ptrCompatible x y
    | _, _ => false

/-- Whether an array of `n` bytes can be initialised from a string literal of
`len` bytes plus its terminator; a zero-length array takes the literal in full
(the flexible-array spelling). -/
def stringFits (t : CTy) (len : Nat) : Bool :=
  match t with
  | .array .i8 n => n = 0 || len + 1 ≤ n
  | _ => false

/-- A short canonical spelling, for refusal reasons and driver output. -/
def fmt : CTy → String
  | .void => "void"
  | .i8 => "char"
  | .u8 => "unsigned char"
  | .i16 => "short"
  | .u16 => "unsigned short"
  | .i32 => "int"
  | .u32 => "unsigned int"
  | .i64 => "long"
  | .u64 => "unsigned long"
  | .ptr t => s!"{fmt t} *"
  | .array t n => s!"{fmt t}[{n}]"
  | .record name _ _ => s!"struct {name}"
  | .opaque name => s!"struct {name} (opaque)"
  | .enum name _ => s!"enum {name}"
  | .func ret params variadic =>
      let ps := String.intercalate ", " (params.map fmt)
      s!"{fmt ret} ({ps}{if variadic then ", ..." else ""})"

end CTy

/-! ## Locations, identifiers and refusals -/

/-- The name an identifier spells. -/
def identName : identifier → String
  | Identifier _ name => name

/-- The location an identifier carries. -/
def identLoc : identifier → CerbLocation.Loc
  | Identifier loc _ => loc

/-- The location of a wrapped expression. -/
def cabsExprLoc : cabs_expression → CerbLocation.Loc
  | CabsExpression loc _ => loc

/-- The location of a wrapped statement. -/
def cabsStmtLoc : cabs_statement → CerbLocation.Loc
  | CabsStatement loc _ _ => loc

/-- The location of a wrapped type specifier. -/
def cabsSpecLoc : cabs_type_specifier → CerbLocation.Loc
  | TSpec loc _ => loc

/-- The location of a type name. -/
def cabsTypeNameLoc : type_name → CerbLocation.Loc
  | Type_name _ specs _ _ _ =>
      match specs with
      | [] => CerbLocation.Loc.unknown
      | s :: _ => cabsSpecLoc s

mutual

/-- The location of a declarator's first pointer or its direct part. -/
def directLoc : direct_declarator → CerbLocation.Loc
  | .DDecl_identifier _ (Identifier loc _) => loc
  | .DDecl_declarator d => declaratorLoc d
  | .DDecl_array dd _ => directLoc dd
  | .DDecl_function dd _ => directLoc dd

/-- The location of a declarator's first token. -/
def declaratorLoc : declarator → CerbLocation.Loc
  | .Declarator none dd => directLoc dd
  | .Declarator (some (.PDecl loc _ _ _)) _ => loc

end

/-- The location of an array declarator. -/
def arrayDeclLoc : array_declarator → CerbLocation.Loc
  | .ADecl loc _ _ _ _ => loc

mutual

/-- The name a direct declarator ultimately declares, if any. -/
def directName? : direct_declarator → Option String
  | .DDecl_identifier _ (Identifier _ n) => some n
  | .DDecl_declarator d => declaratorName? d
  | .DDecl_array dd _ => directName? dd
  | .DDecl_function dd _ => directName? dd

/-- The name a declarator ultimately declares, if any. -/
def declaratorName? : declarator → Option String
  | .Declarator _ dd => directName? dd

end

/-- The pointer chain's depth. -/
def pointerDepth : Option pointer_declarator → Nat
  | none => 0
  | some (.PDecl _ _ _ inner) => 1 + pointerDepth inner

mutual

/-- The deepest pointer chain a declarator carries, counting nested declarators. -/
def declaratorDepth : declarator → Nat
  | .Declarator p dd => pointerDepth p + directDeclDepth dd

/-- The deepest pointer chain a direct declarator's inner declarator carries. -/
def directDeclDepth : direct_declarator → Nat
  | .DDecl_identifier _ _ => 0
  | .DDecl_declarator d => declaratorDepth d
  | .DDecl_array dd _ => directDeclDepth dd
  | .DDecl_function dd _ => directDeclDepth dd

end

mutual

/-- The deepest pointer chain an abstract declarator carries. -/
def abstractDepth : abstract_declarator → Nat
  | .AbsDecl_pointer p => pointerDepth p
  | .AbsDecl_direct p dad => pointerDepth p + directAbstractDepth dad

/-- The deepest pointer chain a direct abstract declarator carries. -/
def directAbstractDepth : direct_abstract_declarator → Nat
  | .DAbs_abs_declarator a => abstractDepth a
  | .DAbs_array none _ => 0
  | .DAbs_array (some d) _ => directAbstractDepth d
  | .DAbs_function none _ => 0
  | .DAbs_function (some d) _ => directAbstractDepth d

end

/-- The admission's pointer-depth bound: the recorded closure reaches two. -/
def maxPointerDepth : Nat := 2

/-- Apply a pointer chain to a base type. -/
def applyPointers : Option pointer_declarator → CTy → CTy
  | none, base => base
  | some (.PDecl _ _ _ inner), base => applyPointers inner (.ptr base)

/-- A structured refusal: the unit being checked, the outermost `Cabs`
constructor that was refused, the source location and the reason. -/
structure AdmitError where
  unit : String
  construct : String
  loc : CerbLocation.Loc
  reason : String
deriving Repr, Inhabited

/-- Print a location as `file:line:col` where it has one. -/
def fmtLoc : CerbLocation.Loc → String
  | .point p => s!"{p.file}:{p.line}:{p.col}"
  | .region p _ _ => s!"{p.file}:{p.line}:{p.col}"
  | .regions ((p, _) :: _) _ => s!"{p.file}:{p.line}:{p.col}"
  | .other s => s
  | _ => "<unknown>"

/-- Build a refusal. -/
def AdmitError.of (unit construct : String) (loc : CerbLocation.Loc)
    (reason : String) : Except AdmitError α :=
  .error { unit, construct, loc, reason }

/-! ## Records -/

/-- A record's packed member table: its tag, size, alignment and one entry per
declared member. -/
structure RecordInfo where
  name : String
  size : Nat
  align : Nat
  fields : List FieldLayout
deriving Repr, Inhabited

namespace RecordInfo

/-- The object type a reference to the record denotes. -/
def cty (r : RecordInfo) : CTy := .record r.name r.size r.align

/-- A member by name. -/
def field? (r : RecordInfo) (name : String) : Option FieldLayout :=
  r.fields.find? (fun f => f.name = name)

/-- A member's type. -/
def fieldCTy? (r : RecordInfo) (name : String) : Option CTy :=
  (r.field? name).map (fun f => CTy.ofOTy f.ty)

end RecordInfo

/-- A packed record entry from the object model's record definitions. -/
def RecordInfo.ofDef (d : RecordDef) : Option RecordInfo :=
  match packRecord d with
  | some (size, align, fields) =>
      some { name := d.name, size, align, fields }
  | none => none

/-- The nine project records of the object model, packed by `packRecord`. -/
def projectRecordInfos : List RecordInfo :=
  Sealean.C.Source.recordDefs.filterMap RecordInfo.ofDef

/-- One member of a system-header record, as the committed table records it. -/
private def sysField (name : String) (offset : Nat) (ty : OTy) : FieldLayout :=
  { name, offset, ty, bitOffset := none, bitWidth := none }

/-- The eight system-header records the closure reads, transcribed from
`tests/newuidmap/refinement/admission/system-layouts.tsv`. That file is the
derivation record: `system-layouts.c` is preprocessed and laid out under the
build's headers, and each row below is its `record/size/align/field/offset/ty`
columns in declaration order. `struct stat`'s three time fields are nested
`struct timespec` values at their recorded offsets, which is how the closure
reaches them: `st_atime`, `st_mtime` and `st_ctime` expand to
`st_atim.tv_sec`, `st_mtim.tv_sec` and `st_ctim.tv_sec`. -/
def systemRecordInfos : List RecordInfo :=
  [ { name := "passwd", size := 48, align := 8
      fields :=
        [ sysField "pw_name" 0 (.ptr .i8)
        , sysField "pw_passwd" 8 (.ptr .i8)
        , sysField "pw_uid" 16 .u32
        , sysField "pw_gid" 20 .u32
        , sysField "pw_gecos" 24 (.ptr .i8)
        , sysField "pw_dir" 32 (.ptr .i8)
        , sysField "pw_shell" 40 (.ptr .i8) ] }
  , { name := "stat", size := 144, align := 8
      fields :=
        [ sysField "st_dev" 0 .u64
        , sysField "st_ino" 8 .u64
        , sysField "st_nlink" 16 .u64
        , sysField "st_mode" 24 .u32
        , sysField "st_uid" 28 .u32
        , sysField "st_gid" 32 .u32
        , sysField "st_rdev" 40 .u64
        , sysField "st_size" 48 .i64
        , sysField "st_blksize" 56 .i64
        , sysField "st_blocks" 64 .i64
        , sysField "st_atim" 72 (.record "timespec" 16 8)
        , sysField "st_mtim" 88 (.record "timespec" 16 8)
        , sysField "st_ctim" 104 (.record "timespec" 16 8) ] }
  , { name := "timespec", size := 16, align := 8
      fields :=
        [ sysField "tv_sec" 0 .i64
        , sysField "tv_nsec" 8 .i64 ] }
  , { name := "utimbuf", size := 16, align := 8
      fields :=
        [ sysField "actime" 0 .i64
        , sysField "modtime" 8 .i64 ] }
  , { name := "option", size := 32, align := 8
      fields :=
        [ sysField "name" 0 (.ptr .i8)
        , sysField "has_arg" 8 .i32
        , sysField "flag" 16 (.ptr .i32)
        , sysField "val" 24 .i32 ] }
  , { name := "open_how", size := 24, align := 8
      fields :=
        [ sysField "flags" 0 .u64
        , sysField "mode" 8 .u64
        , sysField "resolve" 16 .u64 ] }
  , { name := "__user_cap_header_struct", size := 8, align := 4
      fields :=
        [ sysField "version" 0 .u32
        , sysField "pid" 4 .i32 ] }
  , { name := "__user_cap_data_struct", size := 12, align := 4
      fields :=
        [ sysField "effective" 0 .u32
        , sysField "permitted" 4 .u32
        , sysField "inheritable" 8 .u32 ] } ]

/-- A system-header record by tag. -/
def systemRecordOf? (name : String) : Option RecordInfo :=
  systemRecordInfos.find? (fun r => r.name = name)

/-- A project record by tag. -/
def projectRecordOf? (name : String) : Option RecordInfo :=
  projectRecordInfos.find? (fun r => r.name = name)

/-- Any record with a pinned member table. -/
def recordInfoOf? (name : String) : Option RecordInfo :=
  match projectRecordOf? name with
  | some r => some r
  | none => systemRecordOf? name

/-! The tables' own guards: every member lies inside its record, at its
alignment. -/

#guard (systemRecordInfos.length == 8)
#guard (projectRecordInfos.length == 9)
#guard ((systemRecordOf? "passwd").map (fun r => r.size) == some 48)
#guard ((systemRecordOf? "passwd").bind (fun r => (r.field? "pw_shell").map (fun f => f.offset)) == some 40)
#guard ((systemRecordOf? "stat").bind (fun r => (r.field? "st_ctim").map (fun f => f.offset)) == some 104)
#guard ((systemRecordOf? "timespec").map (fun r => r.size) == some 16)
#guard ((systemRecordOf? "timespec").bind (fun r => (r.field? "tv_sec").map (fun f => f.offset)) == some 0)
#guard ((systemRecordOf? "open_how").map (fun r => r.align) == some 8)
#guard (systemRecordInfos.all (fun r =>
  r.fields.all (fun f => decide (f.offset + Obj.sizeOf f.ty ≤ r.size) &&
    decide (f.offset % Obj.alignOf f.ty = 0))))
#guard (projectRecordInfos.all (fun r => decide (r.size % r.align = 0)))

/-! ## Whole-program and per-unit environments -/

/-- A project function: its spelling, resolved function type, linkage and the
unit that defines it (for `static` linkage). -/
structure FuncInfo where
  name : String
  ty : CTy
  static : Bool
  unit : String
  /-- Whether a definition (a body) has been seen for the symbol. -/
  defined : Bool := false
deriving Repr, Inhabited

/-- A project file-scope object. -/
structure VarInfo where
  name : String
  ty : CTy
  static : Bool
  unit : String
  /-- Whether an initializer has been seen for the object. -/
  defined : Bool := false
deriving Repr, Inhabited

/-- An enum tag and its enumerators' values. -/
structure EnumInfo where
  tag : String
  base : CTy
  constants : List (String × Int)
deriving Repr, Inhabited

/-- The cross-unit symbol table of the admitted program. -/
structure ProgramCtx where
  units : List String := []
  typedefs : List (String × CTy) := []
  records : List RecordInfo := []
  enums : List EnumInfo := []
  functions : List FuncInfo := []
  globals : List VarInfo := []
deriving Repr, Inhabited

namespace ProgramCtx

/-- A project typedef. -/
def typedefOf? (p : ProgramCtx) (name : String) : Option CTy :=
  (p.typedefs.find? (fun e => e.1 = name)).map (fun e => e.2)

/-- A record with a pinned member table. -/
def recordOf? (p : ProgramCtx) (name : String) : Option RecordInfo :=
  match p.records.find? (fun r => r.name = name) with
  | some r => some r
  | none => recordInfoOf? name

/-- An enum tag. -/
def enumOf? (p : ProgramCtx) (name : String) : Option EnumInfo :=
  p.enums.find? (fun e => e.tag = name)

/-- An enum constant. -/
def constantOf? (p : ProgramCtx) (name : String) : Option (Int × String) :=
  p.enums.findSome? (fun e =>
    match e.constants.find? (fun c => c.1 = name) with
    | some c => some (c.2, e.tag)
    | none => none)

/-- A project function visible from `unit`: a `static` definition in that unit
shadows a cross-unit one. -/
def functionOf? (p : ProgramCtx) (unit name : String) : Option FuncInfo :=
  match p.functions.find? (fun f => f.name = name && f.static && f.unit = unit) with
  | some f => some f
  | none => p.functions.find? (fun f => f.name = name && !f.static)

/-- A project file-scope object visible from `unit`, with the same linkage
rule. -/
def globalOf? (p : ProgramCtx) (unit name : String) : Option VarInfo :=
  match p.globals.find? (fun g => g.name = name && g.static && g.unit = unit) with
  | some g => some g
  | none => p.globals.find? (fun g => g.name = name && !g.static)

/-- The constants of all enums as a flat list. -/
def enumConstants (p : ProgramCtx) : List (String × Int) :=
  p.enums.flatMap (fun e => e.constants)

end ProgramCtx

/-- The per-unit checking environment: the whole-program table, the unit being
checked, and the visible local bindings (innermost first). -/
structure Ctx where
  prog : ProgramCtx
  unit : String
  locals : List (String × CTy) := []
deriving Repr, Inhabited

namespace Ctx

/-- A visible local binding. -/
def localOf? (c : Ctx) (name : String) : Option CTy :=
  (c.locals.find? (fun e => e.1 = name)).map (fun e => e.2)

/-- Push a binding in front of the visible set. -/
def push (c : Ctx) (name : String) (ty : CTy) : Ctx :=
  { c with locals := (name, ty) :: c.locals }

end Ctx

/-- Build a refusal in a context. -/
def failAt (ctx : Ctx) (construct : String) (loc : CerbLocation.Loc)
    (reason : String) : Except AdmitError α :=
  AdmitError.of ctx.unit construct loc reason

/-- The library objects the recorded code names directly. `stderr`, `stdout`
and `stdin` have the recorded C library's `struct _IO_FILE *` type, which is an
opaque record: the closure only passes it to library calls, never dereferences
it. -/
def libraryGlobalTy (name : String) : Option CTy :=
  match name with
  | "stderr" | "stdout" | "stdin" => some (.ptr (.opaque "_IO_FILE"))
  | _ => none

/-- The type a `libSig` result denotes. -/
def libResultTy (ret : STy) : CTy := CTy.ofSTy ret

/-! ## Constant expressions -/

/-- Parse an integer literal body in the C spelling the importer records:
decimal, `0x` hexadecimal, `0b` binary, or a leading-zero octal. -/
def parseNatText (s : String) : Option Nat :=
  let dec (cs : List Char) : Option Nat :=
    cs.foldl (fun acc c =>
      match acc with
      | none => none
      | some n =>
          if '0' ≤ c && c ≤ '9' then some (n * 10 + (c.toNat - 48)) else none) (some 0)
  match s.toList with
  | '0' :: ('x' :: rest) =>
      rest.foldl (fun acc c =>
        match acc with
        | none => none
        | some n =>
            if '0' ≤ c && c ≤ '9' then some (n * 16 + (c.toNat - 48))
            else if 'a' ≤ c && c ≤ 'f' then some (n * 16 + (c.toNat - 87))
            else if 'A' ≤ c && c ≤ 'F' then some (n * 16 + (c.toNat - 55))
            else none) (some 0)
  | '0' :: ('X' :: rest) =>
      rest.foldl (fun acc c =>
        match acc with
        | none => none
        | some n =>
            if '0' ≤ c && c ≤ '9' then some (n * 16 + (c.toNat - 48))
            else if 'a' ≤ c && c ≤ 'f' then some (n * 16 + (c.toNat - 87))
            else if 'A' ≤ c && c ≤ 'F' then some (n * 16 + (c.toNat - 55))
            else none) (some 0)
  | '0' :: ('b' :: rest) =>
      rest.foldl (fun acc c =>
        match acc with
        | none => none
        | some n => if c = '0' then some (n * 2) else if c = '1' then some (n * 2 + 1) else none)
        (some 0)
  | '0' :: ('B' :: rest) =>
      rest.foldl (fun acc c =>
        match acc with
        | none => none
        | some n => if c = '0' then some (n * 2) else if c = '1' then some (n * 2 + 1) else none)
        (some 0)
  | '0' :: rest =>
      if rest.isEmpty then some 0
      else rest.foldl (fun acc c =>
        match acc with
        | none => none
        | some n => if '0' ≤ c && c ≤ '7' then some (n * 8 + (c.toNat - 48)) else none) (some 0)
  | cs => dec cs

/-- Decode a character constant body (the text between the quotes) to its
value. A multi-character constant has no admitted meaning. -/
def decodeCharBody (body : String) : Option Int :=
  match body.toList with
  | [] => none
  | ['\\', c] =>
      match c with
      | 'n' => some 10 | 't' => some 9 | 'r' => some 13 | '0' => some 0
      | 'a' => some 7 | 'b' => some 8 | 'f' => some 12 | 'v' => some 11
      | '\\' => some 92 | '\'' => some 39 | '"' => some 34 | '?' => some 63
      | _ =>
          if '0' ≤ c && c ≤ '7' then some (Int.ofNat (c.toNat - 48)) else none
  | '\\' :: 'x' :: rest =>
      (parseNatText ("0x" ++ String.ofList rest)).map (fun n => Int.ofNat (n % 256))
  | c :: rest =>
      if rest.isEmpty then some (Int.ofNat (c.toNat % 256)) else none

/-- Decode escape-carrying text (the importer's string chunks joined) to the
byte values it spells. The fuel bounds the walk; it starts at the text's own
length, so the defensive exhaustion case is unreachable. -/
def decodeStringGo : Nat → List Char → Option (List Nat)
  | 0, _ => none
  | _, [] => some []
  | f + 1, '\\' :: 'x' :: rest =>
      let hex := rest.takeWhile (fun c => (('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') ||
        ('A' ≤ c && c ≤ 'F')))
      let rem := rest.drop hex.length
      match parseNatText ("0x" ++ String.ofList hex), decodeStringGo f rem with
      | some n, some bs => some (n % 256 :: bs)
      | _, _ => none
  | f + 1, '\\' :: c :: rest =>
      if '0' ≤ c && c ≤ '7' then
        let oct := c :: rest.takeWhile (fun x => '0' ≤ x && x ≤ '7')
        let rem := rest.drop (oct.length - 1)
        match parseNatText ("0" ++ String.ofList oct), decodeStringGo f rem with
        | some n, some bs => some (n % 256 :: bs)
        | _, _ => none
      else
        let v : Option Nat :=
          match c with
          | 'n' => some 10 | 't' => some 9 | 'r' => some 13
          | 'a' => some 7 | 'b' => some 8 | 'f' => some 12 | 'v' => some 11
          | '\\' => some 92 | '\'' => some 39 | '"' => some 34 | '?' => some 63
          | _ => none
        match v, decodeStringGo f rest with
        | some b, some bs => some (b :: bs)
        | _, _ => none
  | f + 1, c :: rest =>
      match decodeStringGo f rest with
      | some bs => some (c.toNat % 256 :: bs)
      | none => none

/-- Decode a string literal body to bytes. -/
def decodeStringBody (chars : List Char) : Option (List Nat) :=
  decodeStringGo (chars.length + 1) chars

/-- Decode the importer's per-character string chunks into bytes. -/
def decodeStringChunks (chunks : List String) : Option (List Nat) :=
  decodeStringBody ((String.join chunks).toList)

/-- Evaluate a constant integer expression over the enumerators already known.
The forms are integer and character constants, enumerator names, unary
`+ - ~ !`, the arithmetic and bitwise binary operators, shifts, comparisons,
C-style casts, `sizeof` of a type or an expression (through the supplied
callbacks), and a ternary. Anything else is `none`, which the caller reports as
a refusal. -/
def evalConstIntWith (sizeofTy : type_name → Option Int)
    (sizeofExpr : cabs_expression → Option Int)
    (constants : List (String × Int)) : cabs_expression → Option Int
  | CabsExpression _ e =>
    match e with
    | CabsEconst (CabsInteger_const (text, _)) =>
        (parseNatText text).map Int.ofNat
    | CabsEconst (CabsCharacter_const (_, body)) => decodeCharBody body
    | CabsEident (Identifier _ name) =>
        (constants.find? (fun c => c.1 = name)).map (fun c => c.2)
    | CabsEsizeof_type tn => sizeofTy tn
    | CabsEsizeof_expr ex => sizeofExpr ex
    | CabsEunary op a =>
        match evalConstIntWith sizeofTy sizeofExpr constants a with
        | none => none
        | some x =>
            match op with
            | CabsPlus => some x
            | CabsMinus => some (-x)
            | CabsNot => some (if x = 0 then 1 else 0)
            | CabsBnot => some (-x - 1)
            | CabsAddress | CabsIndirection => none
    | CabsEcast _ a => evalConstIntWith sizeofTy sizeofExpr constants a
    | CabsEbinary op a b =>
        match evalConstIntWith sizeofTy sizeofExpr constants a,
            evalConstIntWith sizeofTy sizeofExpr constants b with
        | some x, some y =>
            match op with
            | CabsMul => some (x * y)
            | CabsDiv => if y = 0 then none else some (x / y)
            | CabsMod => if y = 0 then none else some (x % y)
            | CabsAdd => some (x + y)
            | CabsSub => some (x - y)
            | CabsShl => some (x * (2 : Int) ^ y.toNat)
            | CabsShr => some (x / (2 : Int) ^ y.toNat)
            | CabsLt => some (if x < y then 1 else 0)
            | CabsGt => some (if x > y then 1 else 0)
            | CabsLe => some (if x ≤ y then 1 else 0)
            | CabsGe => some (if x ≥ y then 1 else 0)
            | CabsEq => some (if x = y then 1 else 0)
            | CabsNe => some (if x ≠ y then 1 else 0)
            | CabsAnd => some (if x ≠ 0 && y ≠ 0 then 1 else 0)
            | CabsOr => some (if x ≠ 0 || y ≠ 0 then 1 else 0)
            | CabsBand =>
                if 0 ≤ x && 0 ≤ y then some (Int.ofNat (x.toNat &&& y.toNat)) else none
            | CabsBxor =>
                if 0 ≤ x && 0 ≤ y then some (Int.ofNat (x.toNat ^^^ y.toNat)) else none
            | CabsBor =>
                if 0 ≤ x && 0 ≤ y then some (Int.ofNat (x.toNat ||| y.toNat)) else none
        | _, _ => none
    | CabsEcondGNU a b =>
        match evalConstIntWith sizeofTy sizeofExpr constants a with
        | some x => if x ≠ 0 then some x else evalConstIntWith sizeofTy sizeofExpr constants b
        | none => none
    | CabsEcond c a b =>
        match evalConstIntWith sizeofTy sizeofExpr constants c with
        | some x =>
            if x ≠ 0 then evalConstIntWith sizeofTy sizeofExpr constants a
            else evalConstIntWith sizeofTy sizeofExpr constants b
        | none => none
    | _ => none

/-- Evaluate a constant integer expression with no `sizeof` spelling. -/
def evalConstInt (constants : List (String × Int)) (e : cabs_expression) : Option Int :=
  evalConstIntWith (fun _ => none) (fun _ => none) constants e

/-! ## Type-form resolution -/

/-- Resolve a `typeof` operand. The expression checker supplies it, so the
resolved type is the checked operand's type and never a guessed spelling. -/
abbrev TypeofFn := cabs_expression → Except AdmitError CTy

/-- Whether a specifier is one of the non-integer kinds, which must appear
alone in a specifier list. -/
def isComplexSpec : cabs_type_specifier_ → Bool
  | .TSpec_struct _ _ _ | .TSpec_union _ _ _ | .TSpec_enum _ _ _
  | .TSpec_name _ | .TSpec_typeof_expr _ | .TSpec_typeof_type _
  | .TSpec_float | .TSpec_double | .TSpec_Complex | .TSpec_Atomic _ => true
  | _ => false

/-- The name of the specifier kinds, for a refusal reason. -/
def specNames (ts : List cabs_type_specifier_) : String :=
  let one : cabs_type_specifier_ → String
    | .TSpec_void => "void" | .TSpec_char => "char" | .TSpec_short => "short"
    | .TSpec_int => "int" | .TSpec_long => "long" | .TSpec_float => "float"
    | .TSpec_double => "double" | .TSpec_signed => "signed" | .TSpec_unsigned => "unsigned"
    | .TSpec_Bool => "_Bool" | .TSpec_Complex => "_Complex"
    | .TSpec_Atomic _ => "_Atomic" | .TSpec_struct _ _ _ => "struct"
    | .TSpec_union _ _ _ => "union" | .TSpec_enum _ _ _ => "enum"
    | .TSpec_name _ => "typedef name" | .TSpec_typeof_expr _ => "typeof"
    | .TSpec_typeof_type _ => "typeof"
  String.intercalate " " (ts.map one)

/-- The integer type a specifier combination names, when it names one. -/
def integerType (ts : List cabs_type_specifier_) : Option CTy :=
  let has (f : cabs_type_specifier_ → Bool) : Bool := ts.any f
  let count (f : cabs_type_specifier_ → Bool) : Nat :=
    ts.foldl (fun n s => if f s then n + 1 else n) 0
  let unsigned := has (fun s => match s with | .TSpec_unsigned => true | _ => false)
  let signed := has (fun s => match s with | .TSpec_signed => true | _ => false)
  let longs := count (fun s => match s with | .TSpec_long => true | _ => false)
  let short := has (fun s => match s with | .TSpec_short => true | _ => false)
  let char := has (fun s => match s with | .TSpec_char => true | _ => false)
  let bool := has (fun s => match s with | .TSpec_Bool => true | _ => false)
  let void := has (fun s => match s with | .TSpec_void => true | _ => false)
  if ts.isEmpty then none
  else if void then
    if ts.length = 1 && !unsigned && !signed then some .void else none
  else if bool then
    if ts.length = 1 then some .u8 else none
  else if char then
    if ts.length ≤ 2 && longs = 0 && !short then
      some (if unsigned then .u8 else .i8)
    else none
  else if short then
    if longs = 0 && !char && !bool then
      some (if unsigned then .u16 else .i16)
    else none
  else if longs > 0 then
    if !short && !char && !bool then
      if unsigned then some .u64 else some .i64
    else none
  else some (if unsigned then .u32 else .i32)

/-- The object-model member list of a resolved record definition. -/
def convertFields (ctx : Ctx) (tag : String) (loc : CerbLocation.Loc)
    (fields : List (String × CTy × Option Nat)) : Except AdmitError (List Obj.Field) :=
  match fields with
  | [] => pure []
  | (name, ty, bw) :: rest =>
      match ty.toOTy? with
      | none =>
          failAt ctx "TSpec_struct" loc
            s!"record {tag} member {name} has type {CTy.fmt ty}, which has no object-model projection"
      | some oty => do
          let rs ← convertFields ctx tag loc rest
          pure (({ name, ty := oty, bitWidth := bw } : Obj.Field) :: rs)

mutual

/-- Resolve a specifier list (the `type_specifiers` of a declaration, type name
or member) to the type it spells. -/
def resolveSpecs (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (ts : List cabs_type_specifier) (loc : CerbLocation.Loc) : Except AdmitError CTy :=
  match fuel with
  | 0 => failAt ctx "TSpec" loc "type resolution fuel exhausted"
  | f + 1 =>
    match ts with
    | [] => failAt ctx "TSpec" loc "empty type specifier list"
    | _ =>
      let core := ts.map (fun s => match s with | TSpec _ x => x)
      if core.any isComplexSpec then
        match ts with
        | [TSpec sloc s] => resolveSpecial f ctx typeofC s sloc
        | _ => failAt ctx "TSpec" loc "several type specifiers include a record, enum, typedef or typeof"
      else
        match integerType core with
        | some t => .ok t
        | none => failAt ctx "TSpec" loc s!"no integer type for specifiers {specNames core}"

/-- Resolve the non-integer specifier forms. -/
def resolveSpecial (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (s : cabs_type_specifier_) (loc : CerbLocation.Loc) : Except AdmitError CTy :=
  match fuel with
  | 0 => failAt ctx "TSpec" loc "type resolution fuel exhausted"
  | f + 1 =>
    match s with
    | .TSpec_struct _ tag fields =>
        match tag, fields with
        | some (Identifier _ name), some decls => do
            let info ← packUnitRecord f ctx typeofC name loc decls
            pure info.cty
        | some (Identifier _ name), none =>
            match ctx.prog.recordOf? name with
            | some r => pure r.cty
            | none => pure (.opaque name)
        | none, _ => failAt ctx "TSpec_struct" loc "anonymous struct is outside the admitted surface"
    | .TSpec_union _ _ _ =>
        failAt ctx "TSpec_union" loc "unions are outside the admitted surface"
    | .TSpec_enum _ tag enumerators =>
        match tag, enumerators with
        | some (Identifier _ name), some _ => .ok (.enum name .i32)
        | some (Identifier _ name), none =>
            match ctx.prog.enumOf? name with
            | some e => pure (.enum name e.base)
            | none => failAt ctx "TSpec_enum" loc s!"unknown enum tag {name}"
        | none, _ => failAt ctx "TSpec_enum" loc "anonymous enum is outside the admitted surface"
    | .TSpec_name (Identifier _ name) =>
        match ctx.prog.typedefOf? name with
        | some t => pure t
        | none => failAt ctx "TSpec_name" loc s!"unknown typedef {name}"
    | .TSpec_typeof_expr e => typeofC e
    | .TSpec_typeof_type tn => resolveTypeName f ctx typeofC tn loc
    | .TSpec_float => failAt ctx "TSpec_float" loc "floating types are outside the admitted surface"
    | .TSpec_double => failAt ctx "TSpec_double" loc "floating types are outside the admitted surface"
    | .TSpec_Complex => failAt ctx "TSpec_Complex" loc "complex types are outside the admitted surface"
    | .TSpec_Atomic _ => failAt ctx "TSpec_Atomic" loc "atomic types are outside the admitted surface"
    | _ => failAt ctx "TSpec" loc "unexpected specifier shape"

/-- Resolve a declaration's specifiers plus optional declarator. -/
def resolveTypeForm (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (specs : specifiers) (loc : CerbLocation.Loc) (decl : Option declarator) :
    Except AdmitError CTy :=
  match fuel with
  | 0 => failAt ctx "Declaration_base" loc "type resolution fuel exhausted"
  | f + 1 => do
      let base ← resolveSpecs f ctx typeofC specs.type_specifiers loc
      match decl with
      | none => pure base
      | some d => resolveDeclarator f ctx typeofC base d

/-- Resolve a type name. -/
def resolveTypeName (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (tn : type_name) (loc : CerbLocation.Loc) : Except AdmitError CTy :=
  match fuel with
  | 0 => failAt ctx "Type_name" loc "type resolution fuel exhausted"
  | f + 1 =>
      match tn with
      | .Type_name _ specs _ _ abs => do
          let base ← resolveSpecs f ctx typeofC specs loc
          match abs with
          | none => pure base
          | some a => resolveAbstract f ctx typeofC base a

/-- Resolve a declarator around a base type. -/
def resolveDeclarator (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (base : CTy) (d : declarator) : Except AdmitError CTy :=
  match fuel with
  | 0 => failAt ctx "Declarator" (declaratorLoc d) "type resolution fuel exhausted"
  | f + 1 =>
      match d with
      | .Declarator p dd =>
          if declaratorDepth d > maxPointerDepth then
            failAt ctx "Declarator" (declaratorLoc d)
              s!"pointer depth {declaratorDepth d} exceeds the admitted {maxPointerDepth}"
          else resolveDirect f ctx typeofC (applyPointers p base) dd

/-- Resolve a direct declarator around a base type. -/
def resolveDirect (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (base : CTy) (dd : direct_declarator) : Except AdmitError CTy :=
  match fuel with
  | 0 => failAt ctx "direct_declarator" (directLoc dd) "type resolution fuel exhausted"
  | f + 1 =>
      match dd with
      | .DDecl_identifier _ _ => pure base
      | .DDecl_declarator d => resolveDeclarator f ctx typeofC base d
      | .DDecl_array inner arr => do
          let base ← arrayTy f ctx typeofC base arr
          resolveDirect f ctx typeofC base inner
      | .DDecl_function inner ptl => do
          let base ← funcTy f ctx typeofC base ptl
          resolveDirect f ctx typeofC base inner

/-- Apply an array suffix. -/
def arrayTy (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (base : CTy) (arr : array_declarator) : Except AdmitError CTy :=
  match fuel with
  | 0 => failAt ctx "ADecl" (arrayDeclLoc arr) "type resolution fuel exhausted"
  | f + 1 =>
      match arr with
      | .ADecl _ _ _ _ size =>
          match size with
          | none => pure (.array base 0)
          | some (.ADeclSize_asterisk) =>
              failAt ctx "ADeclSize_asterisk" (arrayDeclLoc arr)
                "variable-length arrays are outside the admitted surface"
          | some (.ADeclSize_expression e) =>
              match evalConstInt ctx.prog.enumConstants e with
              | some n =>
                  if n < 0 then
                    failAt ctx "ADeclSize_expression" (cabsExprLoc e) "negative array length"
                  else pure (.array base n.toNat)
              | none =>
                  failAt ctx "ADeclSize_expression" (cabsExprLoc e)
                    "array length is not a constant expression"

/-- Apply a function suffix. A lone unnamed `void` parameter means no
parameters. Parameters decay. -/
def funcTy (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (ret : CTy) (ptl : parameter_type_list) : Except AdmitError CTy :=
  match fuel with
  | 0 => failAt ctx "Params" CerbLocation.Loc.unknown "type resolution fuel exhausted"
  | f + 1 =>
      match ptl with
      | .Params ps variadic _ => do
          let rs ← resolveParamList f ctx typeofC ps
          match rs with
          | [(none, .void)] => pure (.func ret [] variadic)
          | _ =>
              if rs.any (fun p => p.2.isVoid) then
                failAt ctx "PDeclaration" CerbLocation.Loc.unknown
                  "a parameter of type void must be the only parameter and unnamed"
              else pure (.func ret (rs.map (fun p => p.2.decay)) variadic)

/-- Resolve a parameter list. -/
def resolveParamList (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (ps : List parameter_declaration) : Except AdmitError (List (Option String × CTy)) :=
  match fuel with
  | 0 => failAt ctx "Params" CerbLocation.Loc.unknown "type resolution fuel exhausted"
  | f + 1 =>
      match ps with
      | [] => pure []
      | p :: rest => do
          let r ← resolveParam f ctx typeofC p
          let rs ← resolveParamList f ctx typeofC rest
          pure (r :: rs)

/-- Resolve one parameter. -/
def resolveParam (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (p : parameter_declaration) : Except AdmitError (Option String × CTy) :=
  match fuel with
  | 0 => failAt ctx "PDeclaration" CerbLocation.Loc.unknown "type resolution fuel exhausted"
  | f + 1 =>
      match p with
      | .PDeclaration_decl _ specs d => do
          let t ← resolveTypeForm f ctx typeofC specs (declaratorLoc d) (some d)
          pure (declaratorName? d, t)
      | .PDeclaration_abs_decl _ specs abs => do
          let base ← resolveSpecs f ctx typeofC specs.type_specifiers CerbLocation.Loc.unknown
          match abs with
          | none => pure (none, base)
          | some a => do
              let t ← resolveAbstract f ctx typeofC base a
              pure (none, t)

/-- Resolve an abstract declarator. -/
def resolveAbstract (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (base : CTy) (a : abstract_declarator) : Except AdmitError CTy :=
  match fuel with
  | 0 => failAt ctx "abstract_declarator" CerbLocation.Loc.unknown "type resolution fuel exhausted"
  | f + 1 =>
      if abstractDepth a > maxPointerDepth then
        failAt ctx "abstract_declarator" CerbLocation.Loc.unknown
          s!"pointer depth {abstractDepth a} exceeds the admitted {maxPointerDepth}"
      else
        match a with
        | .AbsDecl_pointer p => pure (applyPointers p base)
        | .AbsDecl_direct p dad => resolveDAD f ctx typeofC (applyPointers p base) dad

/-- Resolve a direct abstract declarator. -/
def resolveDAD (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (base : CTy) (dad : direct_abstract_declarator) : Except AdmitError CTy :=
  match fuel with
  | 0 => failAt ctx "direct_abstract_declarator" CerbLocation.Loc.unknown "type resolution fuel exhausted"
  | f + 1 =>
      match dad with
      | .DAbs_abs_declarator a => resolveAbstract f ctx typeofC base a
      | .DAbs_array inner arr => do
          let base ← arrayTy f ctx typeofC base arr
          match inner with
          | none => pure base
          | some inner => resolveDAD f ctx typeofC base inner
      | .DAbs_function inner ptl => do
          let base ← funcTy f ctx typeofC base ptl
          match inner with
          | none => pure base
          | some inner => resolveDAD f ctx typeofC base inner

/-- Resolve a project struct definition's members and check them against the
pinned row for the tag. The tag must be one of the object model's nine records
or one of the eight system-header records: a project definition of a tag with
no pinned member table is refused, because its layout would otherwise be
invented. -/
def packUnitRecord (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (tag : String) (loc : CerbLocation.Loc) (decls : List struct_declaration) :
    Except AdmitError RecordInfo :=
  match fuel with
  | 0 => failAt ctx "TSpec_struct" loc "record resolution fuel exhausted"
  | f + 1 => do
      let fields ← packStructDecls f ctx typeofC decls
      let otys ← convertFields ctx tag loc fields
      let derived := packRecord { name := tag, kind := .struct, fields := otys }
      match recordInfoOf? tag with
      | some pinned =>
          match derived with
          | some (size, align, fls) =>
              if size = pinned.size && align = pinned.align && fls == pinned.fields then
                pure pinned
              else
                let spell (f : FieldLayout) : String :=
                  s!"{f.name}@{f.offset}:{CTy.fmt (CTy.ofOTy f.ty)}#{f.bitOffset}/{f.bitWidth}"
                let fieldDiff :=
                  let names := fls.map (fun f => f.name)
                  match names.find? (fun n =>
                    match fls.find? (fun f => f.name = n), pinned.fields.find? (fun f => f.name = n) with
                    | some a, some b => a != b
                    | _, _ => true) with
                  | some n =>
                      let sa := (fls.find? (fun (f : FieldLayout) => f.name = n)).map spell |>.getD "?"
                      let sb := (pinned.fields.find? (fun (f : FieldLayout) => f.name = n)).map spell |>.getD "?"
                      s!"; member {n}: emitted {sa}, pinned {sb}"
                  | none => s!"; members {String.intercalate ", " (fls.map spell)} vs {String.intercalate ", " (pinned.fields.map spell)}"
                failAt ctx "TSpec_struct" loc
                  s!"the emitted definition of record {tag} packs to size {size}, align {align}, which disagrees with the pinned row (size {pinned.size}, align {pinned.align}){fieldDiff}"
          | none =>
              failAt ctx "TSpec_struct" loc s!"the emitted definition of record {tag} has a malformed member"
      | none =>
          failAt ctx "TSpec_struct" loc
            s!"record {tag} has no pinned member table; refusing to invent its layout"

/-- Resolve a struct definition's members in declaration order. -/
def packStructDecls (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (decls : List struct_declaration) : Except AdmitError (List (String × CTy × Option Nat)) :=
  match fuel with
  | 0 => failAt ctx "struct_declaration" CerbLocation.Loc.unknown "record resolution fuel exhausted"
  | f + 1 =>
      match decls with
      | [] => pure []
      | d :: rest => do
          let here ← match d with
            | .Struct_assert _ =>
                failAt ctx "Struct_assert" CerbLocation.Loc.unknown
                  "a static assertion inside a record is outside the admitted surface"
            | .Struct_declaration _ _ specs _ _ sdecls => do
                let base ← resolveSpecs f ctx typeofC specs CerbLocation.Loc.unknown
                resolveStructDecls f ctx typeofC base sdecls
          let tail ← packStructDecls f ctx typeofC rest
          pure (here ++ tail)

/-- Resolve one member-declaration group. -/
def resolveStructDecls (fuel : Nat) (ctx : Ctx) (typeofC : TypeofFn)
    (base : CTy) (sdecls : List struct_declarator) :
    Except AdmitError (List (String × CTy × Option Nat)) :=
  match fuel with
  | 0 => failAt ctx "struct_declarator" CerbLocation.Loc.unknown "record resolution fuel exhausted"
  | f + 1 =>
      match sdecls with
      | [] => pure []
      | sd :: rest => do
          let here ← match sd with
            | .SDecl_simple d => do
                let t ← resolveDeclarator f ctx typeofC base d
                match declaratorName? d with
                | some name => pure [(name, t, none)]
                | none => failAt ctx "SDecl_simple" (declaratorLoc d) "a record member has no name"
            | .SDecl_bitfield d w =>
                match d with
                | none =>
                    failAt ctx "SDecl_bitfield" CerbLocation.Loc.unknown
                      "an unnamed bitfield is outside the admitted surface"
                | some dd => do
                    let t ← resolveDeclarator f ctx typeofC base dd
                    match declaratorName? dd, evalConstInt ctx.prog.enumConstants w with
                    | some name, some n =>
                        if n < 0 || n.toNat > 8 * CTy.sizeOf t then
                          failAt ctx "SDecl_bitfield" (cabsExprLoc w)
                            s!"bitfield width {n} does not fit {CTy.fmt t}"
                        else pure [(name, t, some n.toNat)]
                    | none, _ =>
                        failAt ctx "SDecl_bitfield" (cabsExprLoc w)
                          "an unnamed bitfield is outside the admitted surface"
                    | _, none =>
                        failAt ctx "SDecl_bitfield" (cabsExprLoc w)
                          "bitfield width is not a constant"
          let tail ← resolveStructDecls f ctx typeofC base rest
          pure (here ++ tail)

end

/-! ## The relations the expression rules use -/

/-- C assignment compatibility, re-exported under the admission vocabulary. -/
def assignableC : CTy → CTy → Bool := CTy.assignable

/-- The merged type of two arms of a conditional. -/
def commonType : CTy → CTy → Option CTy := CTy.commonType

end Sealean.C.Source.Admission
