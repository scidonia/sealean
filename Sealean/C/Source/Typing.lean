/-
The C typing judgment of the admitted source subset, its decision procedure,
and the annotation algorithm the reader uses.

The judgment is relational and syntax-directed: one rule per form, with the
rule's conclusion fixing the type annotation the node carries. A rule's
premises are decidable side conditions on the *annotations of its subterms*,
so a node's rule can be applied without deriving a typing for the whole
program, which is what later proof work over a single node needs.

Two functions sit next to the judgment. `checkExpr`/`checkLValue`/`checkStmt`
decide it: the checker's clause for a form is exactly that form's rule
premises, and `checkProgram_sound` proves the forward direction
(`checkProgram p = true → ProgramTyping p`). The converse is not claimed: a
program the checker refuses carries no typing conclusion, and nothing here
says the checker is the only typing witness. `inferExpr`/`inferStmt` produce
the annotations in the first place; the reader parses the C text into the
untyped forms below, calls them, and the kernel then decides the checker over
the term they produced, so the annotations the reader picked are checked rather
than trusted.

Assignment is type-based, as C's assignment conversion is: the identity, any
integer-to-integer conversion, two identical pointer types, or the `void *`
object-pointer conversions in both directions (`Assignable.voidPtr` and
`Assignable.ptrVoid`). The decision procedure `assignable` admits those pairs
and `assignable_sound` proves it sound. Whether a particular conversion
preserves the value is a fact about a run, not a typing premise; the shipped
bodies assign `int` expressions to `uint64_t` locals, and that conversion is
an integer conversion whatever the value.

The judgment also types the added forms: a `block` body under its declarations
with the *enclosing* environment as the conclusion and a freshness side
condition on those declarations; a `declArray` at `.array t n` with an integral
element type and assignable initializer elements; the four layout expressions
`sizeofType`/`sizeofExpr`/`alignofType`/`offsetofField` at `u64`, with a
non-`void` operand rule and the registry premise of `offsetofCheck`; and
array-to-pointer decay in `Assignable` and in `LibAssignable.objArray` for a
library object-pointer parameter. `constEval` folds the constant fragment and
`constTrue` decides a static assertion's condition; `constEval_sound` states
that the constant value is the runtime value.

Library calls can also be resolved through a typed-call contract registry:
`resolveTypedCall` looks a symbol up in an `ExternRegistry` and requires its
contract signature to agree with `libSig` where the frozen table declares the
name, and `checkCallTypes` checks argument count, argument types and
destination assignability with named `ResolveError` diagnostics. The
registry-aware forms `StmtTypingWithExtern`/`checkStmtWithExtern`/
`inferStmtWithExtern` (with `FuncTypingWithExtern`, `ProgramTypingWithExtern`,
`checkProgramWithExtern`, `inferFuncWithExtern` and
`inferProgramWithExtern`) use that resolution rule; the shipped `*With` and
bare forms remain on `libSig`.
-/

import Sealean.C.Source.Syntax
import Sealean.C.Source.ExternContract

namespace Sealean.C.Source

/-! ## The untyped forms the reader produces -/

/-- An untyped source expression: what the parser reads before the typing
algorithm annotates each node. -/
inductive UExpr where
  | num (n : Nat)
  /-- An unsuffixed hexadecimal literal, typed by `STy.hexNumTy`. -/
  | hexNum (n : Nat)
  | var (x : VarName)
  | index (a i : UExpr)
  | un (op : SUnOp) (a : UExpr)
  | arith (op : SArithOp) (a b : UExpr)
  | cmp (op : SCmpOp) (a b : UExpr)
  | land (a b : UExpr)
  | lor (a b : UExpr)
  | cond (c a b : UExpr)
  | shift (op : SShiftOp) (a b : UExpr)
  | cast (a : UExpr) (t : STy)
  | addrOfIndex (a i : UExpr)
  /-- The size in bytes of a type. -/
  | sizeofType (t : STy)
  /-- The size in bytes of an expression's declared type. -/
  | sizeofExpr (e : UExpr)
  /-- The alignment in bytes of a type. -/
  | alignofType (t : STy)
  /-- The byte offset of a registered struct field. -/
  | offsetofField (base : STy) (fname : String) (off : Nat)
  /-- `*p++` as a value, naming the incremented pointer. The source subset has
  no side-effecting expression, so the reader must lower it before typing;
  `inferExpr` refuses it. -/
  | postIncDeref (x : VarName)
  /-- A field load named by the field alone; inference resolves the offset and
  the field type from the base's struct type and the layout registry. -/
  | fieldLoad (base : UExpr) (fname : String)
  /-- A field address `&base->fname`; inference resolves the offset and the
  field type from the base's struct type and the layout registry. -/
  | addrOfField (base : UExpr) (fname : String)
deriving Repr, DecidableEq

/-- An untyped assignment target. -/
inductive ULValue where
  | var (x : VarName)
  | index (a i : UExpr)
  /-- A field store target `base->fname`; inference lowers it to the index-0
  lvalue over the field address. -/
  | field (base : UExpr) (fname : String)
deriving Repr, DecidableEq

/-- An untyped source statement. -/
inductive UStmt where
  | skip
  | seq (a b : UStmt)
  | decl (x : VarName) (t : STy) (init : UExpr)
  /-- A declaration with no initializer; the local binds an undefined value. -/
  | declUninit (x : VarName) (t : STy)
  /-- A local array declaration with an optional braced initializer. -/
  | declArray (x : VarName) (t : STy) (n : Nat) (init : Option (List UExpr))
  /-- A block, whose declarations are scoped to it. -/
  | block (body : UStmt)
  | assign (lv : ULValue) (rhs : UExpr)
  /-- `lv op= rhs`. `+=` and `-=` are admitted. The lowering repeats the lvalue
  expression, which is pure in the admitted subset, so no observable effect is
  duplicated. -/
  | assignOp (op : SArithOp) (lv : ULValue) (rhs : UExpr)
  | ite (c : UExpr) (t e : UStmt)
  | loop (c : UExpr) (body : UStmt)
  /-- `do body while (c)`. -/
  | doWhile (body : UStmt) (c : UExpr)
  | ret (e : Option UExpr)
  | call (f : String) (args : List UExpr) (dest : Option VarName)
  /-- A library call, so no program function is looked up. Legacy inference
  (`inferStmt`/`inferProgram`) resolves the callee through `libSig`; registry-
  aware inference (`inferStmtWithExtern`/`inferProgramWithExtern`) resolves it
  through the supplied `ExternRegistry`, admitting downstream-only names absent
  from `libSig`. -/
  | externCall (name : String) (args : List UExpr) (dest : Option VarName)
deriving Repr

namespace UStmt

/-- `for (init; c; post) body` at the untyped layer, with the same exact
lowering as `SStmt.forLoop`: a declaration initializer is wrapped in a block,
an expression initializer is a `seq` at the enclosing scope. -/
def forLoop (init : Option UStmt) (c : UExpr) (post : Option UStmt)
    (body : UStmt) : UStmt :=
  let inner := .loop c (match post with | none => body | some p => .seq body p)
  match init with
  | none => inner
  | some i =>
      match i with
      | .decl _ _ _ | .declUninit _ _ => .block (.seq i inner)
      | _ => .seq i inner

end UStmt

/-- An untyped source function definition. -/
structure UFunc where
  name : String
  ret : STy
  params : List (String × STy)
  body : UStmt
deriving Repr

/-- A function signature: its name, return type and parameter types, in the
order a call supplies its arguments. -/
abbrev FuncSig := String × STy × List STy

/-- The signatures of a program's functions. -/
def sigsOf (fs : List UFunc) : List FuncSig :=
  fs.map (fun f => (f.name, f.ret, f.params.map (·.2)))

/-- The signature of a function by name. -/
def lookupSig (sigs : List FuncSig) (f : String) : Option (STy × List STy) :=
  match sigs.find? (fun s => s.1 = f) with
  | some s => some (s.2.1, s.2.2)
  | none => none

/-! ## Assignability and promotion -/

/-- C's assignment conversion, as a relation: the identity, any
integer-to-integer conversion, two identical pointer types (`const` having
been dropped), array-to-pointer decay of an array to a pointer to its element
type, and the `void *` object-pointer conversions in both directions.
Integer/pointer mixing is not assignable; identity is the only array-to-array
pair, and no admitted lvalue has an array type. -/
inductive Assignable : STy → STy → Prop where
  /-- A type is assignable to itself. -/
  | refl (t : STy) : Assignable t t
  /-- Any integral type converts to any integral type. -/
  | integral {s d : STy} (hs : s.isIntegral = true) (hd : d.isIntegral = true) :
      Assignable s d
  /-- An array decays to a pointer to its element type. -/
  | decay {t : STy} {n : Nat} : Assignable (.array t n) (.ptr t)
  /-- A `void *` value converts to any object-pointer type. -/
  | voidPtr {t : STy} : Assignable (.ptr .void) (.ptr t)
  /-- Any object-pointer value converts to `void *`. -/
  | ptrVoid {t : STy} : Assignable (.ptr t) (.ptr .void)

/-- The decision procedure for `Assignable`. -/
def assignable (src dst : STy) : Bool :=
  decide (src = dst) || (src.isIntegral && dst.isIntegral) ||
    (match src, dst with
     | .ptr τ, .ptr σ => decide (τ = σ) || decide (τ = .void) || decide (σ = .void)
     | .array τ _, .ptr σ => decide (τ = σ)
     | _, _ => false)

/-- The decision procedure accepts only assignable pairs. -/
theorem assignable_sound {src dst : STy} (h : assignable src dst = true) :
    Assignable src dst := by
  unfold assignable at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [decide_eq_true_eq] at h
      cases h
      exact Assignable.refl _
    · rw [Bool.and_eq_true] at h
      exact Assignable.integral h.1 h.2
  · cases src with
    | ptr τ =>
        cases dst with
        | ptr σ =>
            rw [Bool.or_eq_true] at h
            rcases h with h | h
            · rw [Bool.or_eq_true] at h
              rcases h with h | h
              · rw [decide_eq_true_eq] at h
                cases h
                exact Assignable.refl _
              · rw [decide_eq_true_eq] at h
                cases h
                exact Assignable.voidPtr
            · rw [decide_eq_true_eq] at h
              cases h
              exact Assignable.ptrVoid
        | _ => simp at h
    | array τ n =>
        cases dst with
        | ptr σ =>
            rw [decide_eq_true_eq] at h
            cases h
            exact Assignable.decay
        | _ => simp at h
    | _ => simp at h

/-- A `void *` value is assignable to a `uint8_t *` destination. -/
theorem void_ptr_assignable : assignable (.ptr .void) (.ptr .u8) = true := by
  decide

/-- C's explicit cast, as a relation: any integral type converts to any
integral type, and any object pointer converts to any object pointer. The
conversion of an integer to a pointer or a pointer to an integer is
implementation-defined and not admitted. -/
inductive Castable : STy → STy → Prop where
  /-- An integral type converts to an integral type. -/
  | integral {s d : STy} (hs : s.isIntegral = true) (hd : d.isIntegral = true) :
      Castable s d
  /-- An object pointer converts to an object pointer. -/
  | ptr {s d : STy} (hs : s.isPointer = true) (hd : d.isPointer = true) :
      Castable s d

/-- The decision procedure for `Castable`. -/
def castable (src dst : STy) : Bool :=
  (src.isIntegral && dst.isIntegral) || (src.isPointer && dst.isPointer)

/-- The decision procedure accepts only castable pairs. -/
theorem castable_sound {src dst : STy} (h : castable src dst = true) :
    Castable src dst := by
  unfold castable at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Bool.and_eq_true] at h
    exact Castable.integral h.1 h.2
  · rw [Bool.and_eq_true] at h
    exact Castable.ptr h.1 h.2

/-- A syntactically null pointer constant: the integer constant zero in its
`int` type, or a cast of a null pointer constant to a pointer type. -/
def isNullConst : SExpr → Bool
  | .num 0 .int => true
  | .hexNum 0 .int => true
  | .cast a t => isNullConst a && t.isPointer
  | _ => false

/-- The explicit-cast relation the typing rule uses: a castable pair of types,
or a syntactically null pointer constant converted to a pointer type. -/
inductive CastableExpr (a : SExpr) (t : STy) : Prop where
  /-- An integral-to-integral or object-pointer-to-object-pointer cast. -/
  | ofCastable (hc : Castable a.ty t)
  /-- The integer constant zero, or a cast of it to pointers, as a pointer
  value. -/
  | nullCast (h : isNullConst a = true) (hp : t.isPointer = true)

/-- The decision procedure for `CastableExpr`. -/
def castableExprBool (a : SExpr) (t : STy) : Bool :=
  castable a.ty t || (isNullConst a && t.isPointer)

/-- The decision procedure accepts only `CastableExpr` pairs. -/
theorem castableExpr_sound {a : SExpr} {t : STy}
    (h : castableExprBool a t = true) : CastableExpr a t := by
  unfold castableExprBool at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact CastableExpr.ofCastable (castable_sound h)
  · rw [Bool.and_eq_true] at h
    exact CastableExpr.nullCast h.1 h.2

/-- The integer promotion as a relation: a type below `int`'s rank becomes
`int`, every other type is its own promotion. -/
inductive Promote : STy → STy → Prop where
  /-- A type below `int`'s rank promotes to `int`. -/
  | narrow (t : STy) (h : t.rank < 32) : Promote t .int
  /-- A type at or above `int`'s rank is its own promotion. -/
  | wide (t : STy) (h : ¬ t.rank < 32) : Promote t t

/-- The decision procedure for `Promote`. -/
def promotionB (t u : STy) : Bool := decide (u = t.promote)

/-- The decision procedure accepts only promotions. -/
theorem promotionB_sound {t u : STy} (h : promotionB t u = true) : Promote t u := by
  unfold promotionB at h
  rw [decide_eq_true_eq] at h
  cases h
  unfold STy.promote
  by_cases hlt : t.rank < 32
  · rw [ite_eq_left hlt]
    exact Promote.narrow t hlt
  · rw [ite_eq_right hlt]
    exact Promote.wide t hlt

/-! ## The layout registry and the library signature table -/

/-- A struct field in the front end's layout projection: its name, its byte
offset and its type. -/
abbrev Field := String × Nat × STy

/-- The accessed fields of `struct WalIndexHdr`, with the offsets of the pinned
size/offset table. This is the accessed-field projection only: the complete
tables stay in `docs/planning/wal-source-pin.md` §2 and
`docs/planning/pillow-source-pin.md` §2. -/
def walIndexHdrFields : List Field :=
  [("bigEndCksum", 13, .u8),
   ("aFrameCksum", 24, .array .u32 2),
   ("aSalt", 32, .array .u32 2)]

/-- The accessed fields of `struct Wal`. -/
def walFields : List Field :=
  [("hdr", 72, .struct "WalIndexHdr" 48 4),
   ("szPage", 56, .u32)]

/-- The accessed fields of the 13.0.0 `struct ImagingCodecStateInstance`
(`c/pillow/imaging_codec_state.h`; offsets from `c/pillow/layout_probe.c`). -/
def jpegCodecFields130 : List Field :=
  [("xsize", 24, .int), ("bytes", 52, .int),
   ("buffer", 64, .ptr .u8), ("context", 72, .ptr .void)]

/-- The accessed fields of the 12.3.0 `struct ImagingCodecStateInstance`
(`c/pillow/imaging_codec_state_12.h`; offsets from `c/pillow/layout_probe_12.c`). -/
def jpegCodecFields123 : List Field :=
  [("xsize", 24, .int), ("bytes", 52, .int),
   ("buffer", 56, .ptr .u8), ("context", 64, .ptr .void)]

/-- The accessed field of `JPEGSTATE` (`c/pillow/jpeg_state.h`). -/
def jpegStateFields : List Field :=
  [("cinfo", 16, .struct "jpeg_decompress_struct" 632 8)]

/-- The accessed fields of `struct jpeg_decompress_struct`. -/
def jpegDecompressFields : List Field :=
  [("output_width", 136, .u32), ("output_components", 148, .int)]

/-- The accessed fields of `struct passwd`, the host C library's LP64 record
(`/usr/include/pwd.h`): the two fields the check path reads. -/
def passwdFields : List Field :=
  [("pw_name", 0, .ptr .u8), ("pw_uid", 16, .u32)]

/-- The accessed fields of `struct map_range` (`lib/idmapping.h:14-18`). -/
def mapRangeFields : List Field :=
  [("upper", 0, .u64), ("lower", 8, .u64), ("count", 16, .u64)]

/-- A layout registry: a struct's name to its size, alignment and accessed
fields. A registry is a plain value, so a supplied registry and the shipped one
coexist without global mutation. -/
abbrev LayoutRegistry := String → Option (Nat × Nat × List Field)

/-- The front-end layout registry: a struct's name to its size, alignment and
accessed fields. The complete size/offset tables are the pinned ones
(`docs/planning/wal-source-pin.md` §2, `docs/planning/pillow-source-pin.md` §2
and `docs/planning/newuidmap-source-pin.md` §2); this table carries the fields
the admitted bodies access. A name outside the table has no known layout and no
field rule applies. -/
def structInfo : LayoutRegistry
  | "Wal" => some (144, 8, walFields)
  | "WalIndexHdr" => some (48, 4, walIndexHdrFields)
  | "ImagingCodecStateInstance130" => some (88, 8, jpegCodecFields130)
  | "ImagingCodecStateInstance123" => some (80, 8, jpegCodecFields123)
  | "JPEGSTATE" => some (1080, 8, jpegStateFields)
  | "jpeg_decompress_struct" => some (632, 8, jpegDecompressFields)
  | "passwd" => some (48, 8, passwdFields)
  | "map_range" => some (24, 8, mapRangeFields)
  | _ => none

/-- The shipped layout registry: the unchanged `structInfo` table, the default
of every shipped typing, checking and inference function. -/
abbrev shippedRegistry : LayoutRegistry := structInfo

namespace LayoutRegistry

/-- Extension of a registry: an entry of `extra` takes precedence over `base`. -/
def extend (base extra : LayoutRegistry) : LayoutRegistry :=
  fun s => match extra s with | some e => some e | none => base s

end LayoutRegistry

/-- The registry entry for a field of a struct: its byte offset and type. -/
def fieldOf? (fs : List Field) (fname : String) : Option (Nat × STy) :=
  match fs.find? (fun f => f.1 = fname) with
  | some (_, off, t) => some (off, t)
  | none => none

/-- A struct layout is consistent: every field's offset plus its size is within
the struct's size, every offset meets the field's alignment, and the struct's
size is a multiple of its alignment. An array field's size is its element size
times its length (`STy.sizeOf`). -/
def layoutOK (size : Nat) (align : Nat) (fs : List Field) : Bool :=
  (align > 0 && size % align = 0) &&
    fs.all (fun f =>
      decide (f.2.1 + STy.sizeOf f.2.2 ≤ size) &&
        decide (f.2.1 % STy.alignOf f.2.2 = 0))

/-- A diagnostic for an inconsistent layout: `none` exactly when `layoutOK`
accepts the layout, otherwise a message naming the struct and the first
layout fault (zero alignment, non-multiple size, out-of-bounds field, or
misaligned field). -/
def layoutError? (sname : String) (size align : Nat) (fs : List Field) :
    Option String :=
  if align = 0 then
    some s!"struct {sname}: alignment is zero"
  else if size % align ≠ 0 then
    some s!"struct {sname}: size {size} is not a multiple of alignment {align}"
  else
    match fs.find? (fun f =>
      !(decide (f.2.1 + STy.sizeOf f.2.2 ≤ size) &&
        decide (f.2.1 % STy.alignOf f.2.2 = 0))) with
    | none => none
    | some f =>
      if !(decide (f.2.1 + STy.sizeOf f.2.2 ≤ size)) then
        some s!"struct {sname}: field {f.1} at offset {f.2.1} with size {STy.sizeOf f.2.2} exceeds struct size {size}"
      else
        some s!"struct {sname}: field {f.1} at offset {f.2.1} is not aligned to {STy.alignOf f.2.2}"

example : layoutOK 48 8 passwdFields = true := by decide
example : layoutOK 24 8 mapRangeFields = true := by decide
example : structInfo "passwd" = some (48, 8, passwdFields) := by decide
example : structInfo "map_range" = some (24, 8, mapRangeFields) := by decide

/-- The declared parameter count of a signature: the parameters before a
trailing varargs position. -/
def declaredCount : List LibParam → Nat
  | [] => 0
  | .varargs :: _ => 0
  | _ :: ps => 1 + declaredCount ps

/-- Whether a signature carries a trailing varargs position. -/
def isVariadic (ps : List LibParam) : Bool := decide (LibParam.varargs ∈ ps)

/-- A registered library signature: the symbol's exact C spelling, its
parameter kinds and result type, the number of declared parameters, whether the
prototype is variadic, and whether the entry is one of the frozen external
inventory's rows. `params` carries the trailing `.varargs` position after the
declared parameters, so its length is `declared + (if variadic then 1 else 0)`. -/
structure ExternSigEntry where
  name : String
  params : List LibParam
  result : STy
  declared : Nat
  variadic : Bool
  /-- Whether the entry is one of the frozen external inventory's rows. -/
  frozen : Bool
deriving Repr, DecidableEq

/-- The library signatures the source layer binds: one entry per frozen
external inventory row (`Sealean.Extern.rows`, 85 symbols), derived from the
pinned declaration's parameter and result types, followed by the two
front-end-only `jpeg_*` signatures. `have_sub_uids` and `seprintf` are the
pinned source's own functions, not external inventory rows, and are bound
separately below. -/
def externSigs : List ExternSigEntry :=
  [
  { name := "__assert_fail", params := [.objPtr, .objPtr, .size, .objPtr], result := .void, declared := 4, variadic := false, frozen := true },
  { name := "__builtin_c23_va_start", params := [.objPtr, .objPtr], result := .void, declared := 2, variadic := false, frozen := true },
  { name := "__builtin_va_end", params := [.objPtr], result := .void, declared := 1, variadic := false, frozen := true },
  { name := "__errno_location", params := [], result := .ptr .int, declared := 0, variadic := false, frozen := true },
  { name := "abort", params := [], result := .void, declared := 0, variadic := false, frozen := true },
  { name := "access", params := [.objPtr, .size], result := .int, declared := 2, variadic := false, frozen := true },
  { name := "atexit", params := [.objPtr], result := .int, declared := 1, variadic := false, frozen := true },
  { name := "bzero", params := [.objPtr, .size], result := .void, declared := 2, variadic := false, frozen := true },
  { name := "calloc", params := [.size, .size], result := .ptr .void, declared := 2, variadic := false, frozen := true },
  { name := "close", params := [.size], result := .int, declared := 1, variadic := false, frozen := true },
  { name := "dlclose", params := [.objPtr], result := .int, declared := 1, variadic := false, frozen := true },
  { name := "dlerror", params := [], result := .ptr .u8, declared := 0, variadic := false, frozen := true },
  { name := "dlopen", params := [.objPtr, .size], result := .ptr .void, declared := 2, variadic := false, frozen := true },
  { name := "dlsym", params := [.objPtr, .objPtr], result := .ptr .void, declared := 2, variadic := false, frozen := true },
  { name := "exit", params := [.size], result := .void, declared := 1, variadic := false, frozen := true },
  { name := "explicit_bzero", params := [.objPtr, .size], result := .void, declared := 2, variadic := false, frozen := true },
  { name := "fchmod", params := [.size, .size], result := .int, declared := 2, variadic := false, frozen := true },
  { name := "fchown", params := [.size, .size, .size], result := .int, declared := 3, variadic := false, frozen := true },
  { name := "fclose", params := [.objPtr], result := .int, declared := 1, variadic := false, frozen := true },
  { name := "fdatasync", params := [.size], result := .int, declared := 1, variadic := false, frozen := true },
  { name := "fdopen", params := [.size, .objPtr], result := .ptr .void, declared := 2, variadic := false, frozen := true },
  { name := "ferror", params := [.objPtr], result := .int, declared := 1, variadic := false, frozen := true },
  { name := "fflush", params := [.objPtr], result := .int, declared := 1, variadic := false, frozen := true },
  { name := "fgets", params := [.objPtr, .size, .objPtr], result := .ptr .u8, declared := 3, variadic := false, frozen := true },
  { name := "fileno", params := [.objPtr], result := .int, declared := 1, variadic := false, frozen := true },
  { name := "fopen", params := [.objPtr, .objPtr], result := .ptr .void, declared := 2, variadic := false, frozen := true },
  { name := "fprintf", params := [.objPtr, .objPtr, .varargs], result := .int, declared := 2, variadic := true, frozen := true },
  { name := "fputs", params := [.objPtr, .objPtr], result := .int, declared := 2, variadic := false, frozen := true },
  { name := "free", params := [.objPtr], result := .void, declared := 1, variadic := false, frozen := true },
  { name := "fseek", params := [.objPtr, .size, .size], result := .int, declared := 3, variadic := false, frozen := true },
  { name := "fstat", params := [.size, .objPtr], result := .int, declared := 2, variadic := false, frozen := true },
  { name := "fsync", params := [.size], result := .int, declared := 1, variadic := false, frozen := true },
  { name := "getc", params := [.objPtr], result := .int, declared := 1, variadic := false, frozen := true },
  { name := "geteuid", params := [], result := .u32, declared := 0, variadic := false, frozen := true },
  { name := "getgid", params := [], result := .u32, declared := 0, variadic := false, frozen := true },
  { name := "getline", params := [.objPtr, .objPtr, .objPtr], result := .long, declared := 3, variadic := false, frozen := true },
  { name := "getlogin", params := [], result := .ptr .u8, declared := 0, variadic := false, frozen := true },
  { name := "getpid", params := [], result := .int, declared := 0, variadic := false, frozen := true },
  { name := "getpwnam", params := [.objPtr], result := .ptr (.struct "passwd" 48 8), declared := 1, variadic := false, frozen := true },
  { name := "getpwnam_r", params := [.objPtr, .objPtr, .objPtr, .size, .objPtr], result := .int, declared := 5, variadic := false, frozen := true },
  { name := "getpwuid", params := [.size], result := .ptr (.struct "passwd" 48 8), declared := 1, variadic := false, frozen := true },
  { name := "getpwuid_r", params := [.size, .objPtr, .objPtr, .size, .objPtr], result := .int, declared := 5, variadic := false, frozen := true },
  { name := "getuid", params := [], result := .u32, declared := 0, variadic := false, frozen := true },
  { name := "kill", params := [.size, .size], result := .int, declared := 2, variadic := false, frozen := true },
  { name := "lckpwdf", params := [], result := .int, declared := 0, variadic := false, frozen := true },
  { name := "link", params := [.objPtr, .objPtr], result := .int, declared := 2, variadic := false, frozen := true },
  { name := "malloc", params := [.size], result := .ptr .void, declared := 1, variadic := false, frozen := true },
  { name := "memcpy", params := [.objPtr, .objPtr, .size], result := .void, declared := 3, variadic := false, frozen := true },
  { name := "mkostemp", params := [.objPtr, .size], result := .int, declared := 2, variadic := false, frozen := true },
  { name := "open", params := [.objPtr, .size, .varargs], result := .int, declared := 2, variadic := true, frozen := true },
  { name := "prctl", params := [.size, .varargs], result := .int, declared := 1, variadic := true, frozen := true },
  { name := "printf", params := [.objPtr, .varargs], result := .int, declared := 1, variadic := true, frozen := true },
  { name := "putc", params := [.size, .objPtr], result := .int, declared := 2, variadic := false, frozen := true },
  { name := "qsort", params := [.objPtr, .size, .size, .objPtr], result := .void, declared := 4, variadic := false, frozen := true },
  { name := "read", params := [.size, .objPtr, .size], result := .long, declared := 3, variadic := false, frozen := true },
  { name := "reallocarray", params := [.objPtr, .size, .size], result := .ptr .void, declared := 3, variadic := false, frozen := true },
  { name := "rename", params := [.objPtr, .objPtr], result := .int, declared := 2, variadic := false, frozen := true },
  { name := "seteuid", params := [.size], result := .int, declared := 1, variadic := false, frozen := true },
  { name := "sleep", params := [.size], result := .u32, declared := 1, variadic := false, frozen := true },
  { name := "sscanf", params := [.objPtr, .objPtr, .varargs], result := .int, declared := 2, variadic := true, frozen := true },
  { name := "stat", params := [.objPtr, .objPtr], result := .int, declared := 2, variadic := false, frozen := true },
  { name := "stpcpy", params := [.objPtr, .objPtr], result := .ptr .u8, declared := 2, variadic := false, frozen := true },
  { name := "strcasecmp", params := [.objPtr, .objPtr], result := .int, declared := 2, variadic := false, frozen := true },
  { name := "strchr", params := [.objPtr, .size], result := .ptr .u8, declared := 2, variadic := false, frozen := true },
  { name := "strcmp", params := [.objPtr, .objPtr], result := .int, declared := 2, variadic := false, frozen := true },
  { name := "strcpy", params := [.objPtr, .objPtr], result := .ptr .u8, declared := 2, variadic := false, frozen := true },
  { name := "strdup", params := [.objPtr], result := .ptr .u8, declared := 1, variadic := false, frozen := true },
  { name := "strerror", params := [.size], result := .ptr .u8, declared := 1, variadic := false, frozen := true },
  { name := "strlen", params := [.objPtr], result := .u64, declared := 1, variadic := false, frozen := true },
  { name := "strncasecmp", params := [.objPtr, .objPtr, .size], result := .int, declared := 3, variadic := false, frozen := true },
  { name := "strncmp", params := [.objPtr, .objPtr, .size], result := .int, declared := 3, variadic := false, frozen := true },
  { name := "strsep", params := [.objPtr, .objPtr], result := .ptr .u8, declared := 2, variadic := false, frozen := true },
  { name := "strspn", params := [.objPtr, .objPtr], result := .u64, declared := 2, variadic := false, frozen := true },
  { name := "strtoimax", params := [.objPtr, .objPtr, .size], result := .long, declared := 3, variadic := false, frozen := true },
  { name := "strtoumax", params := [.objPtr, .objPtr, .size], result := .u64, declared := 3, variadic := false, frozen := true },
  { name := "syscall", params := [.size, .varargs], result := .long, declared := 1, variadic := true, frozen := true },
  { name := "syslog", params := [.size, .objPtr, .varargs], result := .void, declared := 2, variadic := true, frozen := true },
  { name := "ulckpwdf", params := [], result := .int, declared := 0, variadic := false, frozen := true },
  { name := "unlink", params := [.objPtr], result := .int, declared := 1, variadic := false, frozen := true },
  { name := "usleep", params := [.size], result := .int, declared := 1, variadic := false, frozen := true },
  { name := "utime", params := [.objPtr, .objPtr], result := .int, declared := 2, variadic := false, frozen := true },
  { name := "vasprintf", params := [.objPtr, .objPtr, .objPtr], result := .int, declared := 3, variadic := false, frozen := true },
  { name := "vfprintf", params := [.objPtr, .objPtr, .objPtr], result := .int, declared := 3, variadic := false, frozen := true },
  { name := "vsnprintf", params := [.objPtr, .size, .objPtr, .objPtr], result := .int, declared := 4, variadic := false, frozen := true },
  { name := "write", params := [.size, .objPtr, .size], result := .long, declared := 3, variadic := false, frozen := true },
  { name := "jpeg_read_scanlines", params := [.objPtr, .objPtr, .size], result := .int, declared := 3, variadic := false, frozen := false },
  { name := "jpeg_destroy_decompress", params := [.objPtr], result := .void, declared := 1, variadic := false, frozen := false },
  ]

/-- The library functions the source layer binds, as their parameter kinds and
result type. External inventory rows come from `externSigs`; `memcpy`,
`have_sub_uids` and `seprintf` keep direct cases. `memcpy`'s value is the
inventory's frozen row, and the direct form leaves `libSig "memcpy"`
definitionally reducible, which the WAL decoder's `externCallExec` reduction
relies on; `have_sub_uids` and `seprintf` are the pinned source's own
functions, which the reader binds even though they are not external inventory
rows. A name outside the table is untyped. -/
def libSig (name : String) : Option (List LibParam × STy) :=
  match name with
  /- `void *memcpy(void *dest, const void *src, size_t n)`, a frozen inventory
  row; the direct case keeps the call's reduction computable. -/
  | "memcpy" => some ([.objPtr, .objPtr, .size], .void)
  /- `bool have_sub_uids(const char *owner, uid_t start, unsigned long count)`,
  `lib/subordinateio.c:638-651`; the `_Bool` result is `u8`. -/
  | "have_sub_uids" => some ([.objPtr, .size, .size], .u8)
  /- `char *seprintf(char *dst, const char end[0], const char *restrict fmt, ...)`,
  `lib/string/sprintf/seprintf.h:21-43`; the trailing arguments are the format
  arguments. -/
  | "seprintf" => some ([.objPtr, .objPtr, .objPtr, .varargs], .ptr .u8)
  | _ =>
    match externSigs.find? (fun e => e.name = name) with
    | some e => some (e.params, e.result)
    | none => none

example : libSig "have_sub_uids" = some ([.objPtr, .size, .size], .u8) := by
  decide
example : libSig "seprintf" =
    some ([.objPtr, .objPtr, .objPtr, .varargs], .ptr .u8) := by
  decide

/-- The element type an indexed expression or lvalue denotes: the pointed-to
type of a pointer, or the element type of an array object. Anything else is
not indexable. -/
def indexElemTy : STy → Option STy
  | .ptr τ => some τ
  | .array τ _ => some τ
  | _ => none

/-- A library argument is assignable to a parameter kind: an object pointer
value to an object pointer parameter, an array (which decays) to an object
pointer parameter, an integer value to a size parameter. -/
inductive LibAssignable : LibParam → STy → Prop where
  /-- An object pointer converts to an object pointer parameter. -/
  | objPtr {t : STy} (h : t.isPointer = true) : LibAssignable .objPtr t
  /-- An array decays to an object pointer parameter. -/
  | objArray {t : STy} {n : Nat} : LibAssignable .objPtr (.array t n)
  /-- An integral type converts to a size parameter. -/
  | size {t : STy} (h : t.isIntegral = true) : LibAssignable .size t

/-- The decision procedure for `LibAssignable`. -/
def libAssignable (p : LibParam) (t : STy) : Bool :=
  match p with
  | .objPtr => t.isPointer || t.isArray
  | .size => t.isIntegral
  | .varargs => false

/-- The decision procedure accepts only assignable pairs. -/
theorem libAssignable_sound {p : LibParam} {t : STy} (h : libAssignable p t = true) :
    LibAssignable p t := by
  cases p <;> simp only [libAssignable] at h
  · rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact LibAssignable.objPtr h
    · cases t with
      | array τ n =>
          exact LibAssignable.objArray
      | _ => simp [STy.isArray] at h
  · exact LibAssignable.size h
  · simp at h

example : libAssignable .size .u64 = true := by decide
example : libAssignable .varargs .u64 = false := by decide

/-! ## Typed call resolution -/

/-- The signature a call to `name` resolves to through a registry: the
registered contract's signature, which must agree with `libSig` where the
frozen table declares the name. A registered entry that disagrees with the
frozen signature is a mismatch, and a name with no entry is unregistered. -/
def resolveTypedCall (R : ExternRegistry) (name : String) :
    Except ResolveError (List LibParam × STy) :=
  match R.lookup name with
  | none => .error (.unregistered name)
  | some e =>
      let cs := (e.contract.params, e.contract.result)
      match libSig name with
      | some s => if s = cs then .ok cs else .error (.signatureMismatch name)
      | none => .ok cs

/-- A successful resolution names a registry entry with the resolved signature
and agrees with the frozen signature table where it declares the name. -/
theorem resolveTypedCall_sound {R : ExternRegistry} {name : String} {ps : List LibParam} {ret : STy} (h : resolveTypedCall R name = .ok (ps, ret)) : ∃ e : ExternEntry, R.lookup name = some e ∧ e.contract.params = ps ∧ e.contract.result = ret ∧ (∀ sig : List LibParam × STy, libSig name = some sig → sig = (ps, ret)) := by
  unfold resolveTypedCall at h
  cases hl : R.lookup name with
  | none => simp [hl] at h
  | some e =>
      cases hs : libSig name with
      | none =>
          simp only [hl, hs] at h
          cases h
          exact ⟨e, rfl, rfl, rfl, fun sig hsig => by cases hsig⟩
      | some s =>
          by_cases hEq : s = (e.contract.params, e.contract.result)
          · simp only [hl, hs, hEq, ite_true] at h
            cases h
            refine ⟨e, rfl, rfl, rfl, ?_⟩
            intro sig hsig
            have hsig' : s = sig := Option.some.inj hsig
            exact hsig'.symm.trans hEq
          · simp only [hl, hs, hEq, ite_false] at h
            cases h

/-- Check argument and destination types against a call's resolved contract. -/
def checkCallTypes (R : ExternRegistry) (name : String) (argTys : List STy) (dest : Option STy) : Except ResolveError Unit := do
  let (ps, ret) ← resolveTypedCall R name
  let declared := ps.length - (if isVariadic ps then 1 else 0)
  if argTys.length < declared ||
      (!isVariadic ps && declared < argTys.length) then
    .error (.argCountMismatch name declared argTys.length)
  else
    let rec go (i : Nat) : List STy → List LibParam → Except ResolveError Unit
      | [], [] => .ok ()
      | [], [.varargs] => .ok ()
      | _ :: ts, [.varargs] => go (i + 1) ts [.varargs]
      | t :: ts, p :: ps =>
          if libAssignable p t then go (i + 1) ts ps
          else .error (.argTypeMismatch name i p t)
      | ts, ps => .error (.argCountMismatch name ps.length ts.length)
    go 0 argTys ps
  match dest with
  | none => pure ()
  | some t =>
      if assignable ret t then pure ()
      else .error (.resultMismatch name ret t)

/-! ## The typing judgment -/

/-- Expression typing under a supplied layout registry: the annotated
expression `e` has type `t`. Every rule reads its subterms' annotations and
concludes the node's own annotation; the field, address, decay and `offsetof`
rules consult `L` and require the consulted entry to pass `layoutOK`. -/
inductive ExprTypingWith (L : LayoutRegistry) (Γ : EnvT) : SExpr → STy → Prop where
  /-- A decimal literal has the first of `int`, `long` that represents it. -/
  | num {n : Nat} {t : STy} (h : STy.numTy n = some t) : ExprTypingWith L Γ (.num n t) t
  /-- An unsuffixed hexadecimal literal has C's constant type by value. -/
  | hexNum {n : Nat} {t : STy} (h : STy.hexNumTy n = some t) :
      ExprTypingWith L Γ (.hexNum n t) t
  /-- A visible local has its declared type. -/
  | var {x : VarName} {t : STy} (h : lookupLocal Γ x = some t) :
      ExprTypingWith L Γ (.var x t) t
  /-- Indexing a pointer or an array yields its element type; the index is
  integral. -/
  | index {a i : SExpr} {τ : STy} (ha : ExprTypingWith L Γ a a.ty)
      (hi : ExprTypingWith L Γ i i.ty) (hp : indexElemTy a.ty = some τ)
      (hk : i.ty.isIntegral = true) :
      ExprTypingWith L Γ (.index a i τ) τ
  /-- Logical not: a scalar operand, an `int` result. -/
  | unNot {a : SExpr} (ha : ExprTypingWith L Γ a a.ty) (hs : a.ty.isScalar = true) :
      ExprTypingWith L Γ (.un .not a .int) .int
  /-- Arithmetic negation: an integral operand, the promoted type as result. -/
  | unNeg {a : SExpr} {t : STy} (ha : ExprTypingWith L Γ a a.ty)
      (hi : a.ty.isIntegral = true) (ht : Promote a.ty t) :
      ExprTypingWith L Γ (.un .neg a t) t
  /-- Arithmetic at the usual arithmetic conversion of the operands. -/
  | arith {op : SArithOp} {a b : SExpr} {t : STy}
      (ha : ExprTypingWith L Γ a a.ty) (hb : ExprTypingWith L Γ b b.ty)
      (ht : STy.usualArith a.ty b.ty = some t) :
      ExprTypingWith L Γ (.arith op a b t) t
  /-- A comparison at the common type of its operands yields an `int`. -/
  | cmp {op : SCmpOp} {a b : SExpr} {tc : STy}
      (ha : ExprTypingWith L Γ a a.ty) (hb : ExprTypingWith L Γ b b.ty)
      (hc : STy.usualConversion a.ty b.ty = some tc) :
      ExprTypingWith L Γ (.cmp op a b) .int
  /-- A relational comparison of two identical pointer types is an `int`. -/
  | ptrCmp {op : SCmpOp} {a b : SExpr} (ha : ExprTypingWith L Γ a a.ty)
      (hb : ExprTypingWith L Γ b b.ty) (heq : a.ty = b.ty)
      (hp : a.ty.isPointer = true) (hr : op.isRelational = true) :
      ExprTypingWith L Γ (.ptrCmp op a b) .int
  /-- Logical and: scalar operands, an `int` result. -/
  | land {a b : SExpr} (ha : ExprTypingWith L Γ a a.ty)
      (hb : ExprTypingWith L Γ b b.ty)
      (hsa : a.ty.isScalar = true) (hsb : b.ty.isScalar = true) :
      ExprTypingWith L Γ (.land a b) .int
  /-- Logical or: scalar operands, an `int` result. -/
  | lor {a b : SExpr} (ha : ExprTypingWith L Γ a a.ty)
      (hb : ExprTypingWith L Γ b b.ty)
      (hsa : a.ty.isScalar = true) (hsb : b.ty.isScalar = true) :
      ExprTypingWith L Γ (.lor a b) .int
  /-- The conditional expression: a scalar condition and two arms with a common
  type, which is the result type. -/
  | cond {c a b : SExpr} {t : STy} (hc : ExprTypingWith L Γ c c.ty)
      (hsc : c.ty.isScalar = true) (ha : ExprTypingWith L Γ a a.ty)
      (hb : ExprTypingWith L Γ b b.ty) (ht : STy.usualConversion a.ty b.ty = some t) :
      ExprTypingWith L Γ (.cond c a b t) t
  /-- A shift: both operands integral, the result the promoted left operand. -/
  | shift {op : SShiftOp} {a b : SExpr} {t : STy}
      (ha : ExprTypingWith L Γ a a.ty) (hb : ExprTypingWith L Γ b b.ty)
      (hia : a.ty.isIntegral = true) (hib : b.ty.isIntegral = true)
      (ht : Promote a.ty t) :
      ExprTypingWith L Γ (.shift op a b t) t
  /-- An explicit cast between integral types or between object pointers. -/
  | cast {a : SExpr} {t : STy} (ha : ExprTypingWith L Γ a a.ty)
      (hc : CastableExpr a t) :
      ExprTypingWith L Γ (.cast a t) t
  /-- Address-of an indexed lvalue: a pointer to the element type. -/
  | addrOfIndex {a i : SExpr} {τ : STy} (ha : ExprTypingWith L Γ a a.ty)
      (hi : ExprTypingWith L Γ i i.ty) (hp : indexElemTy a.ty = some τ)
      (hk : i.ty.isIntegral = true) :
      ExprTypingWith L Γ (.addrOfIndex a i (.ptr τ)) (.ptr τ)
  /-- A field load: the base is a pointer to a struct whose layout the supplied
  registry records at a consistent entry, and the field's offset and type are
  that entry's. -/
  | fieldLoad {base : SExpr} {fname : String} {off : Nat} {t : STy}
      {sname : String} {size : Nat} {align : Nat} {fields : List Field}
      (hb : ExprTypingWith L Γ base base.ty)
      (hp : base.ty = .ptr (.struct sname size align))
      (hs : L sname = some (size, align, fields))
      (hl : layoutOK size align fields = true)
      (hf : fieldOf? fields fname = some (off, t)) :
      ExprTypingWith L Γ (.fieldLoad base fname off t) t
  /-- The address of a field: the same registry entry, at the pointer type to
  the field's type. -/
  | addrOfField {base : SExpr} {fname : String} {off : Nat} {t : STy} {ft : STy}
      {sname : String} {size : Nat} {align : Nat} {fields : List Field}
      (hb : ExprTypingWith L Γ base base.ty)
      (hp : base.ty = .ptr (.struct sname size align))
      (hs : L sname = some (size, align, fields))
      (hl : layoutOK size align fields = true)
      (hf : fieldOf? fields fname = some (off, ft))
      (ht : t = .ptr ft) :
      ExprTypingWith L Γ (.addrOfField base fname off t) t
  /-- The explicit decay of an array field: the registry entry's type is an
  array, and the node's type is the pointer to its element type. -/
  | decay {base : SExpr} {fname : String} {off : Nat} {t : STy} {τ : STy} {n : Nat}
      {sname : String} {size : Nat} {align : Nat} {fields : List Field}
      (hb : ExprTypingWith L Γ base base.ty)
      (hp : base.ty = .ptr (.struct sname size align))
      (hs : L sname = some (size, align, fields))
      (hl : layoutOK size align fields = true)
      (hf : fieldOf? fields fname = some (off, .array τ n))
      (ht : t = .ptr τ) :
      ExprTypingWith L Γ (.decay base fname off t) t
  /-- The library byte comparison: two object pointers, an `int` result. -/
  | memcmp {a b : SExpr} {n : Nat} (ha : ExprTypingWith L Γ a a.ty)
      (hb : ExprTypingWith L Γ b b.ty) (hpa : a.ty.isPointer = true)
      (hpb : b.ty.isPointer = true) :
      ExprTypingWith L Γ (.memcmp a b n) .int
  /-- The byte-reversal builtin: a `uint32_t` operand, a `uint32_t` result. -/
  | bswap32 {a : SExpr} (ha : ExprTypingWith L Γ a a.ty) (hu : a.ty = .u32) :
      ExprTypingWith L Γ (.bswap32 a) .u32
  /-- The size of a type, at LP64 `size_t`. `void` has no size. -/
  | sizeofType {t : STy} (ht : t ≠ .void) :
      ExprTypingWith L Γ (.sizeofType t) .u64
  /-- The size of an expression's declared type. The operand is typed, and a
  `void` operand has no size. -/
  | sizeofExpr {e : SExpr} (he : ExprTypingWith L Γ e e.ty) (ht : e.ty ≠ .void) :
      ExprTypingWith L Γ (.sizeofExpr e) .u64
  /-- The alignment of a type, at LP64 `size_t`. `void` has no alignment. -/
  | alignofType {t : STy} (ht : t ≠ .void) :
      ExprTypingWith L Γ (.alignofType t) .u64
  /-- The offset of a field in the supplied layout registry, at LP64 `size_t`. -/
  | offsetofField {base : STy} {fname : String} {off : Nat} {sname : String}
      {size align : Nat} {fields : List Field} {ft : STy}
      (hb : base = .struct sname size align)
      (hs : L sname = some (size, align, fields))
      (hl : layoutOK size align fields = true)
      (hf : fieldOf? fields fname = some (off, ft)) :
      ExprTypingWith L Γ (.offsetofField base fname off) .u64
  /-- An undefined value has the type it is annotated with. -/
  | undef {t : STy} : ExprTypingWith L Γ (.undef t) t

/-- The shipped-registry expression typing judgment. -/
abbrev ExprTyping (Γ : EnvT) : SExpr → STy → Prop :=
  ExprTypingWith shippedRegistry Γ

namespace ExprTyping

/-- Compatibility alias for the shipped-registry literal rule. -/
abbrev num {Γ : EnvT} {n : Nat} {t : STy} (h : STy.numTy n = some t) :
    ExprTypingWith shippedRegistry Γ (.num n t) t :=
  ExprTypingWith.num h

/-- Compatibility alias for the shipped-registry hexadecimal rule. -/
abbrev hexNum {Γ : EnvT} {n : Nat} {t : STy} (h : STy.hexNumTy n = some t) :
    ExprTypingWith shippedRegistry Γ (.hexNum n t) t :=
  ExprTypingWith.hexNum h

/-- Compatibility alias for the shipped-registry variable rule. -/
abbrev var {Γ : EnvT} {x : VarName} {t : STy} (h : lookupLocal Γ x = some t) :
    ExprTypingWith shippedRegistry Γ (.var x t) t :=
  ExprTypingWith.var h

/-- Compatibility alias for the shipped-registry indexing rule. -/
abbrev index {Γ : EnvT} {a i : SExpr} {τ : STy}
    (ha : ExprTypingWith shippedRegistry Γ a a.ty)
    (hi : ExprTypingWith shippedRegistry Γ i i.ty)
    (hp : indexElemTy a.ty = some τ) (hk : i.ty.isIntegral = true) :
    ExprTypingWith shippedRegistry Γ (.index a i τ) τ :=
  ExprTypingWith.index ha hi hp hk

/-- Compatibility alias for the shipped-registry logical-not rule. -/
abbrev unNot {Γ : EnvT} {a : SExpr}
    (ha : ExprTypingWith shippedRegistry Γ a a.ty) (hs : a.ty.isScalar = true) :
    ExprTypingWith shippedRegistry Γ (.un .not a .int) .int :=
  ExprTypingWith.unNot ha hs

/-- Compatibility alias for the shipped-registry negation rule. -/
abbrev unNeg {Γ : EnvT} {a : SExpr} {t : STy}
    (ha : ExprTypingWith shippedRegistry Γ a a.ty) (hi : a.ty.isIntegral = true)
    (ht : Promote a.ty t) :
    ExprTypingWith shippedRegistry Γ (.un .neg a t) t :=
  ExprTypingWith.unNeg ha hi ht

/-- Compatibility alias for the shipped-registry arithmetic rule. -/
abbrev arith {Γ : EnvT} {op : SArithOp} {a b : SExpr} {t : STy}
    (ha : ExprTypingWith shippedRegistry Γ a a.ty)
    (hb : ExprTypingWith shippedRegistry Γ b b.ty)
    (ht : STy.usualArith a.ty b.ty = some t) :
    ExprTypingWith shippedRegistry Γ (.arith op a b t) t :=
  ExprTypingWith.arith ha hb ht

/-- Compatibility alias for the shipped-registry comparison rule. -/
abbrev cmp {Γ : EnvT} {op : SCmpOp} {a b : SExpr} {tc : STy}
    (ha : ExprTypingWith shippedRegistry Γ a a.ty)
    (hb : ExprTypingWith shippedRegistry Γ b b.ty)
    (hc : STy.usualConversion a.ty b.ty = some tc) :
    ExprTypingWith shippedRegistry Γ (.cmp op a b) .int :=
  ExprTypingWith.cmp ha hb hc

/-- Compatibility alias for the shipped-registry pointer-comparison rule. -/
abbrev ptrCmp {Γ : EnvT} {op : SCmpOp} {a b : SExpr}
    (ha : ExprTypingWith shippedRegistry Γ a a.ty)
    (hb : ExprTypingWith shippedRegistry Γ b b.ty)
    (heq : a.ty = b.ty) (hp : a.ty.isPointer = true) (hr : op.isRelational = true) :
    ExprTypingWith shippedRegistry Γ (.ptrCmp op a b) .int :=
  ExprTypingWith.ptrCmp ha hb heq hp hr

/-- Compatibility alias for the shipped-registry logical-and rule. -/
abbrev land {Γ : EnvT} {a b : SExpr}
    (ha : ExprTypingWith shippedRegistry Γ a a.ty)
    (hb : ExprTypingWith shippedRegistry Γ b b.ty)
    (hsa : a.ty.isScalar = true) (hsb : b.ty.isScalar = true) :
    ExprTypingWith shippedRegistry Γ (.land a b) .int :=
  ExprTypingWith.land ha hb hsa hsb

/-- Compatibility alias for the shipped-registry logical-or rule. -/
abbrev lor {Γ : EnvT} {a b : SExpr}
    (ha : ExprTypingWith shippedRegistry Γ a a.ty)
    (hb : ExprTypingWith shippedRegistry Γ b b.ty)
    (hsa : a.ty.isScalar = true) (hsb : b.ty.isScalar = true) :
    ExprTypingWith shippedRegistry Γ (.lor a b) .int :=
  ExprTypingWith.lor ha hb hsa hsb

/-- Compatibility alias for the shipped-registry conditional rule. -/
abbrev cond {Γ : EnvT} {c a b : SExpr} {t : STy}
    (hc : ExprTypingWith shippedRegistry Γ c c.ty)
    (hsc : c.ty.isScalar = true)
    (ha : ExprTypingWith shippedRegistry Γ a a.ty)
    (hb : ExprTypingWith shippedRegistry Γ b b.ty)
    (ht : STy.usualConversion a.ty b.ty = some t) :
    ExprTypingWith shippedRegistry Γ (.cond c a b t) t :=
  ExprTypingWith.cond hc hsc ha hb ht

/-- Compatibility alias for the shipped-registry shift rule. -/
abbrev shift {Γ : EnvT} {op : SShiftOp} {a b : SExpr} {t : STy}
    (ha : ExprTypingWith shippedRegistry Γ a a.ty)
    (hb : ExprTypingWith shippedRegistry Γ b b.ty)
    (hia : a.ty.isIntegral = true) (hib : b.ty.isIntegral = true)
    (ht : Promote a.ty t) :
    ExprTypingWith shippedRegistry Γ (.shift op a b t) t :=
  ExprTypingWith.shift ha hb hia hib ht

/-- Compatibility alias for the shipped-registry cast rule. -/
abbrev cast {Γ : EnvT} {a : SExpr} {t : STy}
    (ha : ExprTypingWith shippedRegistry Γ a a.ty) (hc : CastableExpr a t) :
    ExprTypingWith shippedRegistry Γ (.cast a t) t :=
  ExprTypingWith.cast ha hc

/-- Compatibility alias for the shipped-registry address-of-index rule. -/
abbrev addrOfIndex {Γ : EnvT} {a i : SExpr} {τ : STy}
    (ha : ExprTypingWith shippedRegistry Γ a a.ty)
    (hi : ExprTypingWith shippedRegistry Γ i i.ty)
    (hp : indexElemTy a.ty = some τ) (hk : i.ty.isIntegral = true) :
    ExprTypingWith shippedRegistry Γ (.addrOfIndex a i (.ptr τ)) (.ptr τ) :=
  ExprTypingWith.addrOfIndex ha hi hp hk

/-- Compatibility alias for the shipped-registry field-load rule. -/
abbrev fieldLoad {Γ : EnvT} {base : SExpr} {fname : String} {off : Nat} {t : STy}
    {sname : String} {size : Nat} {align : Nat} {fields : List Field}
    (hb : ExprTypingWith shippedRegistry Γ base base.ty)
    (hp : base.ty = .ptr (.struct sname size align))
    (hs : shippedRegistry sname = some (size, align, fields))
    (hl : layoutOK size align fields = true)
    (hf : fieldOf? fields fname = some (off, t)) :
    ExprTypingWith shippedRegistry Γ (.fieldLoad base fname off t) t :=
  ExprTypingWith.fieldLoad hb hp hs hl hf

/-- Compatibility alias for the shipped-registry field-address rule. -/
abbrev addrOfField {Γ : EnvT} {base : SExpr} {fname : String} {off : Nat}
    {t : STy} {ft : STy} {sname : String} {size : Nat} {align : Nat}
    {fields : List Field}
    (hb : ExprTypingWith shippedRegistry Γ base base.ty)
    (hp : base.ty = .ptr (.struct sname size align))
    (hs : shippedRegistry sname = some (size, align, fields))
    (hl : layoutOK size align fields = true)
    (hf : fieldOf? fields fname = some (off, ft))
    (ht : t = .ptr ft) :
    ExprTypingWith shippedRegistry Γ (.addrOfField base fname off t) t :=
  ExprTypingWith.addrOfField hb hp hs hl hf ht

/-- Compatibility alias for the shipped-registry array-decay rule. -/
abbrev decay {Γ : EnvT} {base : SExpr} {fname : String} {off : Nat} {t : STy}
    {τ : STy} {n : Nat} {sname : String} {size : Nat} {align : Nat}
    {fields : List Field}
    (hb : ExprTypingWith shippedRegistry Γ base base.ty)
    (hp : base.ty = .ptr (.struct sname size align))
    (hs : shippedRegistry sname = some (size, align, fields))
    (hl : layoutOK size align fields = true)
    (hf : fieldOf? fields fname = some (off, .array τ n))
    (ht : t = .ptr τ) :
    ExprTypingWith shippedRegistry Γ (.decay base fname off t) t :=
  ExprTypingWith.decay hb hp hs hl hf ht

/-- Compatibility alias for the shipped-registry byte-comparison rule. -/
abbrev memcmp {Γ : EnvT} {a b : SExpr} {n : Nat}
    (ha : ExprTypingWith shippedRegistry Γ a a.ty)
    (hb : ExprTypingWith shippedRegistry Γ b b.ty)
    (hpa : a.ty.isPointer = true) (hpb : b.ty.isPointer = true) :
    ExprTypingWith shippedRegistry Γ (.memcmp a b n) .int :=
  ExprTypingWith.memcmp ha hb hpa hpb

/-- Compatibility alias for the shipped-registry byte-reversal rule. -/
abbrev bswap32 {Γ : EnvT} {a : SExpr}
    (ha : ExprTypingWith shippedRegistry Γ a a.ty) (hu : a.ty = .u32) :
    ExprTypingWith shippedRegistry Γ (.bswap32 a) .u32 :=
  ExprTypingWith.bswap32 ha hu

/-- Compatibility alias for the shipped-registry `sizeof` type rule. -/
abbrev sizeofType {Γ : EnvT} {t : STy} (ht : t ≠ .void) :
    ExprTypingWith shippedRegistry Γ (.sizeofType t) .u64 :=
  ExprTypingWith.sizeofType ht

/-- Compatibility alias for the shipped-registry `sizeof` expression rule. -/
abbrev sizeofExpr {Γ : EnvT} {e : SExpr}
    (he : ExprTypingWith shippedRegistry Γ e e.ty) (ht : e.ty ≠ .void) :
    ExprTypingWith shippedRegistry Γ (.sizeofExpr e) .u64 :=
  ExprTypingWith.sizeofExpr he ht

/-- Compatibility alias for the shipped-registry `_Alignof` rule. -/
abbrev alignofType {Γ : EnvT} {t : STy} (ht : t ≠ .void) :
    ExprTypingWith shippedRegistry Γ (.alignofType t) .u64 :=
  ExprTypingWith.alignofType ht

/-- Compatibility alias for the shipped-registry `offsetof` rule. -/
abbrev offsetofField {Γ : EnvT} {base : STy} {fname : String} {off : Nat}
    {sname : String} {size align : Nat} {fields : List Field} {ft : STy}
    (hb : base = .struct sname size align)
    (hs : shippedRegistry sname = some (size, align, fields))
    (hl : layoutOK size align fields = true)
    (hf : fieldOf? fields fname = some (off, ft)) :
    ExprTypingWith shippedRegistry Γ (.offsetofField base fname off) .u64 :=
  ExprTypingWith.offsetofField hb hs hl hf

/-- Compatibility alias for the shipped-registry undefined-value rule. -/
abbrev undef {Γ : EnvT} {t : STy} :
    ExprTypingWith shippedRegistry Γ (.undef t) t :=
  ExprTypingWith.undef

end ExprTyping

/-- Lvalue typing under a supplied layout registry: the target names an object
of type `t`. An array is not an assignable lvalue: array assignment is outside
the admitted subset, and an array object only takes part in decay. -/
inductive LValueTypingWith (L : LayoutRegistry) (Γ : EnvT) : SLValue → STy → Prop where
  /-- A visible local names an object of its declared type. -/
  | var {x : VarName} {t : STy} (h : lookupLocal Γ x = some t)
      (hna : t.isArray = false) :
      LValueTypingWith L Γ (.var x t) t
  /-- An indexed pointer or array element has the element type. -/
  | index {a i : SExpr} {τ : STy} (ha : ExprTypingWith L Γ a a.ty)
      (hi : ExprTypingWith L Γ i i.ty) (hp : indexElemTy a.ty = some τ)
      (hk : i.ty.isIntegral = true) :
      LValueTypingWith L Γ (.index a i τ) τ

/-- The shipped-registry lvalue typing judgment. -/
abbrev LValueTyping (Γ : EnvT) : SLValue → STy → Prop :=
  LValueTypingWith shippedRegistry Γ

/-- Argument typing under a supplied layout registry: an argument list against
a parameter list, one pair at a time, each argument assignable to its
parameter's type. -/
inductive ArgsTypingWith (L : LayoutRegistry) (Γ : EnvT) :
    List SExpr → List (String × STy) → Prop where
  /-- An empty call. -/
  | nil : ArgsTypingWith L Γ [] []
  /-- One argument against one parameter, then the rest. -/
  | cons {a : SExpr} {as : List SExpr} {p : String × STy} {ps : List (String × STy)}
      (ha : ExprTypingWith L Γ a a.ty) (hp : Assignable a.ty p.2)
      (h : ArgsTypingWith L Γ as ps) : ArgsTypingWith L Γ (a :: as) (p :: ps)

/-- The shipped-registry argument typing judgment. -/
abbrev ArgsTyping (Γ : EnvT) : List SExpr → List (String × STy) → Prop :=
  ArgsTypingWith shippedRegistry Γ

/-- Argument typing for a trailing varargs position under a supplied layout
registry: any number of arguments, each typed at its own type. -/
inductive LibVarArgsTypingWith (L : LayoutRegistry) (Γ : EnvT) : List SExpr → Prop where
  /-- No further arguments. -/
  | nil : LibVarArgsTypingWith L Γ []
  /-- One further argument, then the rest. -/
  | cons {a : SExpr} {as : List SExpr} (ha : ExprTypingWith L Γ a a.ty)
      (h : LibVarArgsTypingWith L Γ as) : LibVarArgsTypingWith L Γ (a :: as)

/-- The shipped-registry varargs typing judgment. -/
abbrev LibVarArgsTyping (Γ : EnvT) : List SExpr → Prop :=
  LibVarArgsTypingWith shippedRegistry Γ

/-- Library argument typing under a supplied layout registry: an argument list
against a library parameter-kind list, one pair at a time. -/
inductive LibArgsTypingWith (L : LayoutRegistry) (Γ : EnvT) :
    List SExpr → List LibParam → Prop where
  /-- An empty library call. -/
  | nil : LibArgsTypingWith L Γ [] []
  /-- One argument against one parameter kind, then the rest. -/
  | cons {a : SExpr} {as : List SExpr} {p : LibParam} {ps : List LibParam}
      (ha : ExprTypingWith L Γ a a.ty) (hp : LibAssignable p a.ty)
      (h : LibArgsTypingWith L Γ as ps) : LibArgsTypingWith L Γ (a :: as) (p :: ps)
  /-- A trailing varargs position: any number of remaining arguments, each
  typed at its own type. -/
  | varargs {as : List SExpr} (h : LibVarArgsTypingWith L Γ as) :
      LibArgsTypingWith L Γ as [.varargs]

/-- The shipped-registry library argument typing judgment. -/
abbrev LibArgsTyping (Γ : EnvT) : List SExpr → List LibParam → Prop :=
  LibArgsTypingWith shippedRegistry Γ

/-- An array initializer list is typed under a supplied layout registry at the
element type: at most `n` elements, each an expression assignable to the
element type, typed in the environment before the array is bound. -/
inductive InitTypingWith (L : LayoutRegistry) (Γ : EnvT) (t : STy) (n : Nat) :
    Option (List SExpr) → Prop where
  /-- No initializer leaves the array's elements unspecified. -/
  | none : InitTypingWith L Γ t n none
  /-- A braced initializer of at most `n` assignable elements. -/
  | some {xs : List SExpr} (hlen : xs.length ≤ n)
      (h : ∀ e, e ∈ xs → ExprTypingWith L Γ e e.ty ∧ Assignable e.ty t) :
      InitTypingWith L Γ t n (some xs)

/-- The shipped-registry array-initializer typing judgment. -/
abbrev InitTyping (Γ : EnvT) (t : STy) (n : Nat) : Option (List SExpr) → Prop :=
  InitTypingWith shippedRegistry Γ t n

/-- Statement typing under a supplied layout registry: `s` is well typed in
`Γ` and leaves the environment `Γ'`. Declarations extend it; every other
statement leaves it unchanged, and a branch typed in `Γ` leaves it unchanged
too, which is what excludes a declaration inside a nested statement. A block's
own result environment is its input environment: its declarations are
statically scoped, and its runtime bindings are unobservable because the names
are fresh. -/
inductive StmtTypingWith (L : LayoutRegistry) (p : Program) (rt : STy) :
    EnvT → SStmt → EnvT → Prop where
  /-- The empty statement. -/
  | skip {Γ : EnvT} : StmtTypingWith L p rt Γ .skip Γ
  /-- Two statements in order. -/
  | seq {Γ Γ₁ Γ' : EnvT} {a b : SStmt} (ha : StmtTypingWith L p rt Γ a Γ₁)
      (hb : StmtTypingWith L p rt Γ₁ b Γ') : StmtTypingWith L p rt Γ (.seq a b) Γ'
  /-- A declaration binds a fresh local of the declared type. It is an object
  declaration, so the array type is routed to `declArray`. -/
  | decl {Γ : EnvT} {x : VarName} {t : STy} {e : SExpr}
      (he : ExprTypingWith L Γ e e.ty)
      (ha : Assignable e.ty t) (hna : t.isArray = false) :
      StmtTypingWith L p rt Γ (.decl x t e) ((x, t) :: Γ)
  /-- An addressable local: the declaration allocates a cell of the declared
  type, so the name denotes the cell's address at the pointer type. -/
  | declCell {Γ : EnvT} {x : VarName} {t : STy} (hsz : 0 < STy.sizeOf t) :
      StmtTypingWith L p rt Γ (.declCell x t) ((x, .ptr t) :: Γ)
  /-- A local array declaration binds the name at the array type, so `sizeof`
  of it is the array's size; the element type is integral and the initializer,
  when present, is typed before the array is bound. -/
  | declArray {Γ : EnvT} {x : VarName} {t : STy} {n : Nat}
      {init : Option (List SExpr)} (hn : 0 < n) (hsz : 0 < STy.sizeOf t)
      (hi : t.isIntegral = true) (hinit : InitTypingWith L Γ t n init) :
      StmtTypingWith L p rt Γ (.declArray x t n init) ((x, .array t n) :: Γ)
  /-- A block runs its body, whose declarations are fresh in `Γ`; the block's
  result environment is the input environment. -/
  | block {Γ Γ' : EnvT} {body : SStmt}
      (hb : StmtTypingWith L p rt Γ body Γ') (hf : freshDecls Γ body = true) :
      StmtTypingWith L p rt Γ (.block body) Γ
  /-- An assignment: assignable right-hand side to the target's type. -/
  | assign {Γ : EnvT} {lv : SLValue} {e : SExpr}
      (hl : LValueTypingWith L Γ lv lv.ty)
      (he : ExprTypingWith L Γ e e.ty) (ha : Assignable e.ty lv.ty) :
      StmtTypingWith L p rt Γ (.assign lv e) Γ
  /-- `if` with both branches typed in `Γ`. -/
  | ite {Γ : EnvT} {c : SExpr} {t e : SStmt} (hc : ExprTypingWith L Γ c c.ty)
      (hs : c.ty.isScalar = true) (ht : StmtTypingWith L p rt Γ t Γ)
      (he : StmtTypingWith L p rt Γ e Γ) : StmtTypingWith L p rt Γ (.ite c t e) Γ
  /-- `while`: a scalar condition and a body typed in `Γ`. -/
  | loop {Γ : EnvT} {c : SExpr} {body : SStmt} (hc : ExprTypingWith L Γ c c.ty)
      (hs : c.ty.isScalar = true) (hb : StmtTypingWith L p rt Γ body Γ) :
      StmtTypingWith L p rt Γ (.loop c body) Γ
  /-- A value-less return in a `void` function. -/
  | retNone {Γ : EnvT} (h : rt = .void) : StmtTypingWith L p rt Γ (.ret none) Γ
  /-- A value return: assignable to the function's return type. -/
  | retSome {Γ : EnvT} {e : SExpr} (he : ExprTypingWith L Γ e e.ty)
      (ha : Assignable e.ty rt) : StmtTypingWith L p rt Γ (.ret (some e)) Γ
  /-- A call whose result is discarded. -/
  | callNone {Γ : EnvT} {f : String} {args : List SExpr} {fn : SFunc}
      (hfn : p.lookup f = some fn) (hargs : ArgsTypingWith L Γ args fn.params) :
      StmtTypingWith L p rt Γ (.call f args none) Γ
  /-- A call whose result is bound to a local of an assignable type. -/
  | callSome {Γ : EnvT} {f : String} {args : List SExpr} {x : VarName}
      {fn : SFunc} {t : STy}
      (hfn : p.lookup f = some fn) (hargs : ArgsTypingWith L Γ args fn.params)
      (hx : lookupLocal Γ x = some t) (ha : Assignable fn.ret t) :
      StmtTypingWith L p rt Γ (.call f args (some (x, t))) Γ
  /-- A library call whose result is discarded. -/
  | externNone {Γ : EnvT} {name : String} {args : List SExpr}
      {ps : List LibParam} {ret : STy}
      (hsig : libSig name = some (ps, ret))
      (hargs : LibArgsTypingWith L Γ args ps) :
      StmtTypingWith L p rt Γ (.externCall name args none) Γ
  /-- A library call whose result is bound to a local of an assignable type. -/
  | externSome {Γ : EnvT} {name : String} {args : List SExpr}
      {ps : List LibParam} {ret : STy} {x : VarName} {t : STy}
      (hsig : libSig name = some (ps, ret))
      (hargs : LibArgsTypingWith L Γ args ps)
      (hx : lookupLocal Γ x = some t) (ha : Assignable ret t) :
      StmtTypingWith L p rt Γ (.externCall name args (some (x, t))) Γ

/-- The shipped-registry statement typing judgment. -/
abbrev StmtTyping (p : Program) (rt : STy) : EnvT → SStmt → EnvT → Prop :=
  StmtTypingWith shippedRegistry p rt

/-- Function typing under a supplied layout registry: the body types from the
parameter environment. -/
inductive FuncTypingWith (L : LayoutRegistry) (p : Program) : SFunc → Prop where
  /-- A function whose body types from its parameters. -/
  | mk {f : SFunc} {Γ' : EnvT}
      (hb : StmtTypingWith L p f.ret f.params f.body Γ') :
      FuncTypingWith L p f

/-- The shipped-registry function typing judgment. -/
abbrev FuncTyping (p : Program) : SFunc → Prop :=
  FuncTypingWith shippedRegistry p

/-- Program typing under a supplied layout registry: every function of the
translation unit is well typed. -/
inductive ProgramTypingWith (L : LayoutRegistry) (p : Program) : Prop where
  /-- Every member of the program types. -/
  | mk (h : ∀ f, f ∈ p.funcs → FuncTypingWith L p f) : ProgramTypingWith L p

/-- The shipped-registry program typing judgment. -/
abbrev ProgramTyping (p : Program) : Prop :=
  ProgramTypingWith shippedRegistry p

/-! ## Registry-aware typing judgments -/

/-- Statement typing under a supplied layout registry and extern contract
registry: `s` is well typed in `Γ` and leaves the environment `Γ'`. The
extern-call rules resolve the call's signature through `resolveTypedCall` on
the supplied contract registry. -/
inductive StmtTypingWithExtern (L : LayoutRegistry) (R : ExternRegistry) (p : Program) (rt : STy) :
    EnvT → SStmt → EnvT → Prop where
  | skip {Γ : EnvT} : StmtTypingWithExtern L R p rt Γ .skip Γ
  | seq {Γ Γ₁ Γ' : EnvT} {a b : SStmt} (ha : StmtTypingWithExtern L R p rt Γ a Γ₁)
      (hb : StmtTypingWithExtern L R p rt Γ₁ b Γ') :
      StmtTypingWithExtern L R p rt Γ (.seq a b) Γ'
  | decl {Γ : EnvT} {x : VarName} {t : STy} {e : SExpr}
      (he : ExprTypingWith L Γ e e.ty)
      (ha : Assignable e.ty t) (hna : t.isArray = false) :
      StmtTypingWithExtern L R p rt Γ (.decl x t e) ((x, t) :: Γ)
  | declCell {Γ : EnvT} {x : VarName} {t : STy} (hsz : 0 < STy.sizeOf t) :
      StmtTypingWithExtern L R p rt Γ (.declCell x t) ((x, .ptr t) :: Γ)
  | declArray {Γ : EnvT} {x : VarName} {t : STy} {n : Nat}
      {init : Option (List SExpr)} (hn : 0 < n) (hsz : 0 < STy.sizeOf t)
      (hi : t.isIntegral = true) (hinit : InitTypingWith L Γ t n init) :
      StmtTypingWithExtern L R p rt Γ (.declArray x t n init) ((x, .array t n) :: Γ)
  | block {Γ Γ' : EnvT} {body : SStmt}
      (hb : StmtTypingWithExtern L R p rt Γ body Γ') (hf : freshDecls Γ body = true) :
      StmtTypingWithExtern L R p rt Γ (.block body) Γ
  | assign {Γ : EnvT} {lv : SLValue} {e : SExpr}
      (hl : LValueTypingWith L Γ lv lv.ty)
      (he : ExprTypingWith L Γ e e.ty) (ha : Assignable e.ty lv.ty) :
      StmtTypingWithExtern L R p rt Γ (.assign lv e) Γ
  | ite {Γ : EnvT} {c : SExpr} {t e : SStmt} (hc : ExprTypingWith L Γ c c.ty)
      (hs : c.ty.isScalar = true) (ht : StmtTypingWithExtern L R p rt Γ t Γ)
      (he : StmtTypingWithExtern L R p rt Γ e Γ) :
      StmtTypingWithExtern L R p rt Γ (.ite c t e) Γ
  | loop {Γ : EnvT} {c : SExpr} {body : SStmt} (hc : ExprTypingWith L Γ c c.ty)
      (hs : c.ty.isScalar = true) (hb : StmtTypingWithExtern L R p rt Γ body Γ) :
      StmtTypingWithExtern L R p rt Γ (.loop c body) Γ
  | retNone {Γ : EnvT} (h : rt = .void) :
      StmtTypingWithExtern L R p rt Γ (.ret none) Γ
  | retSome {Γ : EnvT} {e : SExpr} (he : ExprTypingWith L Γ e e.ty)
      (ha : Assignable e.ty rt) :
      StmtTypingWithExtern L R p rt Γ (.ret (some e)) Γ
  | callNone {Γ : EnvT} {f : String} {args : List SExpr} {fn : SFunc}
      (hfn : p.lookup f = some fn) (hargs : ArgsTypingWith L Γ args fn.params) :
      StmtTypingWithExtern L R p rt Γ (.call f args none) Γ
  | callSome {Γ : EnvT} {f : String} {args : List SExpr} {x : VarName}
      {fn : SFunc} {t : STy}
      (hfn : p.lookup f = some fn) (hargs : ArgsTypingWith L Γ args fn.params)
      (hx : lookupLocal Γ x = some t) (ha : Assignable fn.ret t) :
      StmtTypingWithExtern L R p rt Γ (.call f args (some (x, t))) Γ
  | externNone {Γ : EnvT} {name : String} {args : List SExpr}
      {ps : List LibParam} {ret : STy}
      (hsig : resolveTypedCall R name = .ok (ps, ret))
      (hargs : LibArgsTypingWith L Γ args ps) :
      StmtTypingWithExtern L R p rt Γ (.externCall name args none) Γ
  | externSome {Γ : EnvT} {name : String} {args : List SExpr}
      {ps : List LibParam} {ret : STy} {x : VarName} {t : STy}
      (hsig : resolveTypedCall R name = .ok (ps, ret))
      (hargs : LibArgsTypingWith L Γ args ps)
      (hx : lookupLocal Γ x = some t) (ha : Assignable ret t) :
      StmtTypingWithExtern L R p rt Γ (.externCall name args (some (x, t))) Γ

/-- Function typing under a layout registry and extern contract registry. -/
inductive FuncTypingWithExtern (L : LayoutRegistry) (R : ExternRegistry) (p : Program) :
    SFunc → Prop where
  | mk {f : SFunc} {Γ' : EnvT}
      (hb : StmtTypingWithExtern L R p f.ret f.params f.body Γ') :
      FuncTypingWithExtern L R p f

/-- Program typing under a layout registry and extern contract registry. -/
inductive ProgramTypingWithExtern (L : LayoutRegistry) (R : ExternRegistry) (p : Program) : Prop where
  | mk (h : ∀ f, f ∈ p.funcs → FuncTypingWithExtern L R p f) : ProgramTypingWithExtern L R p

/-! ## The decision procedure -/

/-- The registry check for a field load under a supplied layout registry: the
base type is a pointer to a struct whose recorded size and alignment agree
with the type's, whose entry passes `layoutOK`, and whose accessed-field entry
for `fname` is `(off, t)`. -/
def fieldCheckWith (L : LayoutRegistry) (baseTy : STy) (fname : String)
    (off : Nat) (t : STy) : Bool :=
  match baseTy with
  | .ptr s =>
      match s with
      | .struct sname size align =>
          match L sname with
          | some (size', align', fields) =>
              decide (size' = size) &&
                (decide (align' = align) &&
                  (layoutOK size' align' fields &&
                    decide (fieldOf? fields fname = some (off, t))))
          | none => false
      | _ => false
  | _ => false

/-- The shipped-registry field-load check. -/
def fieldCheck (baseTy : STy) (fname : String) (off : Nat) (t : STy) : Bool :=
  fieldCheckWith shippedRegistry baseTy fname off t

/-- The registry check for a field address under a supplied layout registry:
the entry passes `layoutOK`, is `(off, ft)`, and the node's type is the pointer
to `ft`. -/
def addrFieldCheckWith (L : LayoutRegistry) (baseTy : STy) (fname : String)
    (off : Nat) (t : STy) : Bool :=
  match baseTy with
  | .ptr s =>
      match s with
      | .struct sname size align =>
          match L sname with
          | some (size', align', fields) =>
              decide (size' = size) &&
                (decide (align' = align) &&
                  (layoutOK size' align' fields &&
                    (match fieldOf? fields fname with
                     | some (off', ft) => decide (off' = off ∧ t = .ptr ft)
                     | none => false)))
          | none => false
      | _ => false
  | _ => false

/-- The shipped-registry field-address check. -/
def addrFieldCheck (baseTy : STy) (fname : String) (off : Nat) (t : STy) : Bool :=
  addrFieldCheckWith shippedRegistry baseTy fname off t

/-- The registry check for an array-field decay under a supplied layout
registry: the entry passes `layoutOK`, is `(off, .array τ n)`, and the node's
type is the pointer to `τ`. -/
def decayCheckWith (L : LayoutRegistry) (baseTy : STy) (fname : String)
    (off : Nat) (t : STy) : Bool :=
  match baseTy with
  | .ptr s =>
      match s with
      | .struct sname size align =>
          match L sname with
          | some (size', align', fields) =>
              decide (size' = size) &&
                (decide (align' = align) &&
                  (layoutOK size' align' fields &&
                    (match fieldOf? fields fname with
                     | some (off', .array τ _) => decide (off' = off ∧ t = .ptr τ)
                     | _ => false)))
          | none => false
      | _ => false
  | _ => false

/-- The shipped-registry array-decay check. -/
def decayCheck (baseTy : STy) (fname : String) (off : Nat) (t : STy) : Bool :=
  decayCheckWith shippedRegistry baseTy fname off t

example : fieldCheck (.ptr (.struct "passwd" 48 8)) "pw_uid" 16 .u32 = true := by
  decide
example : fieldCheck (.ptr (.struct "passwd" 48 8)) "pw_uid" 24 .u32 = false := by
  decide

/-- The registry check for an `offsetof` under a supplied layout registry: the
base is a struct whose recorded size and alignment agree with the type's,
whose entry passes `layoutOK`, and whose accessed-field entry for `fname` has
the node's offset. -/
def offsetofCheckWith (L : LayoutRegistry) (base : STy) (fname : String)
    (off : Nat) : Bool :=
  match base with
  | .struct sname size align =>
      match L sname with
      | some (size', align', fields) =>
          decide (size' = size) &&
            (decide (align' = align) &&
              (layoutOK size' align' fields &&
                match fieldOf? fields fname with
                | some entry => decide (entry.1 = off)
                | none => false))
      | none => false
  | _ => false

/-- The shipped-registry `offsetof` check. -/
def offsetofCheck (base : STy) (fname : String) (off : Nat) : Bool :=
  offsetofCheckWith shippedRegistry base fname off

/-- Expression checking under a supplied layout registry: the node's
annotation and the annotations below it satisfy the judgment. -/
def checkExprWith (L : LayoutRegistry) (Γ : EnvT) : SExpr → Bool
  | .num n t => decide (STy.numTy n = some t)
  | .hexNum n t => decide (STy.hexNumTy n = some t)
  | .var x t => decide (lookupLocal Γ x = some t)
  | .index a i t =>
      checkExprWith L Γ a && (checkExprWith L Γ i &&
        (decide (indexElemTy a.ty = some t) && i.ty.isIntegral))
  | .un op a t =>
      match op with
      | .not => decide (t = .int) && (checkExprWith L Γ a && a.ty.isScalar)
      | .neg => promotionB a.ty t && (checkExprWith L Γ a && a.ty.isIntegral)
  | .arith _ a b t =>
      checkExprWith L Γ a &&
        (checkExprWith L Γ b && decide (STy.usualArith a.ty b.ty = some t))
  | .cmp _ a b =>
      checkExprWith L Γ a &&
        (checkExprWith L Γ b && (STy.usualConversion a.ty b.ty).isSome)
  | .ptrCmp op a b =>
      checkExprWith L Γ a && (checkExprWith L Γ b &&
        (decide (a.ty = b.ty) && (a.ty.isPointer && op.isRelational)))
  | .land a b =>
      checkExprWith L Γ a &&
        (checkExprWith L Γ b && (a.ty.isScalar && b.ty.isScalar))
  | .lor a b =>
      checkExprWith L Γ a &&
        (checkExprWith L Γ b && (a.ty.isScalar && b.ty.isScalar))
  | .cond c a b t =>
      checkExprWith L Γ c && (c.ty.isScalar &&
        (checkExprWith L Γ a &&
          (checkExprWith L Γ b && decide (STy.usualConversion a.ty b.ty = some t))))
  | .shift _ a b t =>
      checkExprWith L Γ a && (checkExprWith L Γ b && (a.ty.isIntegral &&
        (b.ty.isIntegral && promotionB a.ty t)))
  | .cast a t => checkExprWith L Γ a && castableExprBool a t
  | .addrOfIndex a i t =>
      checkExprWith L Γ a && (checkExprWith L Γ i &&
        (match indexElemTy a.ty with
         | some τ => decide (t = .ptr τ) && i.ty.isIntegral
         | none => false))
  | .fieldLoad base fname off t =>
      checkExprWith L Γ base && fieldCheckWith L base.ty fname off t
  | .addrOfField base fname off t =>
      checkExprWith L Γ base && addrFieldCheckWith L base.ty fname off t
  | .decay base fname off t =>
      checkExprWith L Γ base && decayCheckWith L base.ty fname off t
  | .memcmp a b _ =>
      checkExprWith L Γ a &&
        (checkExprWith L Γ b && (a.ty.isPointer && b.ty.isPointer))
  | .bswap32 a => checkExprWith L Γ a && decide (a.ty = .u32)
  | .sizeofType t => decide (t ≠ .void)
  | .sizeofExpr e => checkExprWith L Γ e && decide (e.ty ≠ .void)
  | .alignofType t => decide (t ≠ .void)
  | .offsetofField base fname off => offsetofCheckWith L base fname off
  | .undef _ => true

/-- The shipped-registry expression checker. -/
def checkExpr (Γ : EnvT) : SExpr → Bool := checkExprWith shippedRegistry Γ

/-- The decision procedure for `InitTypingWith`. -/
def initTypingBWith (L : LayoutRegistry) (Γ : EnvT) (t : STy) (n : Nat) :
    Option (List SExpr) → Bool
  | none => true
  | some xs =>
      decide (xs.length ≤ n) &&
        xs.all (fun e => checkExprWith L Γ e && assignable e.ty t)

/-- The shipped-registry array-initializer checker. -/
def initTypingB (Γ : EnvT) (t : STy) (n : Nat) : Option (List SExpr) → Bool :=
  initTypingBWith shippedRegistry Γ t n

/-- The varargs checker under a supplied layout registry. -/
def checkVarArgsWith (L : LayoutRegistry) (Γ : EnvT) : List SExpr → Bool
  | [] => true
  | a :: as => checkExprWith L Γ a && checkVarArgsWith L Γ as

/-- The shipped-registry varargs checker. -/
def checkVarArgs (Γ : EnvT) : List SExpr → Bool :=
  checkVarArgsWith shippedRegistry Γ

/-- Library argument checking under a supplied layout registry. -/
def checkLibArgsWith (L : LayoutRegistry) (Γ : EnvT) :
    List SExpr → List LibParam → Bool
  | [], [] => true
  | [], [.varargs] => true
  | a :: as, [.varargs] =>
      checkExprWith L Γ a && checkLibArgsWith L Γ as [.varargs]
  | a :: as, p :: ps =>
      checkExprWith L Γ a &&
        (libAssignable p a.ty && checkLibArgsWith L Γ as ps)
  | _, _ => false

/-- The shipped-registry library argument checker. -/
def checkLibArgs (Γ : EnvT) : List SExpr → List LibParam → Bool :=
  checkLibArgsWith shippedRegistry Γ

/-- Lvalue checking under a supplied layout registry. -/
def checkLValueWith (L : LayoutRegistry) (Γ : EnvT) : SLValue → Bool
  | .var x t =>
      decide (lookupLocal Γ x = some t) && decide (t.isArray = false)
  | .index a i t =>
      checkExprWith L Γ a && (checkExprWith L Γ i &&
        (decide (indexElemTy a.ty = some t) && i.ty.isIntegral))

/-- The shipped-registry lvalue checker. -/
def checkLValue (Γ : EnvT) : SLValue → Bool :=
  checkLValueWith shippedRegistry Γ

/-- Argument checking under a supplied layout registry. -/
def checkArgsWith (L : LayoutRegistry) (Γ : EnvT) :
    List SExpr → List (String × STy) → Bool
  | [], [] => true
  | a :: as, p :: ps =>
      checkExprWith L Γ a &&
        (assignable a.ty p.2 && checkArgsWith L Γ as ps)
  | _, _ => false

/-- The shipped-registry argument checker. -/
def checkArgs (Γ : EnvT) : List SExpr → List (String × STy) → Bool :=
  checkArgsWith shippedRegistry Γ

/-- Statement checking under a supplied layout registry: the statement's
typing rule premises, recursively. -/
def checkStmtWith (L : LayoutRegistry) (p : Program) (rt : STy) (Γ : EnvT) :
    SStmt → Option EnvT
  | .skip => some Γ
  | .seq a b =>
      match checkStmtWith L p rt Γ a with
      | none => none
      | some Γ₁ => checkStmtWith L p rt Γ₁ b
  | .decl x t e =>
      if (checkExprWith L Γ e && assignable e.ty t) &&
          decide (t.isArray = false) then
        some ((x, t) :: Γ)
      else none
  | .declCell x t =>
      if decide (0 < STy.sizeOf t) then some ((x, .ptr t) :: Γ) else none
  | .declArray x t n init =>
      if ((decide (0 < n) && decide (0 < STy.sizeOf t)) && t.isIntegral) then
        if initTypingBWith L Γ t n init then some ((x, .array t n) :: Γ) else none
      else none
  | .block body =>
      if freshDecls Γ body then
        match checkStmtWith L p rt Γ body with
        | none => none
        | some _ => some Γ
      else none
  | .assign lv e =>
      if (checkLValueWith L Γ lv && checkExprWith L Γ e) &&
          assignable e.ty lv.ty then some Γ
      else none
  | .ite c t e =>
      if (checkExprWith L Γ c && c.ty.isScalar) &&
          (decide (checkStmtWith L p rt Γ t = some Γ) &&
            decide (checkStmtWith L p rt Γ e = some Γ)) then some Γ
      else none
  | .loop c body =>
      if (checkExprWith L Γ c && c.ty.isScalar) &&
          decide (checkStmtWith L p rt Γ body = some Γ) then some Γ
      else none
  | .ret none => if decide (rt = .void) then some Γ else none
  | .ret (some e) =>
      if checkExprWith L Γ e && assignable e.ty rt then some Γ else none
  | .call f args dest =>
      match p.lookup f with
      | none => none
      | some fn =>
          if checkArgsWith L Γ args fn.params then
            match dest with
            | none => some Γ
            | some (x, t) =>
                if decide (lookupLocal Γ x = some t) && assignable fn.ret t then
                  some Γ
                else none
          else none
  | .externCall name args dest =>
      match libSig name with
      | none => none
      | some (ps, ret) =>
          if checkLibArgsWith L Γ args ps then
            match dest with
            | none => some Γ
            | some (x, t) =>
                if decide (lookupLocal Γ x = some t) && assignable ret t then
                  some Γ
                else none
          else none

/-- The shipped-registry statement checker. -/
def checkStmt (p : Program) (rt : STy) (Γ : EnvT) : SStmt → Option EnvT :=
  checkStmtWith shippedRegistry p rt Γ

/-- Program checking under a supplied layout registry: every function's body
checks from its parameter environment. -/
def checkProgramWith (L : LayoutRegistry) (p : Program) : Bool :=
  p.funcs.all (fun f => (checkStmtWith L p f.ret f.params f.body).isSome)

/-- The shipped-registry program checker. -/
def checkProgram (p : Program) : Bool := checkProgramWith shippedRegistry p

/-- Library argument checking with a symbol-naming diagnostic. -/
private def checkLibArgsDiagWith (L : LayoutRegistry) (Γ : EnvT) (name : String) :
    Nat → List SExpr → List LibParam → Except String Unit
  | i, [], [] => .ok ()
  | i, [], [.varargs] => .ok ()
  | i, a :: as, [.varargs] =>
      if checkExprWith L Γ a then
        checkLibArgsDiagWith L Γ name (i + 1) as [.varargs]
      else
        .error s!"library call {name}: argument {i} of {name} is not well typed"
  | i, a :: as, p :: ps =>
      if checkExprWith L Γ a then
        if libAssignable p a.ty then
          checkLibArgsDiagWith L Γ name (i + 1) as ps
        else
          .error (ResolveError.argTypeMismatch name i p a.ty).message
      else
        .error s!"library call {name}: argument {i} of {name} is not well typed"
  | i, [], p :: ps =>
      .error (ResolveError.argCountMismatch name (declaredCount (p :: ps)) i).message
  | i, _ :: _, [] =>
      .error s!"library call {name}: too many arguments for {name}"

/-- Registry-aware statement checking with named diagnostics. -/
def checkStmtWithExtern (L : LayoutRegistry) (R : ExternRegistry) (p : Program) (rt : STy) (Γ : EnvT) :
    SStmt → Except String EnvT
  | .skip => .ok Γ
  | .seq a b => do
      let Γ₁ ← checkStmtWithExtern L R p rt Γ a
      checkStmtWithExtern L R p rt Γ₁ b
  | .decl x t e =>
      if (checkExprWith L Γ e && assignable e.ty t) && decide (t.isArray = false) then
        .ok ((x, t) :: Γ)
      else .error s!"declaration of {x} is not well typed"
  | .declCell x t =>
      if decide (0 < STy.sizeOf t) then .ok ((x, .ptr t) :: Γ)
      else .error s!"cell declaration {x} has no size"
  | .declArray x t n init =>
      if ((decide (0 < n) && decide (0 < STy.sizeOf t)) && t.isIntegral) then
        if initTypingBWith L Γ t n init then .ok ((x, .array t n) :: Γ)
        else .error s!"array initializer for {x} is not well typed"
      else .error s!"array declaration {x} is not well formed"
  | .block body =>
      if freshDecls Γ body then
        match checkStmtWithExtern L R p rt Γ body with
        | .ok _ => .ok Γ
        | .error msg => .error msg
      else .error "a block declaration is not fresh in its enclosing scope"
  | .assign lv e =>
      if (checkLValueWith L Γ lv && checkExprWith L Γ e) && assignable e.ty lv.ty then
        .ok Γ
      else .error "assignment is not well typed"
  | .ite c t e => do
      if checkExprWith L Γ c && c.ty.isScalar then pure ()
      else .error "if condition is not a scalar"
      let Γt ← checkStmtWithExtern L R p rt Γ t
      if Γt = Γ then pure () else .error "a declaration in a nested statement is not admitted"
      let Γe ← checkStmtWithExtern L R p rt Γ e
      if Γe = Γ then pure () else .error "a declaration in a nested statement is not admitted"
      pure Γ
  | .loop c body => do
      if checkExprWith L Γ c && c.ty.isScalar then pure ()
      else .error "while condition is not a scalar"
      let Γb ← checkStmtWithExtern L R p rt Γ body
      if Γb = Γ then pure () else .error "a declaration in a nested statement is not admitted"
      pure Γ
  | .ret none =>
      if decide (rt = .void) then .ok Γ
      else .error "a value-returning function returns without a value"
  | .ret (some e) =>
      if checkExprWith L Γ e && assignable e.ty rt then .ok Γ
      else .error "returned value is not assignable to the return type"
  | .call f args dest => do
      let fn ← match p.lookup f with
        | some fn => pure fn
        | none => .error s!"call to undefined function {f}"
      if checkArgsWith L Γ args fn.params then pure ()
      else .error s!"call to {f}: arguments are not well typed"
      match dest with
      | none => pure Γ
      | some (x, t) =>
          if decide (lookupLocal Γ x = some t) && assignable fn.ret t then pure Γ
          else .error s!"call to {f}: result is not assignable to {x}"
  | .externCall name args dest => do
      let (ps, ret) ← match resolveTypedCall R name with
        | .ok sig => pure sig
        | .error e => .error e.message
      let declared := ps.length - (if isVariadic ps then 1 else 0)
      if args.length < declared || (!isVariadic ps && declared < args.length) then
        .error (ResolveError.argCountMismatch name declared args.length).message
      else pure ()
      checkLibArgsDiagWith L Γ name 0 args ps
      match dest with
      | none => pure Γ
      | some (x, t) =>
          if decide (lookupLocal Γ x = some t) && assignable ret t then pure Γ
          else .error (ResolveError.resultMismatch name ret t).message

/-- Program checking under a layout registry and extern contract registry. -/
private def checkFuncsWithExtern (L : LayoutRegistry) (R : ExternRegistry) (p : Program) :
    List SFunc → Except String Unit
  | [] => .ok ()
  | f :: fs => do
      let _ ← checkStmtWithExtern L R p f.ret f.params f.body
      checkFuncsWithExtern L R p fs

def checkProgramWithExtern (L : LayoutRegistry) (R : ExternRegistry) (p : Program) :
    Except String Unit :=
  checkFuncsWithExtern L R p p.funcs

/-! ## Soundness of the decision procedure -/

example : LibVarArgsTyping [] [.num 7 .int] :=
  .cons (ExprTyping.num rfl) .nil
example : checkVarArgs [] [.num 7 .int] = true := by decide
example : LibArgsTyping [] [.num 7 .int] [.varargs] :=
  .varargs (.cons (ExprTyping.num rfl) .nil)
example : checkLibArgs [] [.num 7 .int] [.varargs] = true := by decide
example : checkLibArgs [] [.num 7 .int] [.objPtr] = false := by decide

/-! ## Layout registry soundness theorems -/

private theorem layout_bad_find_none_iff (size : Nat) (fs : List Field) :
    fs.find? (fun f => !(decide (f.2.1 + STy.sizeOf f.2.2 ≤ size) &&
        decide (f.2.1 % STy.alignOf f.2.2 = 0))) = none ↔
      fs.all (fun f => decide (f.2.1 + STy.sizeOf f.2.2 ≤ size) &&
        decide (f.2.1 % STy.alignOf f.2.2 = 0)) = true := by
  rw [List.find?_eq_none, List.all_eq_true]
  constructor
  · intro h x hx
    have hx' := h x hx
    cases hp : (decide (x.2.1 + STy.sizeOf x.2.2 ≤ size) &&
        decide (x.2.1 % STy.alignOf x.2.2 = 0)) with
    | true => rfl
    | false => simp [hp] at hx'
  · intro h x hx
    have hx' := h x hx
    simp [hx']

/-- Layout error diagnostic agrees with layoutOK. -/
theorem layoutError?_none_iff (sname : String) (size align : Nat) (fs : List Field) : layoutError? sname size align fs = none ↔ layoutOK size align fs = true := by
  unfold layoutError? layoutOK
  by_cases halign : align = 0
  · simp [halign]
  · have hgt : align > 0 := Nat.pos_of_ne_zero halign
    by_cases hmod : size % align = 0
    · have hfind := layout_bad_find_none_iff size fs
      cases hf : fs.find? (fun f => !(decide (f.2.1 + STy.sizeOf f.2.2 ≤ size) &&
          decide (f.2.1 % STy.alignOf f.2.2 = 0))) with
      | none =>
          have hall : (fs.all (fun f => decide (f.2.1 + STy.sizeOf f.2.2 ≤ size) &&
              decide (f.2.1 % STy.alignOf f.2.2 = 0))) = true := hfind.mp hf
          simp [halign, hgt, hmod, hall]
      | some f =>
          have hbad := List.find?_some hf
          have hmem := List.mem_of_find?_eq_some hf
          have hnot : (fs.all (fun f => decide (f.2.1 + STy.sizeOf f.2.2 ≤ size) &&
              decide (f.2.1 % STy.alignOf f.2.2 = 0))) = false := by
            cases hg : (fs.all (fun f => decide (f.2.1 + STy.sizeOf f.2.2 ≤ size) &&
                decide (f.2.1 % STy.alignOf f.2.2 = 0))) with
            | false => rfl
            | true =>
                have hgood := (List.all_eq_true.mp hg) f hmem
                simp [hgood] at hbad
          simp [halign, hgt, hmod, hnot]
          by_cases hc : size < f.2.1 + STy.sizeOf f.2.2 <;> simp [hc]
    · rw [ite_eq_right halign, ite_eq_left hmod]
      simp [hgt, hmod]

/-- Supplied-registry field-load check is sound. -/
theorem fieldCheckWith_sound {L : LayoutRegistry} {baseTy : STy} {fname : String} {off : Nat} {t : STy} (h : fieldCheckWith L baseTy fname off t = true) : ∃ (sname : String) (size align : Nat) (fields : List Field), baseTy = .ptr (.struct sname size align) ∧ L sname = some (size, align, fields) ∧ layoutOK size align fields = true ∧ fieldOf? fields fname = some (off, t) := by
  unfold fieldCheckWith at h
  split at h
  · rename_i s
    split at h
    · rename_i sname size align
      cases hs : L sname with
      | none => simp [hs] at h
      | some info =>
          obtain ⟨size', align', fields⟩ := info
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨he1, he2, hl, hf⟩ := h
          rw [he1, he2] at hs hl
          exact ⟨sname, size, align, fields, rfl, hs, hl, hf⟩
    · simp at h
  · simp at h

/-- Supplied-registry field-address check is sound. -/
theorem addrFieldCheckWith_sound {L : LayoutRegistry} {baseTy : STy} {fname : String} {off : Nat} {t : STy} (h : addrFieldCheckWith L baseTy fname off t = true) : ∃ (sname : String) (size align : Nat) (fields : List Field) (ft : STy), baseTy = .ptr (.struct sname size align) ∧ L sname = some (size, align, fields) ∧ layoutOK size align fields = true ∧ fieldOf? fields fname = some (off, ft) ∧ t = .ptr ft := by
  unfold addrFieldCheckWith at h
  split at h
  · rename_i s
    split at h
    · rename_i sname size align
      cases hs : L sname with
      | none => simp [hs] at h
      | some info =>
          obtain ⟨size', align', fields⟩ := info
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨he1, he2, hl, hf⟩ := h
          rw [he1, he2] at hs hl
          cases hfo : fieldOf? fields fname with
          | none => simp [hfo] at hf
          | some entry =>
              obtain ⟨off', ft⟩ := entry
              simp only [hfo, decide_eq_true_eq] at hf
              obtain ⟨hoff, hptr⟩ := hf
              rw [hoff] at hfo
              exact ⟨sname, size, align, fields, ft, rfl, hs, hl, hfo, hptr⟩
    · simp at h
  · simp at h

/-- Supplied-registry array-decay check is sound. -/
theorem decayCheckWith_sound {L : LayoutRegistry} {baseTy : STy} {fname : String} {off : Nat} {t : STy} (h : decayCheckWith L baseTy fname off t = true) : ∃ (sname : String) (size align : Nat) (fields : List Field) (τ : STy) (n : Nat), baseTy = .ptr (.struct sname size align) ∧ L sname = some (size, align, fields) ∧ layoutOK size align fields = true ∧ fieldOf? fields fname = some (off, .array τ n) ∧ t = .ptr τ := by
  unfold decayCheckWith at h
  split at h
  · rename_i s
    split at h
    · rename_i sname size align
      cases hs : L sname with
      | none => simp [hs] at h
      | some info =>
          obtain ⟨size', align', fields⟩ := info
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨he1, he2, hl, hf⟩ := h
          rw [he1, he2] at hs hl
          cases hfo : fieldOf? fields fname with
          | none => simp [hfo] at hf
          | some entry =>
              obtain ⟨off', ft⟩ := entry
              cases ft with
              | array τ n =>
                  simp only [hfo, decide_eq_true_eq] at hf
                  obtain ⟨hoff, hptr⟩ := hf
                  rw [hoff] at hfo
                  exact ⟨sname, size, align, fields, τ, n, rfl, hs, hl, hfo, hptr⟩
              | _ => simp [hfo] at hf
    · simp at h
  · simp at h

/-- Supplied-registry offsetof check is sound. -/
theorem offsetofCheckWith_sound {L : LayoutRegistry} {base : STy} {fname : String} {off : Nat} (h : offsetofCheckWith L base fname off = true) : ∃ (sname : String) (size align : Nat) (fields : List Field) (ft : STy), base = .struct sname size align ∧ L sname = some (size, align, fields) ∧ layoutOK size align fields = true ∧ fieldOf? fields fname = some (off, ft) := by
  unfold offsetofCheckWith at h
  split at h
  · rename_i sname size align
    cases hs : L sname with
    | none => simp [hs] at h
    | some info =>
        obtain ⟨size', align', fields⟩ := info
        simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨he1, he2, hl, hf⟩ := h
        rw [he1, he2] at hs hl
        cases hfo : fieldOf? fields fname with
        | none => simp [hfo] at hf
        | some entry =>
            obtain ⟨off', ft⟩ := entry
            simp only [hfo, decide_eq_true_eq] at hf
            rw [hf] at hfo
            exact ⟨sname, size, align, fields, ft, rfl, hs, hl, hfo⟩
  · simp at h

/-- Supplied-registry expression checker is sound. -/
theorem checkExprWith_sound (L : LayoutRegistry) (Γ : EnvT) : ∀ (e : SExpr), checkExprWith L Γ e = true → ExprTypingWith L Γ e e.ty
  | .num n t, h => by
      simp only [checkExprWith, decide_eq_true_eq] at h
      exact ExprTypingWith.num h
  | .hexNum n t, h => by
      simp only [checkExprWith, decide_eq_true_eq] at h
      exact ExprTypingWith.hexNum h
  | .var x t, h => by
      simp only [checkExprWith, decide_eq_true_eq] at h
      exact ExprTypingWith.var h
  | .index a i t, h => by
      simp only [checkExprWith, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨ha, hi, hp, hk⟩ := h
      exact ExprTypingWith.index (checkExprWith_sound L Γ a ha) (checkExprWith_sound L Γ i hi) hp hk
  | .un op a t, h => by
      cases op with
      | not =>
          simp only [checkExprWith, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨ht, ha, hs⟩ := h
          cases ht
          exact ExprTypingWith.unNot (checkExprWith_sound L Γ a ha) hs
      | neg =>
          simp only [checkExprWith, Bool.and_eq_true] at h
          obtain ⟨hpr, ha, hi⟩ := h
          exact ExprTypingWith.unNeg (checkExprWith_sound L Γ a ha) hi (promotionB_sound hpr)
  | .arith op a b t, h => by
      simp only [checkExprWith, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨ha, hb, ht⟩ := h
      exact ExprTypingWith.arith (checkExprWith_sound L Γ a ha) (checkExprWith_sound L Γ b hb) ht
  | .cmp op a b, h => by
      simp only [checkExprWith, Bool.and_eq_true] at h
      obtain ⟨ha, hb, hc⟩ := h
      cases hconv : STy.usualConversion a.ty b.ty with
      | none => simp [hconv] at hc
      | some tc =>
          exact ExprTypingWith.cmp (checkExprWith_sound L Γ a ha) (checkExprWith_sound L Γ b hb) hconv
  | .ptrCmp op a b, h => by
      simp only [checkExprWith, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨ha, hb, heq, hp, hr⟩ := h
      exact ExprTypingWith.ptrCmp (checkExprWith_sound L Γ a ha) (checkExprWith_sound L Γ b hb) heq hp hr
  | .land a b, h => by
      simp only [checkExprWith, Bool.and_eq_true] at h
      obtain ⟨ha, hb, hsa, hsb⟩ := h
      exact ExprTypingWith.land (checkExprWith_sound L Γ a ha) (checkExprWith_sound L Γ b hb) hsa hsb
  | .lor a b, h => by
      simp only [checkExprWith, Bool.and_eq_true] at h
      obtain ⟨ha, hb, hsa, hsb⟩ := h
      exact ExprTypingWith.lor (checkExprWith_sound L Γ a ha) (checkExprWith_sound L Γ b hb) hsa hsb
  | .cond c a b t, h => by
      simp only [checkExprWith, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hc, hsc, ha, hb, ht⟩ := h
      exact ExprTypingWith.cond (checkExprWith_sound L Γ c hc) hsc (checkExprWith_sound L Γ a ha)
        (checkExprWith_sound L Γ b hb) ht
  | .shift op a b t, h => by
      simp only [checkExprWith, Bool.and_eq_true] at h
      obtain ⟨ha, hb, hia, hib, ht⟩ := h
      exact ExprTypingWith.shift (checkExprWith_sound L Γ a ha) (checkExprWith_sound L Γ b hb)
        hia hib (promotionB_sound ht)
  | .cast a t, h => by
      simp only [checkExprWith, Bool.and_eq_true] at h
      obtain ⟨ha, hc⟩ := h
      exact ExprTypingWith.cast (checkExprWith_sound L Γ a ha) (castableExpr_sound hc)
  | .addrOfIndex a i t, h => by
      simp only [checkExprWith, Bool.and_eq_true] at h
      obtain ⟨ha, hi, hm⟩ := h
      cases hie : indexElemTy a.ty with
      | none => simp [hie] at hm
      | some τ =>
          simp only [hie, Bool.and_eq_true, decide_eq_true_eq] at hm
          obtain ⟨ht, hk⟩ := hm
          cases ht
          exact ExprTypingWith.addrOfIndex (checkExprWith_sound L Γ a ha) (checkExprWith_sound L Γ i hi)
            hie hk
  | .fieldLoad base fname off t, h => by
      simp only [checkExprWith, Bool.and_eq_true] at h
      obtain ⟨hb, hf⟩ := h
      obtain ⟨sname, size, align, fields, hty, hs, hl, hfo⟩ := fieldCheckWith_sound hf
      exact ExprTypingWith.fieldLoad (checkExprWith_sound L Γ base hb) hty hs hl hfo
  | .addrOfField base fname off t, h => by
      simp only [checkExprWith, Bool.and_eq_true] at h
      obtain ⟨hb, hf⟩ := h
      obtain ⟨sname, size, align, fields, ft, hty, hs, hl, hfo, ht⟩ := addrFieldCheckWith_sound hf
      exact ExprTypingWith.addrOfField (checkExprWith_sound L Γ base hb) hty hs hl hfo ht
  | .decay base fname off t, h => by
      simp only [checkExprWith, Bool.and_eq_true] at h
      obtain ⟨hb, hf⟩ := h
      obtain ⟨sname, size, align, fields, τ, n, hty, hs, hl, hfo, ht⟩ := decayCheckWith_sound hf
      exact ExprTypingWith.decay (checkExprWith_sound L Γ base hb) hty hs hl hfo ht
  | .memcmp a b n, h => by
      simp only [checkExprWith, Bool.and_eq_true] at h
      obtain ⟨ha, hb, hpa, hpb⟩ := h
      exact ExprTypingWith.memcmp (checkExprWith_sound L Γ a ha) (checkExprWith_sound L Γ b hb) hpa hpb
  | .bswap32 a, h => by
      simp only [checkExprWith, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨ha, hu⟩ := h
      exact ExprTypingWith.bswap32 (checkExprWith_sound L Γ a ha) hu
  | .sizeofType t, h => by
      simp only [checkExprWith, decide_eq_true_eq] at h
      exact ExprTypingWith.sizeofType h
  | .sizeofExpr e, h => by
      simp only [checkExprWith, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨he, ht⟩ := h
      exact ExprTypingWith.sizeofExpr (checkExprWith_sound L Γ e he) ht
  | .alignofType t, h => by
      simp only [checkExprWith, decide_eq_true_eq] at h
      exact ExprTypingWith.alignofType h
  | .offsetofField base fname off, h => by
      obtain ⟨sname, size, align, fields, ft, hty, hs, hl, hfo⟩ := offsetofCheckWith_sound h
      exact ExprTypingWith.offsetofField hty hs hl hfo
  | .undef t, _ => ExprTypingWith.undef

/-- Supplied-registry lvalue checker is sound. -/
theorem checkLValueWith_sound (L : LayoutRegistry) (Γ : EnvT) : ∀ (lv : SLValue), checkLValueWith L Γ lv = true → LValueTypingWith L Γ lv lv.ty
  | .var x t, h => by
      simp only [checkLValueWith, Bool.and_eq_true, decide_eq_true_eq] at h
      exact LValueTypingWith.var h.1 h.2
  | .index a i t, h => by
      simp only [checkLValueWith, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨ha, hi, hp, hk⟩ := h
      exact LValueTypingWith.index (checkExprWith_sound L Γ a ha) (checkExprWith_sound L Γ i hi) hp hk

/-- Supplied-registry argument checker is sound. -/
theorem checkArgsWith_sound (L : LayoutRegistry) (Γ : EnvT) : ∀ (args : List SExpr) (ps : List (String × STy)), checkArgsWith L Γ args ps = true → ArgsTypingWith L Γ args ps
  | [], ps => by
      cases ps with
      | nil => intro _; exact ArgsTypingWith.nil
      | cons p ps => intro h; simp [checkArgsWith] at h
  | a :: as, ps => by
      cases ps with
      | nil => intro h; simp [checkArgsWith] at h
      | cons p ps =>
          intro h
          simp only [checkArgsWith, Bool.and_eq_true] at h
          obtain ⟨ha, hp, hrest⟩ := h
          exact ArgsTypingWith.cons (checkExprWith_sound L Γ a ha) (assignable_sound hp)
            (checkArgsWith_sound L Γ as ps hrest)

/-- Supplied-registry varargs checker is sound. -/
theorem checkVarArgsWith_sound (L : LayoutRegistry) (Γ : EnvT) : ∀ (args : List SExpr), checkVarArgsWith L Γ args = true → LibVarArgsTypingWith L Γ args := by
  intro args
  induction args with
  | nil => intro _; exact LibVarArgsTypingWith.nil
  | cons a as ih =>
      intro h
      simp only [checkVarArgsWith, Bool.and_eq_true] at h
      exact LibVarArgsTypingWith.cons (checkExprWith_sound L Γ a h.1) (ih h.2)

/-- Supplied-registry library-argument checker is sound. -/
theorem checkLibArgsWith_sound (L : LayoutRegistry) (Γ : EnvT) : ∀ (args : List SExpr) (ps : List LibParam), checkLibArgsWith L Γ args ps = true → LibArgsTypingWith L Γ args ps := by
  have bridge : ∀ (as : List SExpr), LibArgsTypingWith L Γ as [.varargs] →
      LibVarArgsTypingWith L Γ as := by
    intro as h
    cases h with
    | varargs hva => exact hva
    | cons _ hp _ => cases hp
  intro args
  induction args with
  | nil =>
      intro ps h
      cases ps with
      | nil => exact LibArgsTypingWith.nil
      | cons p ps =>
          cases p with
          | objPtr => simp [checkLibArgsWith] at h
          | size => simp [checkLibArgsWith] at h
          | varargs =>
              cases ps with
              | nil => exact LibArgsTypingWith.varargs LibVarArgsTypingWith.nil
              | cons _ _ => simp [checkLibArgsWith] at h
  | cons a as ih =>
      intro ps h
      cases ps with
      | nil => simp [checkLibArgsWith] at h
      | cons p ps =>
          cases p with
          | objPtr =>
              simp only [checkLibArgsWith, Bool.and_eq_true] at h
              exact LibArgsTypingWith.cons (checkExprWith_sound L Γ a h.1)
                (libAssignable_sound h.2.1) (ih ps h.2.2)
          | size =>
              simp only [checkLibArgsWith, Bool.and_eq_true] at h
              exact LibArgsTypingWith.cons (checkExprWith_sound L Γ a h.1)
                (libAssignable_sound h.2.1) (ih ps h.2.2)
          | varargs =>
              cases ps with
              | nil =>
                  simp only [checkLibArgsWith, Bool.and_eq_true] at h
                  exact LibArgsTypingWith.varargs
                    (LibVarArgsTypingWith.cons (checkExprWith_sound L Γ a h.1)
                      (bridge as (ih [.varargs] h.2)))
              | cons _ _ => simp [checkLibArgsWith, libAssignable] at h

/-- Supplied-registry array-initializer checker is sound. -/
theorem initTypingBWith_sound {L : LayoutRegistry} {Γ : EnvT} {t : STy} {n : Nat} {init : Option (List SExpr)} (h : initTypingBWith L Γ t n init = true) : InitTypingWith L Γ t n init := by
  cases init with
  | none => exact InitTypingWith.none
  | some xs =>
      simp only [initTypingBWith, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at h
      exact InitTypingWith.some h.1 (fun e he => by
        have hpair := h.2 e he
        exact ⟨checkExprWith_sound L Γ e hpair.1, assignable_sound hpair.2⟩)

/-- Supplied-registry statement checker is sound. -/
theorem checkStmtWith_sound (L : LayoutRegistry) (p : Program) (rt : STy) : ∀ (s : SStmt) (Γ Γ' : EnvT), checkStmtWith L p rt Γ s = some Γ' → StmtTypingWith L p rt Γ s Γ' := by
  intro s
  induction s with
  | skip =>
      intro Γ Γ' h
      simp only [checkStmtWith, Option.some.injEq] at h
      cases h
      exact StmtTypingWith.skip
  | seq a b iha ihb =>
      intro Γ Γ' h
      simp only [checkStmtWith] at h
      cases ha : checkStmtWith L p rt Γ a with
      | none => simp [ha] at h
      | some Γ₁ =>
          simp only [ha] at h
          exact StmtTypingWith.seq (iha Γ Γ₁ ha) (ihb Γ₁ Γ' h)
  | decl x t e =>
      intro Γ Γ' h
      simp only [checkStmtWith] at h
      split at h
      · rename_i hc
        have hc' : ((checkExprWith L Γ e && assignable e.ty t) && decide (t.isArray = false)) = true := hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
        simp only [Option.some.injEq] at h
        cases h
        exact StmtTypingWith.decl (checkExprWith_sound L Γ e hc'.1.1)
          (assignable_sound hc'.1.2) hc'.2
      · simp_all
  | declCell x t =>
      intro Γ Γ' h
      simp only [checkStmtWith] at h
      split at h
      · rename_i hsz
        simp only [Option.some.injEq] at h
        cases h
        exact StmtTypingWith.declCell (of_decide_eq_true hsz)
      · simp_all
  | declArray x t n init =>
      intro Γ Γ' h
      simp only [checkStmtWith] at h
      split at h
      · rename_i hc
        have hc' : ((decide (0 < n) && decide (0 < STy.sizeOf t)) &&
            t.isIntegral) = true := hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
        split at h
        · rename_i hint
          simp only [Option.some.injEq] at h
          cases h
          exact StmtTypingWith.declArray hc'.1.1 hc'.1.2 hc'.2 (initTypingBWith_sound hint)
        · simp_all
      · simp_all
  | block body ihb =>
      intro Γ Γ' h
      simp only [checkStmtWith] at h
      split at h
      · rename_i hf
        cases hbody : checkStmtWith L p rt Γ body with
        | none => simp [hbody] at h
        | some Γ₁ =>
            simp only [hbody, Option.some.injEq] at h
            cases h
            exact StmtTypingWith.block (ihb Γ Γ₁ hbody) hf
      · simp_all
  | assign lv e =>
      intro Γ Γ' h
      simp only [checkStmtWith] at h
      split at h
      · rename_i hc
        have hc' : ((checkLValueWith L Γ lv && checkExprWith L Γ e) &&
            assignable e.ty lv.ty) = true := hc
        simp only [Bool.and_eq_true] at hc'
        simp only [Option.some.injEq] at h
        cases h
        exact StmtTypingWith.assign (checkLValueWith_sound L Γ lv hc'.1.1)
          (checkExprWith_sound L Γ e hc'.1.2) (assignable_sound hc'.2)
      · simp_all
  | ite c t e iht ihe =>
      intro Γ Γ' h
      simp only [checkStmtWith] at h
      split at h
      · rename_i hc
        have hc' : ((checkExprWith L Γ c && c.ty.isScalar) &&
            (decide (checkStmtWith L p rt Γ t = some Γ) &&
              decide (checkStmtWith L p rt Γ e = some Γ))) = true := hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
        simp only [Option.some.injEq] at h
        cases h
        exact StmtTypingWith.ite (checkExprWith_sound L Γ c hc'.1.1) hc'.1.2
          (iht Γ Γ hc'.2.1) (ihe Γ Γ hc'.2.2)
      · simp_all
  | loop c body ihb =>
      intro Γ Γ' h
      simp only [checkStmtWith] at h
      split at h
      · rename_i hc
        have hc' : ((checkExprWith L Γ c && c.ty.isScalar) &&
            decide (checkStmtWith L p rt Γ body = some Γ)) = true := hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
        simp only [Option.some.injEq] at h
        cases h
        exact StmtTypingWith.loop (checkExprWith_sound L Γ c hc'.1.1) hc'.1.2 (ihb Γ Γ hc'.2)
      · simp_all
  | ret e =>
      intro Γ Γ' h
      cases e with
      | none =>
          simp only [checkStmtWith] at h
          split at h
          · rename_i hc
            rw [decide_eq_true_eq] at hc
            simp only [Option.some.injEq] at h
            cases h
            exact StmtTypingWith.retNone hc
          · simp_all
      | some e =>
          simp only [checkStmtWith] at h
          split at h
          · rename_i hc
            have hc' : (checkExprWith L Γ e && assignable e.ty rt) = true := hc
            simp only [Bool.and_eq_true] at hc'
            simp only [Option.some.injEq] at h
            cases h
            exact StmtTypingWith.retSome (checkExprWith_sound L Γ e hc'.1) (assignable_sound hc'.2)
          · simp_all
  | call f args dest =>
      intro Γ Γ' h
      simp only [checkStmtWith] at h
      cases hlookup : p.lookup f with
      | none => simp [hlookup] at h
      | some fn =>
          simp only [hlookup] at h
          split at h
          · rename_i hc
            revert h
            cases dest with
            | none =>
                intro h
                simp only [Option.some.injEq] at h
                cases h
                exact StmtTypingWith.callNone hlookup
                  (checkArgsWith_sound L Γ args fn.params hc)
            | some xt =>
                intro h
                obtain ⟨x, t⟩ := xt
                simp only at h
                split at h
                · rename_i hd
                  have hd' : (decide (lookupLocal Γ x = some t) &&
                      assignable fn.ret t) = true := hd
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
                  simp only [Option.some.injEq] at h
                  cases h
                  exact StmtTypingWith.callSome hlookup
                    (checkArgsWith_sound L Γ args fn.params hc) hd'.1
                    (assignable_sound hd'.2)
                · simp_all
          · simp_all
  | externCall name args dest =>
      intro Γ Γ' h
      simp only [checkStmtWith] at h
      cases hsig : libSig name with
      | none => simp [hsig] at h
      | some psret =>
          obtain ⟨ps, ret⟩ := psret
          simp only [hsig] at h
          split at h
          · rename_i hc
            revert h
            cases dest with
            | none =>
                intro h
                simp only [Option.some.injEq] at h
                cases h
                exact StmtTypingWith.externNone hsig
                  (checkLibArgsWith_sound L Γ args ps hc)
            | some xt =>
                intro h
                obtain ⟨x, t⟩ := xt
                simp only at h
                split at h
                · rename_i hd
                  have hd' : (decide (lookupLocal Γ x = some t) &&
                      assignable ret t) = true := hd
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
                  simp only [Option.some.injEq] at h
                  cases h
                  exact StmtTypingWith.externSome hsig
                    (checkLibArgsWith_sound L Γ args ps hc) hd'.1
                    (assignable_sound hd'.2)
                · simp_all
          · simp_all

/-- Supplied-registry program checker is sound. -/
theorem checkProgramWith_sound (L : LayoutRegistry) (p : Program) (h : checkProgramWith L p = true) : ProgramTypingWith L p := by
  unfold checkProgramWith at h
  rw [List.all_eq_true] at h
  refine ProgramTypingWith.mk fun f hf => ?_
  have hf' := h f hf
  rw [Option.isSome_iff_exists] at hf'
  obtain ⟨Γ', hΓ'⟩ := hf'
  exact FuncTypingWith.mk (checkStmtWith_sound L p f.ret f.body f.params Γ' hΓ')

/-- The diagnostic library-argument checker accepts only typed arguments. -/
private theorem checkLibArgsDiagWith_sound (L : LayoutRegistry) (Γ : EnvT) (name : String) :
    ∀ (i : Nat) (args : List SExpr) (ps : List LibParam),
      checkLibArgsDiagWith L Γ name i args ps = .ok () →
      LibArgsTypingWith L Γ args ps := by
  have bridge : ∀ (as : List SExpr), LibArgsTypingWith L Γ as [.varargs] →
      LibVarArgsTypingWith L Γ as := by
    intro as h
    cases h with
    | varargs hva => exact hva
    | cons _ hp _ => cases hp
  intro i args
  induction args generalizing i with
  | nil =>
      intro ps h
      cases ps with
      | nil => exact LibArgsTypingWith.nil
      | cons p ps =>
          cases p with
          | objPtr => simp [checkLibArgsDiagWith] at h
          | size => simp [checkLibArgsDiagWith] at h
          | varargs =>
              cases ps with
              | nil => exact LibArgsTypingWith.varargs LibVarArgsTypingWith.nil
              | cons _ _ => simp [checkLibArgsDiagWith] at h
  | cons a as ih =>
      intro ps h
      cases ps with
      | nil => simp [checkLibArgsDiagWith] at h
      | cons p ps =>
          cases p with
          | objPtr =>
              simp only [checkLibArgsDiagWith] at h
              split at h
              · rename_i ha
                split at h
                · rename_i hp
                  exact LibArgsTypingWith.cons (checkExprWith_sound L Γ a ha)
                    (libAssignable_sound hp) (ih (i + 1) ps h)
                · simp at h
              · simp at h
          | size =>
              simp only [checkLibArgsDiagWith] at h
              split at h
              · rename_i ha
                split at h
                · rename_i hp
                  exact LibArgsTypingWith.cons (checkExprWith_sound L Γ a ha)
                    (libAssignable_sound hp) (ih (i + 1) ps h)
                · simp at h
              · simp at h
          | varargs =>
              cases ps with
              | nil =>
                  simp only [checkLibArgsDiagWith] at h
                  split at h
                  · rename_i ha
                    exact LibArgsTypingWith.varargs
                      (LibVarArgsTypingWith.cons (checkExprWith_sound L Γ a ha)
                        (bridge as (ih (i + 1) [.varargs] h)))
                  · simp at h
              | cons _ _ =>
                  simp only [checkLibArgsDiagWith, libAssignable] at h
                  split at h <;> simp at h

/-- Registry-aware statement checking is sound. -/
theorem checkStmtWithExtern_sound (L : LayoutRegistry) (R : ExternRegistry) (p : Program) (rt : STy) : ∀ (s : SStmt) (Γ Γ' : EnvT), checkStmtWithExtern L R p rt Γ s = .ok Γ' → StmtTypingWithExtern L R p rt Γ s Γ' := by
  intro s
  induction s with
  | skip =>
      intro Γ Γ' h
      simp only [checkStmtWithExtern, Except.ok.injEq] at h
      cases h
      exact StmtTypingWithExtern.skip
  | seq a b iha ihb =>
      intro Γ Γ' h
      simp only [checkStmtWithExtern] at h
      cases ha : checkStmtWithExtern L R p rt Γ a with
      | error e => simp [ha, Bind.bind, Except.bind] at h
      | ok Γ₁ =>
          simp only [ha, Bind.bind, Except.bind] at h
          exact StmtTypingWithExtern.seq (iha Γ Γ₁ ha) (ihb Γ₁ Γ' h)
  | decl x t e =>
      intro Γ Γ' h
      simp only [checkStmtWithExtern] at h
      split at h
      · rename_i hc
        have hc' : ((checkExprWith L Γ e && assignable e.ty t) && decide (t.isArray = false)) = true := hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
        simp only [Except.ok.injEq] at h
        cases h
        exact StmtTypingWithExtern.decl (checkExprWith_sound L Γ e hc'.1.1)
          (assignable_sound hc'.1.2) hc'.2
      · simp at h
  | declCell x t =>
      intro Γ Γ' h
      simp only [checkStmtWithExtern] at h
      split at h
      · rename_i hsz
        simp only [Except.ok.injEq] at h
        cases h
        exact StmtTypingWithExtern.declCell (of_decide_eq_true hsz)
      · simp at h
  | declArray x t n init =>
      intro Γ Γ' h
      simp only [checkStmtWithExtern] at h
      split at h
      · rename_i hc
        have hc' : ((decide (0 < n) && decide (0 < STy.sizeOf t)) &&
            t.isIntegral) = true := hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
        split at h
        · rename_i hint
          simp only [Except.ok.injEq] at h
          cases h
          exact StmtTypingWithExtern.declArray hc'.1.1 hc'.1.2 hc'.2 (initTypingBWith_sound hint)
        · simp at h
      · simp at h
  | block body ihb =>
      intro Γ Γ' h
      simp only [checkStmtWithExtern] at h
      split at h
      · rename_i hf
        cases hbody : checkStmtWithExtern L R p rt Γ body with
        | error msg => simp [hbody] at h
        | ok Γ₁ =>
            simp only [hbody, Except.ok.injEq] at h
            cases h
            exact StmtTypingWithExtern.block (ihb Γ Γ₁ hbody) hf
      · simp at h
  | assign lv e =>
      intro Γ Γ' h
      simp only [checkStmtWithExtern] at h
      split at h
      · rename_i hc
        have hc' : ((checkLValueWith L Γ lv && checkExprWith L Γ e) &&
            assignable e.ty lv.ty) = true := hc
        simp only [Bool.and_eq_true] at hc'
        simp only [Except.ok.injEq] at h
        cases h
        exact StmtTypingWithExtern.assign (checkLValueWith_sound L Γ lv hc'.1.1)
          (checkExprWith_sound L Γ e hc'.1.2) (assignable_sound hc'.2)
      · simp at h
  | ite c t e iht ihe =>
      intro Γ Γ' h
      simp only [checkStmtWithExtern] at h
      by_cases hc : (checkExprWith L Γ c && c.ty.isScalar) = true
      · have hc' := hc
        simp only [Bool.and_eq_true] at hc'
        simp [hc, Bind.bind, Except.bind, Except.pure, Pure.pure] at h
        cases ht : checkStmtWithExtern L R p rt Γ t with
        | error msg => simp [ht, Bind.bind, Except.bind] at h
        | ok Γt =>
            simp only [ht, Bind.bind, Except.bind] at h
            by_cases hteq : Γt = Γ
            · subst Γt
              simp [Bind.bind, Except.bind, Except.pure, Pure.pure] at h
              cases he : checkStmtWithExtern L R p rt Γ e with
              | error msg => simp [he, Bind.bind, Except.bind] at h
              | ok Γe =>
                  simp only [he, Bind.bind, Except.bind] at h
                  by_cases heeq : Γe = Γ
                  · subst Γe
                    simp [Bind.bind, Except.bind, Except.pure, Pure.pure] at h
                    cases h
                    exact StmtTypingWithExtern.ite (checkExprWith_sound L Γ c hc'.1)
                      hc'.2 (iht Γ Γ ht) (ihe Γ Γ he)
                  · simp [heeq, Bind.bind, Except.bind] at h
            · simp [hteq, Bind.bind, Except.bind] at h
      · simp [hc, Bind.bind, Except.bind] at h
  | loop c body ihb =>
      intro Γ Γ' h
      simp only [checkStmtWithExtern] at h
      by_cases hc : (checkExprWith L Γ c && c.ty.isScalar) = true
      · have hc' := hc
        simp only [Bool.and_eq_true] at hc'
        simp [hc, Bind.bind, Except.bind, Except.pure, Pure.pure] at h
        cases hb : checkStmtWithExtern L R p rt Γ body with
        | error msg => simp [hb, Bind.bind, Except.bind] at h
        | ok Γb =>
            simp only [hb, Bind.bind, Except.bind] at h
            by_cases hbeq : Γb = Γ
            · subst Γb
              simp [Bind.bind, Except.bind, Except.pure, Pure.pure] at h
              cases h
              exact StmtTypingWithExtern.loop (checkExprWith_sound L Γ c hc'.1) hc'.2 (ihb Γ Γ hb)
            · simp [hbeq, Bind.bind, Except.bind] at h
      · simp [hc, Bind.bind, Except.bind] at h
  | ret e =>
      intro Γ Γ' h
      cases e with
      | none =>
          simp only [checkStmtWithExtern] at h
          split at h
          · rename_i hc
            rw [decide_eq_true_eq] at hc
            simp only [Except.ok.injEq] at h
            cases h
            exact StmtTypingWithExtern.retNone hc
          · simp at h
      | some e =>
          simp only [checkStmtWithExtern] at h
          split at h
          · rename_i hc
            have hc' : (checkExprWith L Γ e && assignable e.ty rt) = true := hc
            simp only [Bool.and_eq_true] at hc'
            simp only [Except.ok.injEq] at h
            cases h
            exact StmtTypingWithExtern.retSome (checkExprWith_sound L Γ e hc'.1) (assignable_sound hc'.2)
          · simp at h
  | call f args dest =>
      intro Γ Γ' h
      simp only [checkStmtWithExtern] at h
      cases hlookup : p.lookup f with
      | none => simp [hlookup, Bind.bind, Except.bind] at h
      | some fn =>
          simp only [hlookup, Bind.bind, Except.bind, Except.pure, Pure.pure] at h
          by_cases hargs : checkArgsWith L Γ args fn.params = true
          · simp [hargs, Bind.bind, Except.bind, Except.pure, Pure.pure] at h
            cases dest with
            | none =>
                simp only [Except.ok.injEq] at h
                cases h
                exact StmtTypingWithExtern.callNone hlookup
                  (checkArgsWith_sound L Γ args fn.params hargs)
            | some xt =>
                obtain ⟨x, t⟩ := xt
                simp only [Bind.bind, Except.bind, Except.pure, Pure.pure] at h
                by_cases hd : lookupLocal Γ x = some t ∧ assignable fn.ret t = true
                · rw [if_pos hd] at h
                  simp only [Except.ok.injEq] at h
                  cases h
                  exact StmtTypingWithExtern.callSome hlookup
                    (checkArgsWith_sound L Γ args fn.params hargs) hd.1
                    (assignable_sound hd.2)
                · rw [if_neg hd] at h
                  simp at h
          · simp [hargs, Bind.bind, Except.bind] at h
  | externCall name args dest =>
      intro Γ Γ' h
      simp only [checkStmtWithExtern] at h
      cases hres : resolveTypedCall R name with
      | error e => simp [hres, Bind.bind, Except.bind] at h
      | ok psret =>
          obtain ⟨ps, ret⟩ := psret
          simp only [hres, Bind.bind, Except.bind, Except.pure, Pure.pure] at h
          by_cases hcount :
              (args.length < ps.length - (if isVariadic ps then 1 else 0) ||
                (!isVariadic ps && ps.length - (if isVariadic ps then 1 else 0) < args.length)) = true
          · simp [hcount, Bind.bind, Except.bind] at h
          · simp [hcount, Bind.bind, Except.bind, Except.pure, Pure.pure] at h
            cases hlib : checkLibArgsDiagWith L Γ name 0 args ps with
            | error msg => simp [hlib, Bind.bind, Except.bind] at h
            | ok u =>
                cases u
                simp only [hlib, Bind.bind, Except.bind] at h
                cases dest with
                | none =>
                    simp only [Except.ok.injEq] at h
                    cases h
                    exact StmtTypingWithExtern.externNone hres
                      (checkLibArgsDiagWith_sound L Γ name 0 args ps hlib)
                | some xt =>
                    obtain ⟨x, t⟩ := xt
                    simp only [Bind.bind, Except.bind, Except.pure, Pure.pure] at h
                    by_cases hd : lookupLocal Γ x = some t ∧ assignable ret t = true
                    · rw [if_pos hd] at h
                      simp only [Except.ok.injEq] at h
                      cases h
                      exact StmtTypingWithExtern.externSome hres
                        (checkLibArgsDiagWith_sound L Γ name 0 args ps hlib) hd.1
                        (assignable_sound hd.2)
                    · rw [if_neg hd] at h
                      simp at h

/-- Registry-aware program checking is sound. -/
theorem checkProgramWithExtern_sound (L : LayoutRegistry) (R : ExternRegistry) (p : Program) (h : checkProgramWithExtern L R p = .ok ()) : ProgramTypingWithExtern L R p := by
  have hfs : ∀ (fs : List SFunc), checkFuncsWithExtern L R p fs = .ok () →
      ∀ f, f ∈ fs → FuncTypingWithExtern L R p f := by
    intro fs
    induction fs with
    | nil => intro _ f hf; cases hf
    | cons f fs ih =>
        intro hf g hg
        simp only [checkFuncsWithExtern] at hf
        cases hstmt : checkStmtWithExtern L R p f.ret f.params f.body with
        | error e => simp [hstmt, Bind.bind, Except.bind] at hf
        | ok Γ' =>
            simp only [hstmt, Bind.bind, Except.bind] at hf
            rcases List.mem_cons.mp hg with hgf | hgs
            · cases hgf
              exact FuncTypingWithExtern.mk
                (checkStmtWithExtern_sound L R p f.ret f.body f.params Γ' hstmt)
            · exact ih hf g hgs
  unfold checkProgramWithExtern at h
  exact ProgramTypingWithExtern.mk (fun f hf => hfs p.funcs h f hf)

/-- The expression checker accepts only typed expressions. -/
theorem checkExpr_sound (Γ : EnvT) : ∀ (e : SExpr), checkExpr Γ e = true →
    ExprTyping Γ e e.ty :=
  checkExprWith_sound shippedRegistry Γ

/-- The lvalue checker accepts only typed lvalues. -/
theorem checkLValue_sound (Γ : EnvT) : ∀ (lv : SLValue), checkLValue Γ lv = true →
    LValueTyping Γ lv lv.ty :=
  checkLValueWith_sound shippedRegistry Γ

/-- The argument checker accepts only typed argument lists. -/
theorem checkArgs_sound (Γ : EnvT) : ∀ (args : List SExpr) (ps : List (String × STy)),
    checkArgs Γ args ps = true → ArgsTyping Γ args ps :=
  checkArgsWith_sound shippedRegistry Γ

/-- The varargs checker accepts only typed argument lists. -/
theorem checkVarArgs_sound (Γ : EnvT) : ∀ (args : List SExpr),
    checkVarArgs Γ args = true → LibVarArgsTyping Γ args :=
  checkVarArgsWith_sound shippedRegistry Γ

/-- The library argument checker accepts only typed library argument lists. -/
theorem checkLibArgs_sound (Γ : EnvT) : ∀ (args : List SExpr) (ps : List LibParam),
    checkLibArgs Γ args ps = true → LibArgsTyping Γ args ps :=
  checkLibArgsWith_sound shippedRegistry Γ

/-- The array-initializer checker accepts only typed initializers. -/
theorem initTypingB_sound {Γ : EnvT} {t : STy} {n : Nat} {init : Option (List SExpr)}
    (h : initTypingB Γ t n init = true) : InitTyping Γ t n init := by
  unfold initTypingB at h
  exact initTypingBWith_sound h

/-- The statement checker accepts only typed statements. -/
theorem checkStmt_sound (p : Program) (rt : STy) :
    ∀ (s : SStmt) (Γ : EnvT) (Γ' : EnvT),
      checkStmt p rt Γ s = some Γ' → StmtTyping p rt Γ s Γ' :=
  checkStmtWith_sound shippedRegistry p rt

/-- The program checker accepts only typed programs. -/
theorem checkProgram_sound (p : Program) (h : checkProgram p = true) :
    ProgramTyping p := by
  unfold checkProgram at h
  exact checkProgramWith_sound shippedRegistry p h

/-- The field-load check accepts only a registry entry at the node's offset and
type. -/
theorem fieldCheck_sound {baseTy : STy} {fname : String} {off : Nat} {t : STy}
    (h : fieldCheck baseTy fname off t = true) :
    ∃ (sname : String) (size align : Nat) (fields : List Field),
      baseTy = .ptr (.struct sname size align) ∧
        structInfo sname = some (size, align, fields) ∧
        fieldOf? fields fname = some (off, t) := by
  unfold fieldCheck at h
  obtain ⟨sname, size, align, fields, hty, hs, _, hfo⟩ := fieldCheckWith_sound h
  exact ⟨sname, size, align, fields, hty, hs, hfo⟩

/-- The field-address check accepts only a registry entry whose type is the
pointed-to type. -/
theorem addrFieldCheck_sound {baseTy : STy} {fname : String} {off : Nat} {t : STy}
    (h : addrFieldCheck baseTy fname off t = true) :
    ∃ (sname : String) (size align : Nat) (fields : List Field) (ft : STy),
      baseTy = .ptr (.struct sname size align) ∧
        structInfo sname = some (size, align, fields) ∧
        fieldOf? fields fname = some (off, ft) ∧ t = .ptr ft := by
  unfold addrFieldCheck at h
  obtain ⟨sname, size, align, fields, ft, hty, hs, _, hfo, ht⟩ :=
    addrFieldCheckWith_sound h
  exact ⟨sname, size, align, fields, ft, hty, hs, hfo, ht⟩

/-- The decay check accepts only an array entry whose element type is the
pointed-to type. -/
theorem decayCheck_sound {baseTy : STy} {fname : String} {off : Nat} {t : STy}
    (h : decayCheck baseTy fname off t = true) :
    ∃ (sname : String) (size align : Nat) (fields : List Field) (τ : STy) (n : Nat),
      baseTy = .ptr (.struct sname size align) ∧
        structInfo sname = some (size, align, fields) ∧
        fieldOf? fields fname = some (off, .array τ n) ∧ t = .ptr τ := by
  unfold decayCheck at h
  obtain ⟨sname, size, align, fields, τ, n, hty, hs, _, hfo, ht⟩ := decayCheckWith_sound h
  exact ⟨sname, size, align, fields, τ, n, hty, hs, hfo, ht⟩

/-- The `offsetof` check accepts only a registry entry at the node's offset. -/
theorem offsetofCheck_sound {base : STy} {fname : String} {off : Nat}
    (h : offsetofCheck base fname off = true) :
    ∃ (sname : String) (size align : Nat) (fields : List Field) (ft : STy),
      base = .struct sname size align ∧
        structInfo sname = some (size, align, fields) ∧
        fieldOf? fields fname = some (off, ft) := by
  unfold offsetofCheck at h
  obtain ⟨sname, size, align, fields, ft, hty, hs, _, hfo⟩ := offsetofCheckWith_sound h
  exact ⟨sname, size, align, fields, ft, hty, hs, hfo⟩

/-! ## The annotation algorithm -/

/-- Resolve a field of a pointer-to-struct base expression through the supplied
layout registry: the field's byte offset and type. The diagnostics match the
field-load diagnostics: an unregistered struct, a layout fault, a
size/alignment disagreement, an unregistered field, or a base that is not a
pointer to a struct. -/
private def inferFieldAddrWith (L : LayoutRegistry) (base' : SExpr)
    (fname : String) : Except String (Nat × STy) :=
  match base'.ty with
  | .ptr (.struct sname size align) =>
      match L sname with
      | none => .error s!"struct {sname} is outside the layout registry"
      | some (rsize, ralign, fields) =>
          match layoutError? sname rsize ralign fields with
          | some msg => .error msg
          | none =>
              if rsize = size && ralign = align then
                match fieldOf? fields fname with
                | some (off, t) => .ok (off, t)
                | none => .error s!"field {fname} is outside the layout registry for struct {sname}"
              else .error s!"struct {sname} layout size {size} align {align} disagrees with registry size {rsize} align {ralign}"
  | _ => .error "member access through a pointer to a non-struct"

/-- Wrap a null pointer constant in an explicit cast to a pointer target when
plain assignability does not already accept it. -/
private def coerceNullAssign (e : SExpr) (t : STy) : SExpr :=
  if !assignable e.ty t && isNullConst e && t.isPointer then .cast e t else e

/-- Wrap a null pointer constant library argument in a cast to `void *` when
an object-pointer parameter kind would otherwise not see a pointer. -/
private def coerceNullLib (p : LibParam) (e : SExpr) : SExpr :=
  match p with
  | .objPtr =>
      if !libAssignable p e.ty && isNullConst e then .cast e (.ptr .void) else e
  | _ => e

/-- A null-pointer equality or inequality comparison lowered to pointer
truthiness: `p == 0` is `!p` and `p != 0` is `!!p`. Relational comparisons are
not lowered here. -/
private def nullCmpExpr (op : SCmpOp) (p : SExpr) : SExpr :=
  match op with
  | .ne => .un .not (.un .not p .int) .int
  | _ => .un .not p .int

/-- Coerce the left arm of a conditional: a null pointer constant becomes an
explicit cast to the other arm's pointer type. -/
private def condLeft (a b : SExpr) : SExpr :=
  if isNullConst a && b.ty.isPointer then .cast a b.ty else a

/-- Coerce the right arm of a conditional: a null pointer constant becomes an
explicit cast to the already-coerced left arm's pointer type. -/
private def condRight (a b : SExpr) : SExpr :=
  if isNullConst b && a.ty.isPointer then .cast b a.ty else b

/-- Annotate a conditional expression once its condition and arms are
annotated: null arms are cast to the other arm's pointer type, then the arms
must share a sequence type. -/
private def condExprOf (c' a b : SExpr) : Except String SExpr :=
  let a' := condLeft a b
  let b' := condRight a' b
  match STy.usualConversion a'.ty b'.ty with
  | some t => .ok (.cond c' a' b' t)
  | none => .error "conditional arms have no common type"

/-- Annotate an untyped expression under a supplied layout registry: a type
error is an error, never a guess, and registry refusals name the struct,
field, offset and size involved. -/
def inferExprWith (L : LayoutRegistry) (Γ : EnvT) : UExpr → Except String SExpr
  | .num n =>
      match STy.numTy n with
      | some t => .ok (.num n t)
      | none => .error s!"literal {n} has no type in the admitted subset"
  | .hexNum n =>
      match STy.hexNumTy n with
      | some t => .ok (.hexNum n t)
      | none => .error s!"hexadecimal literal {n} has no type in the admitted subset"
  | .var x =>
      match lookupLocal Γ x with
      | some t => .ok (.var x t)
      | none => .error s!"undeclared local {x}"
  | .index a i => do
      let a' ← inferExprWith L Γ a
      let i' ← inferExprWith L Γ i
      match indexElemTy a'.ty with
      | some τ =>
          if i'.ty.isIntegral then .ok (.index a' i' τ)
          else .error "array index is not an integer"
      | none => .error "indexed expression is not a pointer or array"
  | .un op a => do
      let a' ← inferExprWith L Γ a
      match op with
      | .not =>
          if a'.ty.isScalar then .ok (.un .not a' .int)
          else .error "logical not of a non-scalar"
      | .neg =>
          if a'.ty.isIntegral then .ok (.un .neg a' a'.ty.promote)
          else .error "negation of a non-integer"
  | .arith op a b => do
      let a' ← inferExprWith L Γ a
      let b' ← inferExprWith L Γ b
      match STy.usualArith a'.ty b'.ty with
      | some t => .ok (.arith op a' b' t)
      | none => .error "arithmetic operands have no common integer type"
  | .cmp op a b => do
      let a' ← inferExprWith L Γ a
      let b' ← inferExprWith L Γ b
      match STy.usualConversion a'.ty b'.ty with
      | some tc =>
          if tc.isPointer && op.isRelational then .ok (.ptrCmp op a' b')
          else .ok (.cmp op a' b')
      | none =>
          if op.isRelational then .error "comparison operands have no common type"
          else if a'.ty.isPointer && isNullConst b' then .ok (nullCmpExpr op a')
          else if b'.ty.isPointer && isNullConst a' then .ok (nullCmpExpr op b')
          else .error "comparison operands have no common type"
  | .land a b => do
      let a' ← inferExprWith L Γ a
      let b' ← inferExprWith L Γ b
      if a'.ty.isScalar && b'.ty.isScalar then .ok (.land a' b')
      else .error "logical and of a non-scalar"
  | .lor a b => do
      let a' ← inferExprWith L Γ a
      let b' ← inferExprWith L Γ b
      if a'.ty.isScalar && b'.ty.isScalar then .ok (.lor a' b')
      else .error "logical or of a non-scalar"
  | .cond c a b => do
      let c' ← inferExprWith L Γ c
      if !c'.ty.isScalar then .error "condition of a conditional expression is not a scalar"
      let a0 ← inferExprWith L Γ a
      let b0 ← inferExprWith L Γ b
      condExprOf c' a0 b0
  | .shift op a b => do
      let a' ← inferExprWith L Γ a
      let b' ← inferExprWith L Γ b
      if a'.ty.isIntegral && b'.ty.isIntegral then
        .ok (.shift op a' b' a'.ty.promote)
      else .error "shift operands are not integers"
  | .cast a t => do
      let a' ← inferExprWith L Γ a
      if castableExprBool a' t then .ok (.cast a' t)
      else .error "cast is not an integer or pointer conversion"
  | .addrOfIndex a i => do
      let a' ← inferExprWith L Γ a
      let i' ← inferExprWith L Γ i
      match indexElemTy a'.ty with
      | some τ =>
          if i'.ty.isIntegral then .ok (.addrOfIndex a' i' (.ptr τ))
          else .error "index of an address-of is not an integer"
      | none => .error "address-of indexing applies to a pointer or array"
  | .sizeofType t =>
      if t = .void then .error "sizeof of void" else .ok (.sizeofType t)
  | .sizeofExpr e => do
      let e' ← inferExprWith L Γ e
      if e'.ty = .void then .error "sizeof of a void expression"
      else .ok (.sizeofExpr e')
  | .alignofType t =>
      if t = .void then .error "_Alignof of void" else .ok (.alignofType t)
  | .offsetofField base fname off =>
      match base with
      | .struct sname size align =>
          match L sname with
          | none => .error s!"offsetof of struct {sname} is outside the layout registry"
          | some (rsize, ralign, fields) =>
              match layoutError? sname rsize ralign fields with
              | some msg => .error msg
              | none =>
                  if size = rsize && align = ralign then
                    match fieldOf? fields fname with
                    | some (roff, _) =>
                        if roff = off then .ok (.offsetofField base fname off)
                        else .error s!"offsetof of field {fname} in struct {sname} has offset {off}, registry records {roff}"
                    | none => .error s!"offsetof of field {fname} in struct {sname} is outside the layout registry"
                  else .error s!"offsetof base struct {sname} size {size} align {align} disagrees with registry size {rsize} align {ralign}"
      | _ => .error "offsetof of a non-struct type"
  | .fieldLoad base fname => do
      let base' ← inferExprWith L Γ base
      match base'.ty with
      | .ptr (.struct sname size align) =>
          match L sname with
          | some (rsize, ralign, fields) =>
              match layoutError? sname rsize ralign fields with
              | some msg => .error msg
              | none =>
                  if rsize = size && ralign = align then
                    match fieldOf? fields fname with
                    | some (off, t) => pure (.fieldLoad base' fname off t)
                    | none => .error s!"field {fname} is outside the layout registry for struct {sname}"
                  else .error s!"struct {sname} layout size {size} align {align} disagrees with registry size {rsize} align {ralign}"
          | none => .error s!"struct {sname} is outside the layout registry"
      | _ => .error "member access through a pointer to a non-struct"
  | .addrOfField base fname => do
      let base' ← inferExprWith L Γ base
      let (off, ft) ← inferFieldAddrWith L base' fname
      pure (.addrOfField base' fname off (.ptr ft))
  | .postIncDeref _ =>
      .error "post-increment pointer dereference must be lowered by the reader"

/-- The shipped-registry expression inference. -/
def inferExpr (Γ : EnvT) : UExpr → Except String SExpr :=
  inferExprWith shippedRegistry Γ

/-- Annotate an untyped assignment target under a supplied layout registry. -/
def inferLValueWith (L : LayoutRegistry) (Γ : EnvT) :
    ULValue → Except String SLValue
  | .var x =>
      match lookupLocal Γ x with
      | some t =>
          if t.isArray then .error s!"array {x} is not an assignable lvalue"
          else .ok (.var x t)
      | none => .error s!"undeclared local {x}"
  | .index a i => do
      let a' ← inferExprWith L Γ a
      let i' ← inferExprWith L Γ i
      match indexElemTy a'.ty with
      | some τ =>
          if i'.ty.isIntegral then .ok (.index a' i' τ)
          else .error "array index is not an integer"
      | none => .error "indexed expression is not a pointer or array"
  | .field base fname => do
      let base' ← inferExprWith L Γ base
      let (off, ft) ← inferFieldAddrWith L base' fname
      pure (.index (.addrOfField base' fname off (.ptr ft)) (.num 0 .int) ft)

/-- The shipped-registry lvalue inference. -/
def inferLValue (Γ : EnvT) : ULValue → Except String SLValue :=
  inferLValueWith shippedRegistry Γ

/-- Annotate an argument list against a parameter type list under a supplied
layout registry. -/
def inferArgsWith (L : LayoutRegistry) (Γ : EnvT) :
    List UExpr → List STy → Except String (List SExpr)
  | [], [] => .ok []
  | a :: as, p :: ps => do
      let a0 ← inferExprWith L Γ a
      let a' := coerceNullAssign a0 p
      if assignable a'.ty p then pure ()
      else .error "call argument is not assignable to its parameter type"
      let rest ← inferArgsWith L Γ as ps
      pure (a' :: rest)
  | _, _ => .error "call argument count disagrees with the parameter list"

/-- The shipped-registry argument inference. -/
def inferArgs (Γ : EnvT) : List UExpr → List STy → Except String (List SExpr) :=
  inferArgsWith shippedRegistry Γ

/-- Annotate a library call's argument list against its parameter kinds under a
supplied layout registry. A varargs position accepts any number of further
arguments, each typed at its own type. -/
def inferLibArgsWith (L : LayoutRegistry) (Γ : EnvT) :
    List UExpr → List LibParam → Except String (List SExpr)
  | [], [] => .ok []
  | [], [.varargs] => .ok []
  | a :: as, [.varargs] => do
      let a' ← inferExprWith L Γ a
      let rest ← inferLibArgsWith L Γ as [.varargs]
      pure (a' :: rest)
  | a :: as, p :: ps => do
      let a0 ← inferExprWith L Γ a
      let a' := coerceNullLib p a0
      if libAssignable p a'.ty then pure () else
        .error "library call argument is not assignable to its parameter kind"
      let rest ← inferLibArgsWith L Γ as ps
      pure (a' :: rest)
  | _, _ => .error "library call argument count disagrees with the parameter list"

/-- The shipped-registry library-argument inference. -/
def inferLibArgs (Γ : EnvT) : List UExpr → List LibParam → Except String (List SExpr) :=
  inferLibArgsWith shippedRegistry Γ

/-- Annotate an untyped statement under a supplied layout registry, threading
the local environment. -/
def inferStmtWith (L : LayoutRegistry) (rt : STy) (sigs : List FuncSig)
    (Γ : EnvT) : UStmt → Except String (SStmt × EnvT)
  | .skip => .ok (.skip, Γ)
  | .seq a b => do
      let (a', Γ₁) ← inferStmtWith L rt sigs Γ a
      let (b', Γ') ← inferStmtWith L rt sigs Γ₁ b
      pure (.seq a' b', Γ')
  | .decl x t e => do
      if t.isArray then .error "an array object is declared with an array declaration"
      else pure ()
      let e0 ← inferExprWith L Γ e
      let e' := coerceNullAssign e0 t
      if assignable e'.ty t then pure () else
        .error s!"initializer of {x} is not assignable to its declared type"
      pure (.decl x t e', (x, t) :: Γ)
  | .declUninit x t =>
      if t.isArray then .error "an array object is declared with an array declaration"
      else pure (.decl x t (.undef t), (x, t) :: Γ)
  | .declArray x t n init => do
      if t.isIntegral then pure () else
        .error "array element type is not an integer"
      if 0 < n then pure () else .error "array length is not positive"
      if 0 < STy.sizeOf t then pure () else .error "array element type has no size"
      let init' ← match init with
        | none => pure none
        | some xs =>
            if xs.length ≤ n then pure () else .error "too many array initializers"
            let xs' ← xs.mapM (inferExprWith L Γ)
            if xs'.all (fun e => assignable e.ty t) then pure (some xs')
            else .error "array initializer is not assignable to the element type"
      pure (.declArray x t n init', (x, .array t n) :: Γ)
  | .block body => do
      let (body', _) ← inferStmtWith L rt sigs Γ body
      if freshDecls Γ body' then pure (.block body', Γ)
      else .error "a block declaration is not fresh in its enclosing scope"
  | .assign lv rhs => do
      let lv' ← inferLValueWith L Γ lv
      let rhs0 ← inferExprWith L Γ rhs
      let rhs' := coerceNullAssign rhs0 lv'.ty
      if assignable rhs'.ty lv'.ty then pure () else
        .error "assigned value is not assignable to the target"
      pure (.assign lv' rhs', Γ)
  | .assignOp op lv rhs => do
      let lv' ← inferLValueWith L Γ lv
      let rhs' ← inferExprWith L Γ rhs
      match op with
      | .add =>
          if lv'.ty.isIntegral then
            match STy.usualArith lv'.ty rhs'.ty with
            | some t =>
                if assignable t lv'.ty then
                  pure (.assign lv' (.arith .add lv'.toExpr rhs' t), Γ)
                else .error "compound assignment result is not assignable to the target"
            | none => .error "compound assignment operands have no common integer type"
          else
            match lv', rhs' with
            | .var p (.ptr τ), .num k .int =>
                pure (.assign (.var p (.ptr τ))
                  (.addrOfIndex (.var p (.ptr τ)) (.num k .int) (.ptr τ)), Γ)
            | _, _ =>
                .error "compound assignment on a pointer requires a variable and a literal index"
      | .sub =>
          if lv'.ty.isIntegral then
            match STy.usualArith lv'.ty rhs'.ty with
            | some t =>
                if assignable t lv'.ty then
                  pure (.assign lv' (.arith .sub lv'.toExpr rhs' t), Γ)
                else .error "compound assignment result is not assignable to the target"
            | none => .error "compound assignment operands have no common integer type"
          else
            match lv', rhs' with
            | .var p (.ptr τ), .num k .int =>
                pure (.assign (.var p (.ptr τ))
                  (.addrOfIndex (.var p (.ptr τ)) (.un .neg (.num k .int) .int)
                    (.ptr τ)), Γ)
            | _, _ =>
                .error "compound assignment on a pointer requires a variable and a literal index"
      | _ => .error "only += and -= are admitted as compound assignments"
  | .ite c t e => do
      let c' ← inferExprWith L Γ c
      if !c'.ty.isScalar then .error "if condition is not a scalar"
      let (t', Γt) ← inferStmtWith L rt sigs Γ t
      if Γt = Γ then pure () else .error "a declaration in a nested statement is not admitted"
      let (e', Γe) ← inferStmtWith L rt sigs Γ e
      if Γe = Γ then pure () else .error "a declaration in a nested statement is not admitted"
      pure (.ite c' t' e', Γ)
  | .loop c body => do
      let c' ← inferExprWith L Γ c
      if !c'.ty.isScalar then .error "while condition is not a scalar"
      let (body', Γb) ← inferStmtWith L rt sigs Γ body
      if Γb = Γ then pure () else .error "a declaration in a nested statement is not admitted"
      pure (.loop c' body', Γ)
  | .doWhile body c => do
      let (body', Γb) ← inferStmtWith L rt sigs Γ body
      if Γb = Γ then pure () else .error "a declaration in a do/while body is not admitted"
      let c' ← inferExprWith L Γ c
      if !c'.ty.isScalar then .error "do/while condition is not a scalar"
      pure (SStmt.doWhile body' c', Γ)
  | .ret none =>
      if rt = .void then .ok (.ret none, Γ)
      else .error "a value-returning function returns without a value"
  | .ret (some e) => do
      let e0 ← inferExprWith L Γ e
      let e' := coerceNullAssign e0 rt
      if assignable e'.ty rt then pure () else
        .error "returned value is not assignable to the return type"
      pure (.ret (some e'), Γ)
  | .call f args dest => do
      let (kr, params) ← match lookupSig sigs f with
        | some s => pure s
        | none => .error s!"call to undefined function {f}"
      let args' ← inferArgsWith L Γ args params
      match dest with
      | none => pure (.call f args' none, Γ)
      | some x =>
          match lookupLocal Γ x with
          | none => .error s!"call destination {x} is not declared"
          | some t =>
              if assignable kr t then pure () else
                .error s!"call result is not assignable to {x}"
              pure (.call f args' (some (x, t)), Γ)
  | .externCall name args dest => do
      let (ps, ret) ← match libSig name with
        | some s => pure s
        | none => .error s!"call to undefined library function {name}"
      let args' ← inferLibArgsWith L Γ args ps
      match dest with
      | none => pure (.externCall name args' none, Γ)
      | some x =>
          match lookupLocal Γ x with
          | none => .error s!"call destination {x} is not declared"
          | some t =>
              if assignable ret t then pure () else
                .error s!"library call result is not assignable to {x}"
              pure (.externCall name args' (some (x, t)), Γ)

/-- The shipped-registry statement inference. -/
def inferStmt (rt : STy) (sigs : List FuncSig) (Γ : EnvT) :
    UStmt → Except String (SStmt × EnvT) :=
  inferStmtWith shippedRegistry rt sigs Γ

/-- Annotate one function under a supplied layout registry. -/
def inferFuncWith (L : LayoutRegistry) (sigs : List FuncSig)
    (f : UFunc) : Except String SFunc := do
  let (body', _) ← inferStmtWith L f.ret sigs f.params f.body
  pure { name := f.name, ret := f.ret, params := f.params, body := body' }

/-- The shipped-registry function inference. -/
def inferFunc (sigs : List FuncSig) (f : UFunc) : Except String SFunc :=
  inferFuncWith shippedRegistry sigs f

/-- Annotate a whole program under a supplied layout registry. -/
def inferProgramWith (L : LayoutRegistry) (fs : List UFunc) :
    Except String Program := do
  let sigs := sigsOf fs
  let fs' ← fs.mapM (inferFuncWith L sigs)
  pure { funcs := fs' }

/-- The shipped-registry program inference. -/
def inferProgram (fs : List UFunc) : Except String Program :=
  inferProgramWith shippedRegistry fs

/-- Library argument inference with a symbol-naming diagnostic. -/
private def inferLibArgsDiagWith (L : LayoutRegistry) (Γ : EnvT) (name : String) :
    Nat → List UExpr → List LibParam → Except String (List SExpr)
  | i, [], [] => .ok []
  | i, [], [.varargs] => .ok []
  | i, a :: as, [.varargs] => do
      let a' ← inferExprWith L Γ a
      let rest ← inferLibArgsDiagWith L Γ name (i + 1) as [.varargs]
      pure (a' :: rest)
  | i, a :: as, p :: ps => do
      let a0 ← inferExprWith L Γ a
      let a' := coerceNullLib p a0
      if libAssignable p a'.ty then pure () else
        .error (ResolveError.argTypeMismatch name i p a'.ty).message
      let rest ← inferLibArgsDiagWith L Γ name (i + 1) as ps
      pure (a' :: rest)
  | i, [], p :: ps =>
      .error (ResolveError.argCountMismatch name (declaredCount (p :: ps)) i).message
  | i, _ :: _, [] =>
      .error s!"library call {name}: too many arguments for {name}"

/-- Annotate an untyped statement under a layout registry and extern contract
registry, threading the local environment. -/
def inferStmtWithExtern (L : LayoutRegistry) (R : ExternRegistry) (rt : STy)
    (sigs : List FuncSig) (Γ : EnvT) : UStmt → Except String (SStmt × EnvT)
  | .skip => .ok (.skip, Γ)
  | .seq a b => do
      let (a', Γ₁) ← inferStmtWithExtern L R rt sigs Γ a
      let (b', Γ') ← inferStmtWithExtern L R rt sigs Γ₁ b
      pure (.seq a' b', Γ')
  | .decl x t e => do
      if t.isArray then .error "an array object is declared with an array declaration"
      else pure ()
      let e0 ← inferExprWith L Γ e
      let e' := coerceNullAssign e0 t
      if assignable e'.ty t then pure () else
        .error s!"initializer of {x} is not assignable to its declared type"
      pure (.decl x t e', (x, t) :: Γ)
  | .declUninit x t =>
      if t.isArray then .error "an array object is declared with an array declaration"
      else pure (.decl x t (.undef t), (x, t) :: Γ)
  | .declArray x t n init => do
      if t.isIntegral then pure () else
        .error "array element type is not an integer"
      if 0 < n then pure () else .error "array length is not positive"
      if 0 < STy.sizeOf t then pure () else .error "array element type has no size"
      let init' ← match init with
        | none => pure none
        | some xs =>
            if xs.length ≤ n then pure () else .error "too many array initializers"
            let xs' ← xs.mapM (inferExprWith L Γ)
            if xs'.all (fun e => assignable e.ty t) then pure (some xs')
            else .error "array initializer is not assignable to the element type"
      pure (.declArray x t n init', (x, .array t n) :: Γ)
  | .block body => do
      let (body', _) ← inferStmtWithExtern L R rt sigs Γ body
      if freshDecls Γ body' then pure (.block body', Γ)
      else .error "a block declaration is not fresh in its enclosing scope"
  | .assign lv rhs => do
      let lv' ← inferLValueWith L Γ lv
      let rhs0 ← inferExprWith L Γ rhs
      let rhs' := coerceNullAssign rhs0 lv'.ty
      if assignable rhs'.ty lv'.ty then pure () else
        .error "assigned value is not assignable to the target"
      pure (.assign lv' rhs', Γ)
  | .assignOp op lv rhs => do
      let lv' ← inferLValueWith L Γ lv
      let rhs' ← inferExprWith L Γ rhs
      match op with
      | .add =>
          if lv'.ty.isIntegral then
            match STy.usualArith lv'.ty rhs'.ty with
            | some t =>
                if assignable t lv'.ty then
                  pure (.assign lv' (.arith .add lv'.toExpr rhs' t), Γ)
                else .error "compound assignment result is not assignable to the target"
            | none => .error "compound assignment operands have no common integer type"
          else
            match lv', rhs' with
            | .var p (.ptr τ), .num k .int =>
                pure (.assign (.var p (.ptr τ))
                  (.addrOfIndex (.var p (.ptr τ)) (.num k .int) (.ptr τ)), Γ)
            | _, _ =>
                .error "compound assignment on a pointer requires a variable and a literal index"
      | .sub =>
          if lv'.ty.isIntegral then
            match STy.usualArith lv'.ty rhs'.ty with
            | some t =>
                if assignable t lv'.ty then
                  pure (.assign lv' (.arith .sub lv'.toExpr rhs' t), Γ)
                else .error "compound assignment result is not assignable to the target"
            | none => .error "compound assignment operands have no common integer type"
          else
            match lv', rhs' with
            | .var p (.ptr τ), .num k .int =>
                pure (.assign (.var p (.ptr τ))
                  (.addrOfIndex (.var p (.ptr τ)) (.un .neg (.num k .int) .int)
                    (.ptr τ)), Γ)
            | _, _ =>
                .error "compound assignment on a pointer requires a variable and a literal index"
      | _ => .error "only += and -= are admitted as compound assignments"
  | .ite c t e => do
      let c' ← inferExprWith L Γ c
      if !c'.ty.isScalar then .error "if condition is not a scalar"
      let (t', Γt) ← inferStmtWithExtern L R rt sigs Γ t
      if Γt = Γ then pure () else .error "a declaration in a nested statement is not admitted"
      let (e', Γe) ← inferStmtWithExtern L R rt sigs Γ e
      if Γe = Γ then pure () else .error "a declaration in a nested statement is not admitted"
      pure (.ite c' t' e', Γ)
  | .loop c body => do
      let c' ← inferExprWith L Γ c
      if !c'.ty.isScalar then .error "while condition is not a scalar"
      let (body', Γb) ← inferStmtWithExtern L R rt sigs Γ body
      if Γb = Γ then pure () else .error "a declaration in a nested statement is not admitted"
      pure (.loop c' body', Γ)
  | .doWhile body c => do
      let (body', Γb) ← inferStmtWithExtern L R rt sigs Γ body
      if Γb = Γ then pure () else .error "a declaration in a do/while body is not admitted"
      let c' ← inferExprWith L Γ c
      if !c'.ty.isScalar then .error "do/while condition is not a scalar"
      pure (SStmt.doWhile body' c', Γ)
  | .ret none =>
      if rt = .void then .ok (.ret none, Γ)
      else .error "a value-returning function returns without a value"
  | .ret (some e) => do
      let e0 ← inferExprWith L Γ e
      let e' := coerceNullAssign e0 rt
      if assignable e'.ty rt then pure () else
        .error "returned value is not assignable to the return type"
      pure (.ret (some e'), Γ)
  | .call f args dest => do
      let (kr, params) ← match lookupSig sigs f with
        | some s => pure s
        | none => .error s!"call to undefined function {f}"
      let args' ← inferArgsWith L Γ args params
      match dest with
      | none => pure (.call f args' none, Γ)
      | some x =>
          match lookupLocal Γ x with
          | none => .error s!"call destination {x} is not declared"
          | some t =>
              if assignable kr t then pure () else
                .error s!"call result is not assignable to {x}"
              pure (.call f args' (some (x, t)), Γ)
  | .externCall name args dest => do
      let (ps, ret) ← match resolveTypedCall R name with
        | .ok sig => pure sig
        | .error e => .error e.message
      let declared := ps.length - (if isVariadic ps then 1 else 0)
      if args.length < declared || (!isVariadic ps && declared < args.length) then
        .error (ResolveError.argCountMismatch name declared args.length).message
      else pure ()
      let args' ← inferLibArgsDiagWith L Γ name 0 args ps
      match dest with
      | none => pure (.externCall name args' none, Γ)
      | some x =>
          match lookupLocal Γ x with
          | none => .error s!"library call {name}: call destination {x} is not declared"
          | some t =>
              if assignable ret t then pure () else
                .error (ResolveError.resultMismatch name ret t).message
              pure (.externCall name args' (some (x, t)), Γ)

/-- Annotate one function under a layout registry and extern contract
registry. -/
def inferFuncWithExtern (L : LayoutRegistry) (R : ExternRegistry)
    (sigs : List FuncSig) (f : UFunc) : Except String SFunc := do
  let (body', _) ← inferStmtWithExtern L R f.ret sigs f.params f.body
  pure { name := f.name, ret := f.ret, params := f.params, body := body' }

/-- Annotate a whole program under a layout registry and extern contract
registry. -/
def inferProgramWithExtern (L : LayoutRegistry) (R : ExternRegistry)
    (fs : List UFunc) : Except String Program := do
  let sigs := sigsOf fs
  let fs' ← fs.mapM (inferFuncWithExtern L R sigs)
  pure { funcs := fs' }

/-! ## Inference laws -/

private theorem usualArith_integral {a b t : STy}
    (h : STy.usualArith a b = some t) : t.isIntegral = true := by
  cases a <;> cases b <;>
    simp [STy.usualArith, STy.promote, STy.isIntegral, STy.isSigned, STy.rank] at h <;>
    rw [← h] <;> simp [STy.isIntegral]

private theorem usualConversion_pointer {a b tc : STy}
    (h : STy.usualConversion a b = some tc) (hp : tc.isPointer = true) :
    a = b ∧ a.isPointer = true := by
  unfold STy.usualConversion at h
  split at h
  · rename_i hi
    have hint : tc.isIntegral = true := usualArith_integral h
    cases tc <;> simp [STy.isIntegral, STy.isPointer] at hint hp
  · split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact hcond
    · simp at h

private theorem inferFieldAddrWith_ok {L : LayoutRegistry} {base' : SExpr} {fname : String}
    {off : Nat} {ft : STy}
    (h : inferFieldAddrWith L base' fname = .ok (off, ft)) :
    ∃ (sname : String) (size align : Nat) (fields : List Field),
      base'.ty = .ptr (.struct sname size align) ∧
        L sname = some (size, align, fields) ∧
        layoutOK size align fields = true ∧
        fieldOf? fields fname = some (off, ft) := by
  unfold inferFieldAddrWith at h
  split at h
  · rename_i xt sname size align heq
    cases hs : L sname with
    | none => simp [hs] at h
    | some info =>
        obtain ⟨rsize, ralign, fields⟩ := info
        cases hl : layoutError? sname rsize ralign fields with
        | some msg => simp [hs, hl] at h
        | none =>
            simp only [hs, hl] at h
            split at h
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨hrs, hra⟩ := hcond
              cases hfo : fieldOf? fields fname with
              | none => simp [hfo] at h
              | some entry =>
                  obtain ⟨off', ft'⟩ := entry
                  simp only [hfo, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨ho, ht⟩ := h
                  cases ho
                  cases ht
                  refine ⟨sname, rsize, ralign, fields, ?_, hs, ?_, hfo⟩
                  · rw [heq, ← hrs, ← hra]
                  · exact (layoutError?_none_iff sname rsize ralign fields).1 hl
            · simp at h
  · simp at h

theorem inferExprWith_addrOfField_lowers {L : LayoutRegistry} {Γ : EnvT}
    {base : UExpr} {fname : String} {base' : SExpr} {sname : String}
    {size align off : Nat} {fields : List Field} {ft : STy}
    (hb : inferExprWith L Γ base = .ok base')
    (hty : base'.ty = .ptr (.struct sname size align))
    (hs : L sname = some (size, align, fields))
    (hl : layoutOK size align fields = true)
    (hf : fieldOf? fields fname = some (off, ft)) :
    inferExprWith L Γ (.addrOfField base fname) =
      .ok (.addrOfField base' fname off (.ptr ft)) := by
  have hle : layoutError? sname size align fields = none :=
    (layoutError?_none_iff sname size align fields).2 hl
  simp [inferExprWith, inferFieldAddrWith, hb, hty, hs, hle, hf,
    Bind.bind, Except.bind, Except.pure, Pure.pure]

theorem inferLValueWith_field_lowers {L : LayoutRegistry} {Γ : EnvT}
    {base : UExpr} {fname : String} {base' : SExpr} {sname : String}
    {size align off : Nat} {fields : List Field} {ft : STy}
    (hb : inferExprWith L Γ base = .ok base')
    (hty : base'.ty = .ptr (.struct sname size align))
    (hs : L sname = some (size, align, fields))
    (hl : layoutOK size align fields = true)
    (hf : fieldOf? fields fname = some (off, ft)) :
    inferLValueWith L Γ (.field base fname) =
      .ok (.index (.addrOfField base' fname off (.ptr ft)) (.num 0 .int) ft) := by
  have hle : layoutError? sname size align fields = none :=
    (layoutError?_none_iff sname size align fields).2 hl
  simp [inferLValueWith, inferFieldAddrWith, hb, hty, hs, hle, hf,
    Bind.bind, Except.bind, Except.pure, Pure.pure]

private theorem checkExprWith_cast_null {L : LayoutRegistry} {Γ : EnvT}
    {a : SExpr} {t : STy}
    (ha : checkExprWith L Γ a = true) (h : isNullConst a = true)
    (hp : t.isPointer = true) :
    checkExprWith L Γ (.cast a t) = true := by
  simp [checkExprWith, castableExprBool, ha, h, hp]

private theorem condLeft_checks {L : LayoutRegistry} {Γ : EnvT}
    {a b : SExpr} (ha : checkExprWith L Γ a = true) :
    checkExprWith L Γ (condLeft a b) = true := by
  unfold condLeft
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact checkExprWith_cast_null ha h.1 h.2
  · exact ha

private theorem condRight_checks {L : LayoutRegistry} {Γ : EnvT}
    {a b : SExpr} (hb : checkExprWith L Γ b = true) :
    checkExprWith L Γ (condRight a b) = true := by
  unfold condRight
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact checkExprWith_cast_null hb h.1 h.2
  · exact hb

private theorem condExprOf_checks {L : LayoutRegistry} {Γ : EnvT}
    {c' a b e : SExpr}
    (hc : checkExprWith L Γ c' = true) (hsc : c'.ty.isScalar = true)
    (ha : checkExprWith L Γ a = true) (hb : checkExprWith L Γ b = true)
    (h : condExprOf c' a b = .ok e) :
    checkExprWith L Γ e = true := by
  have ha' : checkExprWith L Γ (condLeft a b) = true := condLeft_checks ha
  have hb' : checkExprWith L Γ (condRight (condLeft a b) b) = true :=
    condRight_checks hb
  unfold condExprOf at h
  dsimp only at h
  cases ht : STy.usualConversion (condLeft a b).ty (condRight (condLeft a b) b).ty with
  | none => simp [ht] at h
  | some t =>
      simp only [ht, Except.ok.injEq] at h
      cases h
      simp [checkExprWith, hc, hsc, ha', hb', ht]

private theorem checkExprWith_unNot {L : LayoutRegistry} {Γ : EnvT}
    {a : SExpr}
    (ha : checkExprWith L Γ a = true) (hs : a.ty.isScalar = true) :
    checkExprWith L Γ (.un .not a .int) = true := by
  simp [checkExprWith, ha, hs]

private theorem checkExprWith_nullCmp {L : LayoutRegistry} {Γ : EnvT}
    {op : SCmpOp} {p : SExpr}
    (hp : checkExprWith L Γ p = true) (hs : p.ty.isScalar = true)
    (hr : op.isRelational = false) :
    checkExprWith L Γ (nullCmpExpr op p) = true := by
  cases op with
  | eq =>
      simp [SCmpOp.isRelational] at hr
      exact checkExprWith_unNot hp hs
  | ne =>
      simp [SCmpOp.isRelational] at hr
      exact checkExprWith_unNot (checkExprWith_unNot hp hs) (by rfl)
  | lt | le | gt | ge => simp [SCmpOp.isRelational] at hr

theorem inferExprWith_checks (L : LayoutRegistry) (Γ : EnvT) :
    ∀ (u : UExpr) (e : SExpr), inferExprWith L Γ u = .ok e → checkExprWith L Γ e = true := by
  intro u
  induction u with
  | num n =>
      intro e h
      unfold inferExprWith at h
      cases ht : STy.numTy n with
      | none => simp [ht] at h
      | some t =>
          simp [ht] at h
          cases h
          simp [checkExprWith, ht]
  | hexNum n =>
      intro e h
      unfold inferExprWith at h
      cases ht : STy.hexNumTy n with
      | none => simp [ht] at h
      | some t =>
          simp [ht] at h
          cases h
          simp [checkExprWith, ht]
  | var x =>
      intro e h
      unfold inferExprWith at h
      cases hl : lookupLocal Γ x with
      | none => simp [hl] at h
      | some t =>
          simp [hl] at h
          cases h
          simp [checkExprWith, hl]
  | index a i iha ihi =>
      intro e h
      unfold inferExprWith at h
      cases ha : inferExprWith L Γ a with
      | error msg => simp [ha, Bind.bind, Except.bind] at h
      | ok a' =>
          cases hi : inferExprWith L Γ i with
          | error msg => simp [ha, hi, Bind.bind, Except.bind] at h
          | ok i' =>
              simp only [ha, hi, Bind.bind, Except.bind] at h
              cases hie : indexElemTy a'.ty with
              | none => simp [hie] at h
              | some τ =>
                  simp [hie] at h
                  by_cases hk : i'.ty.isIntegral = true
                  · simp [hk] at h
                    cases h
                    have hca := iha a' ha
                    have hci := ihi i' hi
                    simp [checkExprWith, hca, hci, hie, hk]
                  · simp [hk] at h
  | un op a iha =>
      intro e h
      unfold inferExprWith at h
      cases ha : inferExprWith L Γ a with
      | error msg => simp [ha, Bind.bind, Except.bind] at h
      | ok a' =>
          simp only [ha, Bind.bind, Except.bind] at h
          cases op with
          | not =>
              by_cases hs : a'.ty.isScalar = true
              · simp [hs] at h
                cases h
                have hca := iha a' ha
                simp [checkExprWith, hca, hs]
              · simp [hs] at h
          | neg =>
              by_cases hi : a'.ty.isIntegral = true
              · simp [hi] at h
                cases h
                have hca := iha a' ha
                simp [checkExprWith, promotionB, hca, hi]
              · simp [hi] at h
  | arith op a b iha ihb =>
      intro e h
      unfold inferExprWith at h
      cases ha : inferExprWith L Γ a with
      | error msg => simp [ha, Bind.bind, Except.bind] at h
      | ok a' =>
          cases hb : inferExprWith L Γ b with
          | error msg => simp [ha, hb, Bind.bind, Except.bind] at h
          | ok b' =>
              simp only [ha, hb, Bind.bind, Except.bind] at h
              cases ht : STy.usualArith a'.ty b'.ty with
              | none => simp [ht] at h
              | some t =>
                  simp [ht] at h
                  cases h
                  have hca := iha a' ha
                  have hcb := ihb b' hb
                  simp [checkExprWith, hca, hcb, ht]
  | cmp op a b iha ihb =>
      intro e h
      unfold inferExprWith at h
      cases ha : inferExprWith L Γ a with
      | error msg => simp [ha, Bind.bind, Except.bind] at h
      | ok a' =>
          cases hb : inferExprWith L Γ b with
          | error msg => simp [ha, hb, Bind.bind, Except.bind] at h
          | ok b' =>
              simp only [ha, hb, Bind.bind, Except.bind] at h
              cases hc : STy.usualConversion a'.ty b'.ty with
              | none =>
                  simp only [hc] at h
                  by_cases hrel : op.isRelational = true
                  · simp [hrel] at h
                  · have hrel' : op.isRelational = false := by
                      cases hop : op.isRelational <;> simp_all
                    rw [ite_eq_right hrel] at h
                    by_cases hA : (a'.ty.isPointer && isNullConst b') = true
                    · have hA' := hA
                      simp only [Bool.and_eq_true] at hA'
                      rw [ite_eq_left hA] at h
                      cases h
                      have hca := iha a' ha
                      have hscalar : a'.ty.isScalar = true := by
                        simp [STy.isScalar, hA'.1]
                      exact checkExprWith_nullCmp hca hscalar hrel'
                    · rw [ite_eq_right hA] at h
                      by_cases hB : (b'.ty.isPointer && isNullConst a') = true
                      · have hB' := hB
                        simp only [Bool.and_eq_true] at hB'
                        rw [ite_eq_left hB] at h
                        cases h
                        have hcb := ihb b' hb
                        have hscalar : b'.ty.isScalar = true := by
                          simp [STy.isScalar, hB'.1]
                        exact checkExprWith_nullCmp hcb hscalar hrel'
                      · rw [ite_eq_right hB] at h
                        simp at h
              | some tc =>
                  simp only [hc] at h
                  by_cases hp : (tc.isPointer && op.isRelational) = true
                  · simp [hp] at h
                    cases h
                    have hca := iha a' ha
                    have hcb := ihb b' hb
                    simp only [Bool.and_eq_true] at hp
                    obtain ⟨hpis, hprel⟩ := hp
                    obtain ⟨heq, hpi⟩ := usualConversion_pointer hc hpis
                    have hpi' : b'.ty.isPointer = true := by
                      rw [← heq]
                      exact hpi
                    simp [checkExprWith, hca, hcb, heq, hpi', hprel]
                  · simp [hp] at h
                    cases h
                    have hca := iha a' ha
                    have hcb := ihb b' hb
                    simp [checkExprWith, hca, hcb, hc]
  | land a b iha ihb =>
      intro e h
      unfold inferExprWith at h
      cases ha : inferExprWith L Γ a with
      | error msg => simp [ha, Bind.bind, Except.bind] at h
      | ok a' =>
          cases hb : inferExprWith L Γ b with
          | error msg => simp [ha, hb, Bind.bind, Except.bind] at h
          | ok b' =>
              simp only [ha, hb, Bind.bind, Except.bind] at h
              by_cases hsc : (a'.ty.isScalar && b'.ty.isScalar) = true
              · simp [hsc] at h
                cases h
                have hca := iha a' ha
                have hcb := ihb b' hb
                simp [checkExprWith, hca, hcb, hsc]
              · simp [hsc] at h
  | lor a b iha ihb =>
      intro e h
      unfold inferExprWith at h
      cases ha : inferExprWith L Γ a with
      | error msg => simp [ha, Bind.bind, Except.bind] at h
      | ok a' =>
          cases hb : inferExprWith L Γ b with
          | error msg => simp [ha, hb, Bind.bind, Except.bind] at h
          | ok b' =>
              simp only [ha, hb, Bind.bind, Except.bind] at h
              by_cases hsc : (a'.ty.isScalar && b'.ty.isScalar) = true
              · simp [hsc] at h
                cases h
                have hca := iha a' ha
                have hcb := ihb b' hb
                simp [checkExprWith, hca, hcb, hsc]
              · simp [hsc] at h
  | cond c a b ihc iha ihb =>
      intro e h
      unfold inferExprWith at h
      cases hc' : inferExprWith L Γ c with
      | error msg => simp [hc', Bind.bind, Except.bind] at h
      | ok c' =>
          simp only [hc', Bind.bind, Except.bind] at h
          cases hcs : c'.ty.isScalar with
          | false => simp [hcs] at h
          | true =>
              simp [hcs] at h
              cases ha : inferExprWith L Γ a with
              | error msg => simp [ha] at h
              | ok a' =>
                  cases hb : inferExprWith L Γ b with
                  | error msg => simp [ha, hb] at h
                  | ok b' =>
                      simp [ha, hb] at h
                      have hcond : condExprOf c' a' b' = .ok e := by
                        simpa [Bind.bind, Except.bind] using h
                      exact condExprOf_checks (ihc c' hc') hcs (iha a' ha) (ihb b' hb) hcond
  | shift op a b iha ihb =>
      intro e h
      unfold inferExprWith at h
      cases ha : inferExprWith L Γ a with
      | error msg => simp [ha, Bind.bind, Except.bind] at h
      | ok a' =>
          cases hb : inferExprWith L Γ b with
          | error msg => simp [ha, hb, Bind.bind, Except.bind] at h
          | ok b' =>
              simp only [ha, hb, Bind.bind, Except.bind] at h
              by_cases hsh : (a'.ty.isIntegral && b'.ty.isIntegral) = true
              · simp [hsh] at h
                cases h
                simp only [Bool.and_eq_true] at hsh
                obtain ⟨hia, hib⟩ := hsh
                have hca := iha a' ha
                have hcb := ihb b' hb
                simp [checkExprWith, promotionB, hca, hcb, hia, hib]
              · simp [hsh] at h
  | cast a t iha =>
      intro e h
      unfold inferExprWith at h
      cases ha : inferExprWith L Γ a with
      | error msg => simp [ha, Bind.bind, Except.bind] at h
      | ok a' =>
          simp only [ha, Bind.bind, Except.bind] at h
          by_cases hc : castableExprBool a' t = true
          · simp [hc] at h
            cases h
            have hca := iha a' ha
            simp [checkExprWith, hca, hc]
          · simp [hc] at h
  | addrOfIndex a i iha ihi =>
      intro e h
      unfold inferExprWith at h
      cases ha : inferExprWith L Γ a with
      | error msg => simp [ha, Bind.bind, Except.bind] at h
      | ok a' =>
          cases hi : inferExprWith L Γ i with
          | error msg => simp [ha, hi, Bind.bind, Except.bind] at h
          | ok i' =>
              simp only [ha, hi, Bind.bind, Except.bind] at h
              cases hie : indexElemTy a'.ty with
              | none => simp [hie] at h
              | some τ =>
                  simp [hie] at h
                  by_cases hk : i'.ty.isIntegral = true
                  · simp [hk] at h
                    cases h
                    have hca := iha a' ha
                    have hci := ihi i' hi
                    simp [checkExprWith, hca, hci, hie, hk]
                  · simp [hk] at h
  | sizeofType t =>
      intro e h
      unfold inferExprWith at h
      by_cases hv : t = .void
      · simp [hv] at h
      · simp [hv] at h
        cases h
        simp [checkExprWith, hv]
  | sizeofExpr e' ihe =>
      intro e h
      unfold inferExprWith at h
      cases he : inferExprWith L Γ e' with
      | error msg => simp [he, Bind.bind, Except.bind] at h
      | ok e'' =>
          simp only [he, Bind.bind, Except.bind] at h
          by_cases hv : e''.ty = .void
          · simp [hv] at h
          · simp [hv] at h
            cases h
            have hce := ihe e'' he
            simp [checkExprWith, hce, hv]
  | alignofType t =>
      intro e h
      unfold inferExprWith at h
      by_cases hv : t = .void
      · simp [hv] at h
      · simp [hv] at h
        cases h
        simp [checkExprWith, hv]
  | offsetofField base fname off =>
      intro e h
      unfold inferExprWith at h
      cases hb : base with
      | struct sname size align =>
          simp only [hb] at h
          cases hs : L sname with
          | none => simp [hs] at h
          | some info =>
              obtain ⟨rsize, ralign, fields⟩ := info
              cases hl : layoutError? sname rsize ralign fields with
              | some msg => simp [hs, hl] at h
              | none =>
                  simp only [hs, hl] at h
                  by_cases hsz : (size = rsize && align = ralign) = true
                  · simp [hsz] at h
                    cases hfo : fieldOf? fields fname with
                    | none => simp [hfo] at h
                    | some entry =>
                        obtain ⟨roff, t'⟩ := entry
                        simp only [hfo] at h
                        by_cases hoff : roff = off
                        · simp [hoff] at h
                          cases h
                          have hle : layoutOK rsize ralign fields = true :=
                            (layoutError?_none_iff sname rsize ralign fields).1 hl
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
                          obtain ⟨hsz1, hsz2⟩ := hsz
                          simp [checkExprWith, offsetofCheckWith, hs, hsz1, hsz2, hle, hfo, hoff]
                        · simp [hoff] at h
                  · simp [hsz] at h
      | _ => simp [hb] at h
  | postIncDeref x =>
      intro e h
      unfold inferExprWith at h
      simp at h
  | fieldLoad base fname iha =>
      intro e h
      unfold inferExprWith at h
      cases hb : inferExprWith L Γ base with
      | error msg => simp [hb, Bind.bind, Except.bind] at h
      | ok base' =>
          simp only [hb, Bind.bind, Except.bind] at h
          cases hty : base'.ty with
          | ptr inner =>
              simp only [hty] at h
              cases hinner : inner with
              | struct sname size align =>
                  simp only [hinner] at h
                  cases hs : L sname with
                  | none => simp [hs] at h
                  | some info =>
                      obtain ⟨rsize, ralign, fields⟩ := info
                      cases hl : layoutError? sname rsize ralign fields with
                      | some msg => simp [hs, hl] at h
                      | none =>
                          simp only [hs, hl] at h
                          by_cases hsz : (rsize = size && ralign = align) = true
                          · simp [hsz] at h
                            cases hfo : fieldOf? fields fname with
                            | none => simp [hfo] at h
                            | some entry =>
                                obtain ⟨off, t⟩ := entry
                                simp [hfo] at h
                                cases h
                                have hle : layoutOK rsize ralign fields = true :=
                                  (layoutError?_none_iff sname rsize ralign fields).1 hl
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
                                obtain ⟨hsz1, hsz2⟩ := hsz
                                have hle' : layoutOK size align fields = true := by
                                  rw [← hsz1, ← hsz2]
                                  exact hle
                                have hca := iha base' hb
                                simp [checkExprWith, fieldCheckWith, hca, hty, hinner, hs,
                                  hsz1, hsz2, hle', hfo]
                          · simp [hsz] at h
              | _ => simp [hinner] at h
          | _ => simp [hty] at h
  | addrOfField base fname iha =>
      intro e h
      unfold inferExprWith at h
      cases hb : inferExprWith L Γ base with
      | error msg =>
          simp [hb, Bind.bind, Except.bind] at h
      | ok base' =>
          simp only [hb, Bind.bind, Except.bind] at h
          cases hfa : inferFieldAddrWith L base' fname with
          | error msg =>
              simp [hfa] at h
          | ok entry =>
              obtain ⟨off, ft⟩ := entry
              simp [hfa, Except.pure, Pure.pure] at h
              cases h
              obtain ⟨sname, size, align, fields, hty, hs, hl, hfo⟩ :=
                inferFieldAddrWith_ok hfa
              have hca := iha base' hb
              have hcheck : addrFieldCheckWith L base'.ty fname off (.ptr ft) = true := by
                simp [addrFieldCheckWith, hty, hs, hl, hfo]
              simp [checkExprWith, hca, hcheck]

theorem inferLValueWith_checks (L : LayoutRegistry) (Γ : EnvT) :
    ∀ (lv : ULValue) (s : SLValue), inferLValueWith L Γ lv = .ok s → checkLValueWith L Γ s = true := by
  intro lv
  induction lv with
  | var x =>
      intro s h
      unfold inferLValueWith at h
      cases hl : lookupLocal Γ x with
      | none => simp [hl] at h
      | some t =>
          simp only [hl] at h
          cases ht : t.isArray with
          | true => simp [ht] at h
          | false =>
              simp [ht] at h
              cases h
              simp [checkLValueWith, hl, ht]
  | index a i =>
      intro s h
      unfold inferLValueWith at h
      cases ha : inferExprWith L Γ a with
      | error msg => simp [ha, Bind.bind, Except.bind] at h
      | ok a' =>
          cases hi : inferExprWith L Γ i with
          | error msg => simp [ha, hi, Bind.bind, Except.bind] at h
          | ok i' =>
              simp only [ha, hi, Bind.bind, Except.bind] at h
              cases hie : indexElemTy a'.ty with
              | none => simp [hie] at h
              | some τ =>
                  simp [hie] at h
                  by_cases hk : i'.ty.isIntegral = true
                  · simp [hk] at h
                    cases h
                    have hca := inferExprWith_checks L Γ a a' ha
                    have hci := inferExprWith_checks L Γ i i' hi
                    simp [checkLValueWith, hca, hci, hie, hk]
                  · simp [hk] at h
  | field base fname =>
      intro s h
      unfold inferLValueWith at h
      cases hb : inferExprWith L Γ base with
      | error msg => simp [hb, Bind.bind, Except.bind] at h
      | ok base' =>
          simp only [hb, Bind.bind, Except.bind] at h
          cases hfa : inferFieldAddrWith L base' fname with
          | error msg => simp [hfa] at h
          | ok entry =>
              obtain ⟨off, ft⟩ := entry
              simp [hfa, Except.pure, Pure.pure] at h
              cases h
              obtain ⟨sname, size, align, fields, hty, hs, hl, hfo⟩ :=
                inferFieldAddrWith_ok hfa
              have h1 : inferExprWith L Γ (.addrOfField base fname) =
                  .ok (.addrOfField base' fname off (.ptr ft)) :=
                inferExprWith_addrOfField_lowers hb hty hs hl hfo
              have hcheckAddr :=
                inferExprWith_checks L Γ (.addrOfField base fname)
                  (.addrOfField base' fname off (.ptr ft)) h1
              have hcheckNum : checkExprWith L Γ (.num 0 .int) = true := by
                simp [checkExprWith, STy.numTy]
              simp [checkLValueWith, hcheckAddr, hcheckNum, SExpr.ty, indexElemTy,
                STy.isIntegral]

theorem inferExprWith_sound (L : LayoutRegistry) (Γ : EnvT) :
    ∀ (u : UExpr) (e : SExpr), inferExprWith L Γ u = .ok e → ExprTypingWith L Γ e e.ty := by
  intro u e h
  exact checkExprWith_sound L Γ e (inferExprWith_checks L Γ u e h)

theorem inferLValueWith_sound (L : LayoutRegistry) (Γ : EnvT) :
    ∀ (lv : ULValue) (s : SLValue), inferLValueWith L Γ lv = .ok s → LValueTypingWith L Γ s s.ty := by
  intro lv s h
  exact checkLValueWith_sound L Γ s (inferLValueWith_checks L Γ lv s h)

/-! ## Constant evaluation -/

/-- Evaluate the constant fragment of an expression: literals, unary `!`/`-`,
`arith`, `shift`, `cmp`, `land`/`lor` with short-circuiting, an integral
`cast`, and the four size/offset forms, each through the same `Val` operation
`evalExpr` uses at the annotated types. `none` is an expression outside the
fragment and any operation the runtime would fault. It is the decision
procedure a static assertion uses before the checker: `constEval e = some v`
together with `v ≠ 0` is a true assertion. -/
def constEval : SExpr → Option Int
  | .num n _ => some (n : Int)
  | .hexNum n _ => some (n : Int)
  | .un op a t =>
      match constEval a with
      | none => none
      | some av =>
          match op with
          | .not => some (if av = 0 then 1 else 0)
          | .neg =>
              match Val.cast a.ty.target t.target (.int av) with
              | .ok (.int v) =>
                  match Val.unary t.target .neg (.int v) with
                  | .ok (.int r) => some r
                  | _ => none
              | _ => none
  | .arith op a b t =>
      match constEval a, constEval b with
      | some av, some bv =>
          match Val.cast a.ty.target t.target (.int av),
                Val.cast b.ty.target t.target (.int bv) with
          | .ok (.int av'), .ok (.int bv') =>
              match Val.arith t.target (arithOpToVal op) (.int av') (.int bv') with
              | .ok (.int r) => some r
              | _ => none
          | _, _ => none
      | _, _ => none
  | .cmp op a b =>
      match STy.usualConversion a.ty b.ty with
      | none => none
      | some tc =>
          match constEval a, constEval b with
          | some av, some bv =>
              match Val.cast a.ty.target tc.target (.int av),
                    Val.cast b.ty.target tc.target (.int bv) with
              | .ok (.int av'), .ok (.int bv') =>
                  match Val.compare tc.target (cmpOpToVal op) (.int av') (.int bv') with
                  | .ok (.int r) => some r
                  | _ => none
              | _, _ => none
          | _, _ => none
  | .land a b =>
      match constEval a with
      | none => none
      | some av =>
          if av = 0 then some 0
          else
            match constEval b with
            | some bv => some (if bv = 0 then 0 else 1)
            | none => none
  | .lor a b =>
      match constEval a with
      | none => none
      | some av =>
          if av ≠ 0 then some 1
          else
            match constEval b with
            | some bv => some (if bv = 0 then 0 else 1)
            | none => none
  | .shift op a b t =>
      match constEval a, constEval b with
      | some av, some bv =>
          match Val.cast a.ty.target t.target (.int av),
                Val.cast b.ty.target b.ty.promote.target (.int bv) with
          | .ok (.int av'), .ok (.int bv') =>
              match Val.arith t.target (shiftOpToVal op) (.int av') (.int bv') with
              | .ok (.int r) => some r
              | _ => none
          | _, _ => none
      | _, _ => none
  | .cast a t =>
      match constEval a with
      | none => none
      | some av =>
          match Val.cast a.ty.target t.target (.int av) with
          | .ok (.int r) => some r
          | _ => none
  | .sizeofType t => some (STy.sizeOf t : Int)
  | .sizeofExpr e => some (STy.sizeOf e.ty : Int)
  | .alignofType t => some (STy.alignOf t : Int)
  | .offsetofField _ _ off => some (off : Int)
  | _ => none

/-- A constant expression is nonzero: the static-assert condition predicate. -/
def constTrue (e : SExpr) : Bool :=
  match constEval e with
  | some v => decide (v ≠ 0)
  | none => false

/-! ## Axiom census -/

#print axioms assignable_sound
#print axioms castable_sound
#print axioms castableExpr_sound
#print axioms promotionB_sound
#print axioms libAssignable_sound
#print axioms fieldCheck_sound
#print axioms addrFieldCheck_sound
#print axioms decayCheck_sound
#print axioms offsetofCheck_sound
#print axioms checkExpr_sound
#print axioms checkLValue_sound
#print axioms checkArgs_sound
#print axioms checkLibArgs_sound
#print axioms initTypingB_sound
#print axioms checkStmt_sound
#print axioms checkProgram_sound
#print axioms layoutError?_none_iff
#print axioms fieldCheckWith_sound
#print axioms addrFieldCheckWith_sound
#print axioms decayCheckWith_sound
#print axioms offsetofCheckWith_sound
#print axioms checkExprWith_sound
#print axioms checkLValueWith_sound
#print axioms checkArgsWith_sound
#print axioms checkVarArgsWith_sound
#print axioms checkLibArgsWith_sound
#print axioms initTypingBWith_sound
#print axioms checkStmtWith_sound
#print axioms checkProgramWith_sound
#print axioms inferExprWith_addrOfField_lowers
#print axioms inferLValueWith_field_lowers
#print axioms inferExprWith_checks
#print axioms inferLValueWith_checks
#print axioms inferExprWith_sound
#print axioms inferLValueWith_sound

end Sealean.C.Source
