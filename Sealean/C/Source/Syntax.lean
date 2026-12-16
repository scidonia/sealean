/-
The independent C source syntax of the admitted subset, with the declared C
type of every expression and lvalue.

This is the source language of the admitted translation units, not the core
statement form: a local carries the type it was declared with, a comparison is
an `int`-valued expression, and a call is a statement that names its callee, so
"no summary step is reached" is a syntactic property of the relation over this
syntax.

Nothing here reads the front end or the elaborated model; the only shared
vocabulary is the value, memory, type and fault layer (`Sealean.Val`,
`Sealean.Mem`, `Sealean.Ty`, `Sealean.Fault`).

The admitted subset is what the translation units use: `void`, `uint8_t`,
`uint32_t`, `uint64_t`, `int`, `long` and one pointer level, plus the aggregate
types (`struct` at the size and alignment its declaration recorded, and
fixed-length arrays); decimal and hexadecimal literals, the hexadecimal form
taking C's unsuffixed constant order (`int`, `unsigned int`, `long`,
`unsigned long`), and character constants as their integer value; variables;
indexing; casts between integral types or between object pointers; address-of
an indexed lvalue; struct field loads (`fieldLoad`), struct field addresses
(`addrOfField`) and array-field decay (`decay`); `sizeof` of a type or an
expression, `_Alignof` of a type and `offsetof` of a registry field
(`sizeofType`, `sizeofExpr`, `alignofType`, `offsetofField`); calls as
statements, and library calls as the `externCall` statement over the front-end
signature table (`memcpy` at this slice), with `memcmp` and
`__builtin_bswap32` as pure expression nodes; `+ - * / %`; `& | ^`; `<< >>`;
`== != < <= > >=`, with relational ordering admitted on two identical pointer
types; `&&`, `||`; the conditional expression; unary `!` and `-`;
declarations with or without an initializer, a local array declaration with an
optional braced initializer (`declArray`), and the block form (`block`) that
scopes a compound statement's direct declarations; assignment and the `+=`
compound assignment; `if`/`else if`/`else`, `while`, `do`/`while`, `for` as the
exact lowering `forLoop`, compound statements, and `return` with or without a
value. A declaration is admitted as a direct child of a compound statement or
as a `for` initializer; a static assertion is decided at translation time and
emits no statement. A post-increment pointer dereference is an untyped reader
form only: it is lowered to a load and a pointer store before typing, and never
reaches the typed syntax.

The subset's boundary is the adapter's, not a widening of this syntax:
`break`, `continue`, `switch` and `goto`; string expressions and string
storage; designators and nested or non-integral initializer lists; array
parameters; struct definitions, anonymous structs and unknown tags; file-scope
objects; general member access; and pointer depth beyond one are refused
before a term is built (`docs/planning/c-coverage.md` §4). The preprocessor is
the parser's: this layer consumes preprocessed text.

Bodies and compound statements are right-nested `seq` chains, with `skip` for
the empty statement, which is the shape the core statement form (`Sealean.Stmt`)
uses. Every walk over this syntax is therefore structural, so the kernel can
reduce the checker and the evaluator over a concrete program.

The target is LP64, stated by `STy.target`: `uint8_t` is `Ty.u8` (one byte),
`uint64_t` is `Ty.u64` (eight bytes), `int` is `Ty.i32`, `long` is `Ty.i64`, and
a pointer is `Ty.ptr` of the pointed-to type. That is the data model the
semantics below is stated over; it is not a claim about a machine.
-/

import Sealean.Core.Basic
import Sealean.Core.Ty
import Sealean.Core.Val

namespace Sealean.C.Source

/-- The C types of the admitted source subset: the exact-width integer types,
`int`, `long`, `void`, one pointer level, and the aggregate types a struct
field or a fixed-length array needs. `struct` carries the size and alignment
the front end computed; the field table is the front-end layout registry
`Sealean.C.Source.structInfo`, keyed by the struct's name, so the inductive
stays a plain algebraic type with decidable equality. -/
inductive STy where
  | void
  | u8
  | u32
  | u64
  | int
  | long
  | ptr (t : STy)
  /-- A fixed-length array of `n` objects of type `t`. -/
  | array (t : STy) (n : Nat)
  /-- A named struct with its size and alignment. -/
  | struct (name : String) (size : Nat) (align : Nat)
deriving Repr, DecidableEq, BEq, Inhabited

namespace STy

/-- The core type a source type denotes at the LP64 target. -/
def target : STy → Ty
  | .void => .void
  | .u8 => .u8
  | .u32 => .u32
  | .u64 => .u64
  | .int => .i32
  | .long => .i64
  | .ptr t => .ptr t.target
  | .array t n => .array t.target n
  | .struct name size align => .struct name size align

/-- The size in bytes the target's layout gives the type. An array's size is
its element's size times its length, a struct's is the size its declaration
recorded. -/
def sizeOf (t : STy) : Nat := Ty.sizeOf t.target

/-- The alignment in bytes the target's layout gives the type. An array has its
element's alignment, a struct the alignment its declaration recorded. -/
def alignOf (t : STy) : Nat := Ty.alignOf t.target

/-- Integer conversion rank: `u8` below `int`, `int` below `u64`/`long`, which
share the 64-bit rank. A pointer has the width of `long`; `void`, arrays and
structs are outside the integer ranks. -/
def rank : STy → Nat
  | .void => 0
  | .u8 => 8
  | .u32 => 32
  | .int => 32
  | .u64 => 64
  | .long => 64
  | .ptr _ => 64
  | .array _ _ => 0
  | .struct _ _ _ => 0

/-- Whether the type is signed. -/
def isSigned : STy → Bool
  | .int | .long => true
  | _ => false

/-- Integer type, signed or unsigned. -/
def isIntegral : STy → Bool
  | .u8 | .u32 | .u64 | .int | .long => true
  | _ => false

/-- Pointer type. -/
def isPointer : STy → Bool
  | .ptr _ => true
  | _ => false

/-- Array type. An array is an object type, not a scalar: it is never
assignable as an lvalue, though it takes part in array-to-pointer decay. -/
def isArray : STy → Bool
  | .array _ _ => true
  | _ => false

/-- Scalar type: an integer or a pointer, the types a condition may have. -/
def isScalar (t : STy) : Bool := t.isIntegral || t.isPointer

/-- The type of a decimal literal by value: `int` when the value fits `int`,
`long` when it fits `long`, and no type otherwise. A decimal constant without a
suffix takes the first of those two types that can represent it. -/
def numTy (n : Nat) : Option STy :=
  if n < 2 ^ 31 then some .int
  else if n < 2 ^ 63 then some .long
  else none

/-- The type of an unsuffixed hexadecimal literal by value, C11 6.4.4.1: the
first of `int`, `unsigned int`, `long`, `unsigned long` that can represent it.
The distinct `unsigned int` step is why `0xFF000000` is `u32` rather than
`long`; decimal literals keep `numTy`'s `int`/`long` order. -/
def hexNumTy (n : Nat) : Option STy :=
  if n < 2 ^ 31 then some .int
  else if n < 2 ^ 32 then some .u32
  else if n < 2 ^ 63 then some .long
  else if n < 2 ^ 64 then some .u64
  else none

/-- The integer promotion: a type of rank below `int` is promoted to `int`,
every other admitted type is already at `int`'s rank or above. -/
def promote (t : STy) : STy := if t.rank < 32 then .int else t

/-- The usual arithmetic conversions on two integral types: after promotion,
the same type wins, otherwise the unsigned operand wins when its rank is at
least the signed operand's (so `long` and `u64` convert to `u64`), and the
signed operand wins when its rank is strictly greater (it can represent every
value of the narrower unsigned type). Non-integral operands have no common
arithmetic type. -/
def usualArith (a b : STy) : Option STy :=
  if a.isIntegral && b.isIntegral then
    let a' := a.promote
    let b' := b.promote
    if a' = b' then some a'
    else if a'.isSigned = b'.isSigned then
      some (if a'.rank ≥ b'.rank then a' else b')
    else
      let u := if a'.isSigned then b' else a'
      let s := if a'.isSigned then a' else b'
      some (if u.rank ≥ s.rank then u else s)
  else none

/-- The type two operands of a comparison or of a conditional expression share:
the usual arithmetic conversions on integral operands, and the identical
pointer type on two pointers of the same type. Integer/pointer mixing has no
common type. -/
def usualConversion (a b : STy) : Option STy :=
  if a.isIntegral && b.isIntegral then usualArith a b
  else if a = b && a.isPointer then some a
  else none

end STy

/-- Unary operators of the admitted subset. -/
inductive SUnOp where
  | not
  | neg
deriving Repr, DecidableEq, BEq, Inhabited

/-- Arithmetic operators of the admitted subset. `band`, `bor` and `bxor` are
subject to the usual arithmetic conversions exactly as `add` is. -/
inductive SArithOp where
  | add
  | sub
  | mul
  | div
  | mod
  | band
  | bor
  | bxor
deriving Repr, DecidableEq, BEq, Inhabited

/-- Shift operators of the admitted subset. Shifts are a distinct node rather
than `SArithOp` members: their result is the promoted left operand, not the
usual arithmetic conversion of both operands. -/
inductive SShiftOp where
  | shl
  | shr
deriving Repr, DecidableEq, BEq, Inhabited

/-- Comparison operators of the admitted subset. -/
inductive SCmpOp where
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
deriving Repr, DecidableEq, BEq, Inhabited

namespace SCmpOp

/-- Whether the operator is an ordering (`<`, `<=`, `>`, `>=`) rather than an
equality test. Pointer operands are ordered only under an ordering operator. -/
def isRelational : SCmpOp → Bool
  | .lt | .le | .gt | .ge => true
  | .eq | .ne => false

end SCmpOp

/-- The core arithmetic operator of a source operator. -/
def arithOpToVal : SArithOp → Val.ArithOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .mod => .mod
  | .band => .band
  | .bor => .bor
  | .bxor => .bxor

/-- The core shift operator of a source shift operator. -/
def shiftOpToVal : SShiftOp → Val.ArithOp
  | .shl => .shl
  | .shr => .shr

/-- The core comparison operator of a source operator. -/
def cmpOpToVal : SCmpOp → Val.CmpOp
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge

/-- A typed source expression. Every node carries the C type of its result; the
typing judgment checks that annotation rather than recomputing the term, so an
expression is a term the kernel can reduce. -/
inductive SExpr where
  | num (n : Nat) (t : STy)
  /-- An unsuffixed hexadecimal literal, typed by `STy.hexNumTy`. -/
  | hexNum (n : Nat) (t : STy)
  | var (x : VarName) (t : STy)
  | index (a i : SExpr) (t : STy)
  | un (op : SUnOp) (a : SExpr) (t : STy)
  | arith (op : SArithOp) (a b : SExpr) (t : STy)
  | cmp (op : SCmpOp) (a b : SExpr)
  /-- A relational comparison of two identical pointer types: its value is the
  offset ordering inside one block. -/
  | ptrCmp (op : SCmpOp) (a b : SExpr)
  | land (a b : SExpr)
  | lor (a b : SExpr)
  | cond (c a b : SExpr) (t : STy)
  /-- A shift: `a << b` or `a >> b`. -/
  | shift (op : SShiftOp) (a b : SExpr) (t : STy)
  /-- An explicit cast. Integral-to-integral and object-pointer-to-object-
  pointer conversions are admitted; integer/pointer mixing is not. -/
  | cast (a : SExpr) (t : STy)
  /-- The address of an indexed lvalue, `&a[i]`, at the pointer type `t`. -/
  | addrOfIndex (a i : SExpr) (t : STy)
  /-- A field load: the value of the field `fname` of the struct `base` points
  to, read at byte offset `off` at type `t`. The offset and type are the ones
  the front-end layout registry records for the field. -/
  | fieldLoad (base : SExpr) (fname : String) (off : Nat) (t : STy)
  /-- The address of a field: `&base->fname`, at the pointer type `t`. It forms
  `base + off` and performs no load. -/
  | addrOfField (base : SExpr) (fname : String) (off : Nat) (t : STy)
  /-- The explicit array-to-pointer decay of a struct field: the address of the
  array field `fname` at `base + off`, at the pointer type `t` to the element
  type. -/
  | decay (base : SExpr) (fname : String) (off : Nat) (t : STy)
  /-- The library byte comparison `memcmp(a, b, n)`: `0` when the two byte
  ranges are equal, `1` otherwise. The C sign convention is not modelled. -/
  | memcmp (a b : SExpr) (n : Nat)
  /-- The compiler builtin `__builtin_bswap32` on a `uint32_t`: the byte-reversed
  word, as the pinned `BYTESWAP32` macro computes it. -/
  | bswap32 (a : SExpr)
  /-- The size in bytes of a type, `sizeof(t)`, as LP64 `size_t`. -/
  | sizeofType (t : STy)
  /-- The size in bytes of an expression's declared type, `sizeof e`. The
  operand is not evaluated; its annotation fixes the result. -/
  | sizeofExpr (e : SExpr)
  /-- The alignment in bytes of a type, `_Alignof(t)`. -/
  | alignofType (t : STy)
  /-- The byte offset of a registered field, `offsetof(struct, field)`. The
  base is the struct type itself and `off` the registry's offset. -/
  | offsetofField (base : STy) (fname : String) (off : Nat)
  /-- An undefined value at type `t`, which an uninitialised declaration
  binds. -/
  | undef (t : STy)
deriving Repr, DecidableEq

namespace SExpr

/-- The C type of an expression's result, read from its annotation. -/
def ty : SExpr → STy
  | .num _ t => t
  | .hexNum _ t => t
  | .var _ t => t
  | .index _ _ t => t
  | .un _ _ t => t
  | .arith _ _ _ t => t
  | .cmp _ _ _ => .int
  | .ptrCmp _ _ _ => .int
  | .land _ _ => .int
  | .lor _ _ => .int
  | .cond _ _ _ t => t
  | .shift _ _ _ t => t
  | .cast _ t => t
  | .addrOfIndex _ _ t => t
  | .fieldLoad _ _ _ t => t
  | .addrOfField _ _ _ t => t
  | .decay _ _ _ t => t
  | .memcmp _ _ _ => .int
  | .bswap32 _ => .u32
  | .sizeofType _ => .u64
  | .sizeofExpr _ => .u64
  | .alignofType _ => .u64
  | .offsetofField _ _ _ => .u64
  | .undef t => t

end SExpr

/-- A typed assignment target: a local name or an indexed array element, with
the type of the stored object. -/
inductive SLValue where
  | var (x : VarName) (t : STy)
  | index (a i : SExpr) (t : STy)
deriving Repr, DecidableEq

namespace SLValue

/-- The C type of the object an lvalue names. -/
def ty : SLValue → STy
  | .var _ t => t
  | .index _ _ t => t

/-- The expression that reads the object an lvalue names: a local's binding,
or an indexed element's load. The compound-assignment lowering needs it to
write `x = x + e`. -/
def toExpr : SLValue → SExpr
  | .var x t => .var x t
  | .index a i t => .index a i t

end SLValue

/-- A typed source statement. `call` is a statement, not an expression: the
translation unit calls a function only for its value (`x = f(...);`), and that
shape is this constructor with a destination. The destination carries the
declared type of the local it binds, which the execution needs in order to
apply the assignment conversion the typing judgment records. `loop` is a
`while` statement; `SStmt.doWhile` is the exact derived form of `do`/`while`.
`ite` always has both branches, with `skip` for a missing `else`, which is
exact because a declaration may not occur in a branch. `declCell` is the
promotion of an address-taken local to a heap cell: the declaration allocates
`STy.sizeOf t` bytes and binds the name to the cell's address, at type
`.ptr t`. `externCall` is a library call statement, naming a function of the
front end's `libSig` table rather than a source function of the program. -/
inductive SStmt where
  | skip
  | seq (a b : SStmt)
  | decl (x : VarName) (t : STy) (init : SExpr)
  /-- An addressable local: allocate a cell of type `t` and bind `x` to its
  address. -/
  | declCell (x : VarName) (t : STy)
  /-- A local array declaration: allocate `n` objects of element type `t` and
  bind `x` at the array type, with an optional braced initializer. -/
  | declArray (x : VarName) (t : STy) (n : Nat) (init : Option (List SExpr))
  /-- A block: its declarations are scoped to it, and its result environment is
  the enclosing one. -/
  | block (body : SStmt)
  | assign (lv : SLValue) (rhs : SExpr)
  | ite (c : SExpr) (t e : SStmt)
  | loop (c : SExpr) (body : SStmt)
  | ret (e : Option SExpr)
  | call (f : String) (args : List SExpr) (dest : Option (VarName × STy))
  /-- A library call, with the destination of its result when it has one. -/
  | externCall (name : String) (args : List SExpr) (dest : Option (VarName × STy))
deriving Repr, DecidableEq

namespace SStmt

/-- Every local name the statement declares, including inside a loop or a
branch. -/
def declNames : SStmt → List String
  | .decl x _ _ => [x]
  | .declCell x _ => [x]
  | .declArray x _ _ _ => [x]
  | .block body => body.declNames
  | .seq a b => a.declNames ++ b.declNames
  | .ite _ t e => t.declNames ++ e.declNames
  | .loop _ body => body.declNames
  | _ => []

/-- Every source-function call the statement makes, as its callee and argument
count. A library call (`externCall`) names a `libSig` entry, not a function of
the program, so it contributes no site here; its arity is the typing
judgment's. An array initializer is an expression list, and no expression
contains a call. -/
def callSites : SStmt → List (String × Nat)
  | .seq a b => a.callSites ++ b.callSites
  | .block body => body.callSites
  | .ite _ t e => t.callSites ++ e.callSites
  | .loop _ body => body.callSites
  | .call f args _ => [(f, args.length)]
  | .externCall _ _ _ => []
  | _ => []

/-- The local names a body declares at its top level, which is a `seq` chain up
to the first statement that is not a sequence. A block's declarations belong to
the block, not to the enclosing statement. -/
def topDeclNames : SStmt → List String
  | .decl x _ _ => [x]
  | .declCell x _ => [x]
  | .declArray x _ _ _ => [x]
  | .seq a b => a.topDeclNames ++ b.topDeclNames
  | _ => []

/-- `for (init; c; post) body` as its exact lowering: the initializer once,
then the condition before each iteration and the body followed by the update.
A declaration initializer is scoped to the loop, so it is wrapped in a block;
an expression initializer is a `seq` at the enclosing scope. `break` and
`continue` are outside the admitted subset, so no effect is dropped. -/
def forLoop (init : Option SStmt) (c : SExpr) (post : Option SStmt)
    (body : SStmt) : SStmt :=
  let inner := .loop c (match post with | none => body | some p => .seq body p)
  match init with
  | none => inner
  | some i => if i.topDeclNames.isEmpty then .seq i inner
              else .block (.seq i inner)

/-- `do body while (c)` as its exact lowering: the body once, then the `while`
form. The body therefore runs before the first test, and no effect is dropped;
`SStmt` itself has no extra constructor because the core statement form does
not. -/
def doWhile (body : SStmt) (c : SExpr) : SStmt := .seq body (.loop c body)

end SStmt

/-- A statement declares no addressable-local cell. A promotion and an array
declaration are the source forms whose step allocates, so this is the syntactic
condition under which a step leaves the heap's block set and extents alone. -/
def SStmt.cellFree : SStmt → Bool
  | .skip => true
  | .seq a b => a.cellFree && b.cellFree
  | .decl _ _ _ => true
  | .declCell _ _ => false
  | .declArray _ _ _ _ => false
  | .block body => body.cellFree
  | .assign _ _ => true
  | .ite _ t e => t.cellFree && e.cellFree
  | .loop _ body => body.cellFree
  | .ret _ => true
  | .call _ _ _ => true
  | .externCall _ _ _ => true

/-- A list has no repeated entry. -/
def distinct (xs : List String) : Bool := xs.eraseDups.length == xs.length

/-- A source function definition. -/
structure SFunc where
  name : String
  ret : STy
  params : List (String × STy)
  body : SStmt
deriving Repr, DecidableEq

/-- A source program: the translation unit's function definitions in file
order. -/
structure Program where
  funcs : List SFunc
deriving Repr, DecidableEq

namespace Program

/-- The definition of a function by name. -/
def lookup (p : Program) (x : String) : Option SFunc :=
  p.funcs.find? (fun f => f.name = x)

end Program

/-- Every function body of the program declares no cell. -/
def Program.cellFree (p : Program) : Bool := p.funcs.all (fun f => f.body.cellFree)

/-- A cell-free program's callee body is cell free. -/
theorem program_cellFree_body {p : Program} (hp : p.cellFree = true)
    {f : String} {g : SFunc} (hg : p.lookup f = some g) : g.body.cellFree = true := by
  unfold Program.cellFree at hp
  rw [List.all_eq_true] at hp
  unfold Program.lookup at hg
  exact hp g (List.mem_of_find?_eq_some hg)

/-- The ABI entry symbol of the shipped translation unit. -/
def entrySymbol : String := "json_parse"

/-- A type environment: the visible locals with their declared types. It is a
list because declaration order is the scope order; a name occurs once per
function body in the admitted subset. -/
abbrev EnvT := List (String × STy)

/-- The type of a local name, when it is visible. -/
def lookupLocal (Γ : EnvT) (x : String) : Option STy :=
  (Γ.find? (fun p => p.1 = x)).map (·.2)

/-- A block's own declarations are distinct and none is already visible in the
enclosing environment: the static-scope side condition of the block rule. -/
def freshDecls (Γ : EnvT) (body : SStmt) : Bool :=
  distinct body.topDeclNames &&
    body.topDeclNames.all (fun x => (lookupLocal Γ x).isNone)

/-- Scoped freshness for a whole body: a block's declarations are distinct and
absent from the enclosing scope, declarations inside a loop or a branch are
not admitted except through a block, and a sequence makes the earlier
declarations visible to the later ones. `scope` is the visible name list at the
statement's position. -/
def freshScopes (s : SStmt) (scope : List String) : Bool :=
  match s with
  | .skip => true
  | .seq a b => freshScopes a scope && freshScopes b (scope ++ a.topDeclNames)
  | .decl _ _ _ => true
  | .declCell _ _ => true
  | .declArray _ _ _ _ => true
  | .block body =>
      distinct body.topDeclNames &&
        (body.topDeclNames.all (fun x => !scope.contains x) &&
          freshScopes body (scope ++ body.topDeclNames))
  | .assign _ _ => true
  | .ite _ t e =>
      t.topDeclNames.isEmpty && e.topDeclNames.isEmpty &&
        (freshScopes t scope && freshScopes e scope)
  | .loop _ body => body.topDeclNames.isEmpty && freshScopes body scope
  | .ret _ => true
  | .call _ _ _ => true
  | .externCall _ _ _ => true

/-- A function is well formed: its parameter names are distinct, its top-level
locals are distinct and do not shadow a parameter, every block's declarations
are fresh in their enclosing scope, declarations outside a block do not sit
inside a loop or a branch, every call names a defined function with the
callee's argument count, and the program's function names are distinct. -/
def wellFormedFunc (p : Program) (f : SFunc) : Bool :=
  distinct (f.params.map (·.1)) &&
    distinct f.body.topDeclNames &&
    (f.params.map (·.1)).all (fun x => !f.body.topDeclNames.contains x) &&
    freshScopes f.body (f.params.map (·.1)) &&
    f.body.callSites.all (fun site =>
      match p.lookup site.1 with
      | some g => g.params.length == site.2
      | none => false)

/-- The whole-program well-formedness check: distinct function names, each
function well formed, and the entry symbol defined. -/
def wellFormed (p : Program) : Bool :=
  distinct (p.funcs.map (·.name)) &&
    p.funcs.all (wellFormedFunc p) &&
    (p.lookup entrySymbol).isSome

end Sealean.C.Source
