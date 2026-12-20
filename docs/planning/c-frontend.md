# Cabs-to-source translation for the admitted C subset

This page is the normative record of the Cabs-to-source adapter in
`Sealean/C/Frontend/Translate.lean`: the exact mapping from the C3 parser's
Cabs `translation_unit` to the typed `Sealean.C.Source.Program`, the
admitted-set boundary, the position and error convention, the trust boundary,
the rows that check it under `tests/frontend/`, and the limits of the claim.

The adapter consumes the **real generated Cabs `translation_unit`** that
`Sealean.C.Frontend.Parser.parseUnit` returns (or an equivalent decoded
fixture) and emits the source term of `Sealean.C.Source`. It is the bridge
between the parse layer and the existing typing, execution and contract layer:
the emitted `Program` is the term `Sealean.C.Source.Program.shippedProgram` is,
the term the shipped theorems are about, and the term
`Sealean.C.Source.Typing.checkProgram` is re-run over.

Nothing here implements, verifies or replaces a preprocessor, a C compiler, a
linker, an ABI or a machine model, and no compiler, ABI, binary, exploit or
reachability claim follows from any row on this page.

## 1. Scope and position

`translateUnit` is a total function on the Cabs translation unit:

```lean
inductive TranslateErrorKind where
  | unsupportedConstruct
  | typeError
  | malformedUnit

structure TranslateError where
  kind : TranslateErrorKind
  construct : String
  file : String
  line : Nat
  col : Nat
  detail : String

def translateUnit (tu : translation_unit) : Except TranslateError Program
```

Every input returns exactly one of two outcomes: `Except.ok p` with a typed
`Program`, or `Except.error e` with one structured refusal. There is no partial
tree, no prefix program, no silent skip and no placeholder. Every other
definition in the module is private; `TranslateErrorKind`, `TranslateError`,
`translateUnit`, `translateUnitWith` and `translateUnitWithExtern` are its
public surface (`translateUnit` uses the shipped layout registry and legacy
`libSig`; `translateUnitWith` supplies a layout registry explicitly and is an
implementation parameterization, not a stable downstream interface;
`translateUnitWithExtern` supplies both a layout registry and an
`ExternRegistry` and is the public registry-aware C-text route).

The adapter runs four stages over one unit:

1. **Declarations in order.** The unit's external declarations are visited in
   file order, maintaining a typedef environment. Function definitions are
   collected as untyped `UFunc` values; typedefs extend the environment; the
   declaration kinds that define no program object are classified and skipped.
2. **Functions.** Each function definition becomes one `UFunc`: the name from
   its function declarator, the return type from its specifiers, the parameters
   in declaration order with their names, and the body translated to `UStmt`.
3. **Inference.** `Sealean.C.Source.Typing.inferProgram` annotates the `UFunc`
   list with the source layer's own algorithm. The adapter does not re-implement
   typing.
4. **The checker.** `checkProgram p = true` is required. Success is
   `Except.ok p` only when the checker accepts the emitted term; a checker
   failure is a `malformedUnit` error, never a returned program.

Function definitions appear in the emitted `Program.funcs` in file order,
because the declaration walk prepends each function to the list its successors
produce. Typedefs, function prototypes and `extern` file-scope objects
contribute no `Program` object. The environment is file-ordered too: a typedef
is visible only to declarations after it, and a definition before it uses the
earlier environment.

The emitted term uses only the constructors of `Sealean.C.Source`; the adapter
defines no syntax of its own. It is not a C implementation of the source layer:
declarations are typed by the source layer's inference, locals carry their
declared types, and a call is the source statement that names its callee.

## 2. The type mapping

### 2.1 C type specifiers to `STy`

The value of one declaration's type specifiers is decided after type qualifiers
are dropped. The accepted spellings, and only these, are:

| C specifiers | `STy` | target type |
| --- | --- | --- |
| `void` | `.void` | `Ty.void` |
| `_Bool` | `.u8` | `Ty.u8` |
| `unsigned char` | `.u8` | `Ty.u8` |
| `char`, `signed char` | refused (`TSpec_char`) | — |
| `int`, `signed`, `signed int` | `.int` | `Ty.i32` |
| `unsigned` | `.u32` | `Ty.u32` |
| `unsigned int` | `.u32` | `Ty.u32` |
| `long` | `.long` | `Ty.i64` |
| `long int` | `.long` | `Ty.i64` |
| `signed long` | `.long` | `Ty.i64` |
| `signed long int` | `.long` | `Ty.i64` |
| `long long` | `.long` | `Ty.i64` |
| `long long int` | `.long` | `Ty.i64` |
| `signed long long` | `.long` | `Ty.i64` |
| `signed long long int` | `.long` | `Ty.i64` |
| `unsigned long` | `.u64` | `Ty.u64` |
| `unsigned long int` | `.u64` | `Ty.u64` |
| `unsigned long long` | `.u64` | `Ty.u64` |
| `unsigned long long int` | `.u64` | `Ty.u64` |
| `struct tag` (a tag reference) | `.struct tag size align` from `structInfo` | `Ty.struct tag size align` |
| `TSpec_name id` | the typedef environment's entry | — |
| anything else | refused | — |

The spellings may occur in any order, as C permits: `unsigned long int` and
`int unsigned long` are the same specifier list. `void` is admitted only alone;
`void` with another specifier is refused at the first conflicting specifier in
source order, and a repeated `void` is refused at the `void` specifier.
`char` is admitted only as `unsigned char`; plain `char` and `signed char` are
refused at the `char` specifier. `_Bool` is admitted only alone: it maps to
`u8`, one byte with `int` promotion, and its C store normalization to 0/1 is
not modelled. `_Bool` combined with another type specifier is refused at the
first conflicting specifier in source order, with `_Bool` itself as the
fallback position. `short`, `float` and `double` are refused at
their own specifier. A specifier list with no type specifier is refused as
`TSpec`. A typedef name combined with another type specifier is refused as
`TSpec_name`.

A `struct` type specifier is admitted only as a **tag reference** with no field
list (`TSpec_struct attrs (some tag) none`). The tag is resolved through the
front-end layout registry `structInfo`: its size, alignment and accessed fields
are the registry's. A named field-list definition (`struct S { ... }`) is refused
as `TSpec_struct` at the specifier's own position with detail
`struct definition is outside the admitted source subset`; an anonymous struct
(`struct { ... }`) is refused with detail
`anonymous struct is outside the admitted source subset`; a tag outside the
registry is refused with detail `struct tag S is outside the layout registry`,
and a registry layout inconsistency keeps its exact layout detail. A declaration
whose object type is a struct (rather than a pointer to one) is refused as
`Declaration_base` with detail `a struct-typed object declaration`; the registry
exists so `sizeof`, `_Alignof`, `offsetof` and a typedef such as
`typedef struct Wal Wal;` can name the registered types, not so the adapter
allocates struct objects. The mechanical normalization for each excluded
structural form is in §5.4.

The reference list of admitted C spellings is therefore:

```text
_Bool
void  unsigned char
int  signed  signed int
unsigned  unsigned int
long  long int  signed long  signed long int
long long  long long int  signed long long  signed long long int
unsigned long  unsigned long int
unsigned long long  unsigned long long int
```

### 2.2 `STy` and the target

`STy` has nine constructors; the adapter emits the six scalar types, `.ptr`, and
the two aggregates for the forms that name them:

| `STy` | emitted by the adapter | `STy.target` |
| --- | --- | --- |
| `.void` | yes, for `void` | `Ty.void` |
| `.u8` | yes, for `unsigned char` | `Ty.u8` |
| `.u32` | yes, for `unsigned` | `Ty.u32` |
| `.u64` | yes, for `unsigned long`, `unsigned long long` | `Ty.u64` |
| `.int` | yes, for `int`, `signed` | `Ty.i32` |
| `.long` | yes, for `long`, `long long`, `signed long` | `Ty.i64` |
| `.ptr t` | yes, for one pointer level | `Ty.ptr t.target` |
| `.array t n` | yes, for a local array declarator | `Ty.array t.target n` |
| `.struct name size align` | yes, for a registry tag reference | `Ty.struct name size align` |

`.array` and `.struct` are part of the source type language because the source
semantics and its shipped programs use them. This adapter emits `.array` for a
local array declaration (`DDecl_array`, one dimension and a positive constant
length) and `.struct` for a struct tag reference the layout registry knows. It
does not compute general layout: a struct's field table is the fixed
`structInfo` registry, which carries the accessed-field projection and the
pinned size and alignment, and a tag outside it is refused.

`STy.sizeOf` and `STy.alignOf` are defined through `STy.target`, so the sizes
below are the target's: `u8` one byte, `u32` four bytes, `u64` eight bytes,
`int` four bytes, `long` eight bytes, a pointer one word (eight bytes), `void`
sizeless.

### 2.3 The data model

The data model is LP64, stated as the target's rather than as a machine claim:
`unsigned` is four bytes (`Ty.u32`), `unsigned long` and
`unsigned long long` are eight bytes (`Ty.u64`), `int` is four bytes
(`Ty.i32`), `long` and `long long` are eight bytes (`Ty.i64`), and `_Bool` is
one byte (`Ty.u8`), whose store normalization to 0/1 is not modelled. This is the
model `STy.target` is stated over and the model the source semantics, its typing
and its shipped theorems are stated over. It is not a claim about any hosted
compiler or any particular machine.

### 2.4 Typedef names through the unit's own environment

A `TSpec_name id` is resolved by looking `id` up in the environment built from
the unit's own `typedef` declarations. The adapter carries no builtin typedef
table; a fixed-width name works because the unit itself declares it. The
canonical five in the pinned prelude are:

| typedef name | declared as | resolved `STy` |
| --- | --- | --- |
| `uint8_t` | `unsigned char` | `.u8` |
| `uint32_t` | `unsigned int` | `.u32` |
| `uint64_t` | `unsigned long long` | `.u64` |
| `int32_t` | `signed int` | `.int` |
| `int64_t` | `signed long long` | `.long` |

Every typedef whose underlying type cannot be represented is recorded **opaque**
with the reason for the failure, and is refused only when a later declaration
uses it. In the same prelude, `int8_t`, `int16_t` and `uint16_t` are declared
over `signed char` and `short` and are therefore opaque; using one is a
`typeError` with construct `TSpec_name` and detail
`opaque typedef <name>: <reason>`. A name with no entry at all is a `typeError`
with construct `TSpec_name` and detail `unknown typedef <name>`; its position is
the type specifier's own `Loc`.

An opaque reason is the refusal detail of the typedef's own underlying form
(for example `plain or signed char is outside the source subset`), or the
constructor name when that refusal carried no detail. Recording an opaque
typedef is not an error by itself: `typedef` declarations whose underlying type
or declarator cannot be resolved are skipped from the emitted program and only
fail on use. A declarator-level refusal records the typedef opaque when the
declarator's declared name is still recoverable: a parenthesised declarator, a
declarator attribute and a pointer depth of two or more leave the entry opaque
rather than refusing the declaration. An array or function declarator has no
declared name at that position, so it is refused as `Declarator` with detail
`typedef without a declared name` instead. The declarator rules below apply
outside the typedef path.

### 2.5 Pointers, qualifiers and declarators

One `PDecl` maps to exactly one `.ptr` around the base type. Two or more nested
`PDecl`s are refused with construct `PDecl` and the stable detail
`pointer depth two or more`. A pointer's own qualifiers are dropped except
`Q_Atomic`, which is refused by the adapter; a pointer's attribute list is
refused as `Attrs`.

- `DDecl_array` is admitted for a **local object declaration** only: one
  dimension, a plain identifier, no pointer prefix, no array or declarator
  attribute, no qualifier, no `static`, and a positive constant size. A
  parameter array (`int a[2]` in a parameter list) and a file-scope array stay
  refused, and a multi-dimensional, qualified, attributed, `static` or
  non-constant-length array is refused as `DDecl_array` or `Attrs` at the
  declarator's own position.
- `DDecl_declarator` (a parenthesised named declarator) is refused inside a
  translated declaration.
- `DDecl_identifier` is the only admitted direct declarator for an object, and
  a function definition's direct declarator must be `DDecl_function`.
- A function declarator in object position (`DDecl_function` where an object is
  expected) is refused as `DDecl_function`.
- Function parameter types follow the same rule: the specifiers map, then at
  most one pointer level applies.

Type qualifiers `Q_const`, `Q_restrict` and `Q_volatile` are dropped wherever
they appear on a translated declaration or type name. `Q_Atomic` is refused by
the adapter, and `_Atomic` is also refused earlier by the parser with
`Q_Atomic`/`TSpec_Atomic` (§5.4). Function specifiers `FS_inline` and
`FS_Noreturn` are refused, and any
alignment specifier `AS_type`/`AS_expr` is refused, on a translated
declaration. A non-empty attribute list (`Attrs`) on a translated declaration
or its declarators is refused at that declaration's `Loc`, which is the only
position an attribute list has; inside a typedef's own declarator it is part of
the opaque-typedef reason instead.

Storage classes: `SC_typedef` selects the typedef path, `SC_static` and
`SC_extern` are dropped on a function definition, and every storage class is
refused on a block declaration and on any other translated file-scope form.
Prototypes and `extern` objects are ignored before any of these checks run.

## 3. Declarations

### 3.1 The declaration-kind order

Each external declaration is classified in this order, and only a declaration
in a translated kind is type-resolved, attribute-checked or
alignment-checked:

1. **Empty declarator list.** A `Declaration_base` with no declarators is
   refused as `Declaration_base` (`empty declarator list`). At file scope it
   has no `Loc` of its own, so the position is the first declarator's `Loc`,
   and the unknown triple when there is none.
2. **Typedef.** `Declaration_base` carrying `SC_typedef` is a typedef
   declaration. Its declarators are recorded in the environment; it emits no
   program object. Its own attributes, specifier attributes, function
   specifiers, alignment specifiers, `Q_Atomic` and any storage class other
   than `SC_typedef` are refused.
3. **Function prototype.** A `Declaration_base` whose declarators are all
   function declarators is ignored. Its types, attributes, alignment specifiers
   and storage classes are never resolved or checked.
4. **`extern` file-scope object.** A `Declaration_base` carrying `SC_extern`
   whose declarators are not all function declarators is ignored, also without
   resolving its type, attributes, alignment or storage.
5. **Function definition.** `EDecl_func` with a body is translated into one
   `UFunc`.
6. **File-scope object definition.** Any remaining `Declaration_base` is
   refused as `Declaration_base` (`file-scope object definition`).
7. **Static assertion.** `Declaration_static_assert` is admitted at file and
   block scope. Its condition is translated, inferred in the empty type
   environment, checked, and constant-folded. A true condition emits no
   statement; a false or non-constant condition is a `typeError` with construct
   `Declaration_static_assert`. At block scope the position is the declaration
   statement's `Loc`; at file scope it is the unknown triple, because an
   `external_declaration` carries no position. The message string is not
   translated, so a string literal in that position is not a refusal.
8. **Refused outright.** `Declaration_attribute`, `EDecl_magic` and the
   remaining external declaration constructors are refused by their own
   names.

Rules 3 and 4 are why a preprocessed unit translates: its prelude carries
builtin prototypes whose parameter types or C23 attribute lists would not pass
the checks, and a prototype defines no program object, so nothing about it is
inspected. An attribute check applied before this filter would refuse the
pinned unit.

Typedef declarations with an initializer are refused (`Init_list` for a braced
initializer, `Init_expr` for an expression initializer); a typedef with no
declared name is refused as `Declarator`.

### 3.2 The typedef environment

The environment is a list of `name → Option STy × reason` entries in
declaration order. A typedef declaration appends one entry per declarator:

- a resolvable underlying type records `some t` and the empty reason;
- an unresolvable underlying type records `none` and the reason from the
  resolution failure;
- the entry's name is the declarator's declared name, and the environment is
  consulted by exact string match.

A lookup before the declaration is `unknown typedef`; a lookup after an opaque
entry is `opaque typedef` with the recorded reason. An entry is never shadowed
or overwritten by a later declaration using the same name: the first matching
entry in declaration order wins.

### 3.3 Function definitions and emitted signatures

`FunDef loc attrs specs dcl body` becomes one `UFunc`:

- a non-empty leading attribute list is refused as `Attrs` at the definition's
  `Loc`;
- `SC_static` and `SC_extern` are dropped, and any other storage class is
  refused by its constructor name;
- the base type comes from `specs` (function specifiers, alignment specifiers,
  `Q_Atomic` and specifier attributes are refused here at the definition's
  `Loc`);
- the return type is the base type under the declarator's pointer prefix (at
  most one level);
- the name is the direct declarator's identifier;
- the body must be a compound statement; any other statement is refused.

The parameter list is one `Params`:

- a non-empty parameter-list attribute list is refused as `Attrs` at the
  definition's `Loc`;
- `variadic = true` is refused as `Params`;
- `Params []` (an unprototyped function) is refused as `Params`;
- the single `PDeclaration_abs_decl` whose specifiers map to `.void` and which
  has no declarator is the `(void)` marker and yields no parameters;
- any other `PDeclaration_abs_decl` (an unnamed parameter) is refused as
  `PDeclaration_abs_decl`;
- each `PDeclaration_decl` parameter is typed from its specifiers and its
  declarator; its own attributes are refused as `Attrs` at the definition's
  `Loc`, and its declarator follows the one-pointer-level rule.

Parameter names and declaration names are preserved as written. The adapter
does not test name distinctness itself: `checkProgram` checks the types and
the call shapes, while the source layer's `freshDecls` refuses a **block**
declaration that shadows a visible name (a `typeError` with construct
`inferProgram`). Duplicate parameter names are still preserved and checked for
types only; `wellFormed` is not part of `translateUnit`'s success condition.

## 4. Statements and expressions

### 4.1 Statement mapping

Every Cabs statement carries a `Loc` and an attribute list; a non-empty
attribute list is refused as `Attrs` at that statement's `Loc`. The admitted
statement shapes map as follows.

| Cabs statement | emitted `UStmt` |
| --- | --- |
| `CabsSblock xs` with a direct object declaration | `.block (seqOf (map translateStmt xs))` |
| `CabsSblock xs` with no direct object declaration | `seqOf (map translateStmt xs)`, right-nested |
| `CabsSnull` | `.skip` |
| `CabsSif c t none` | `.ite c t .skip` |
| `CabsSif c t (some e)` | `.ite c t e` |
| `CabsSwhile c b` | `.loop c b` |
| `CabsSdo c b` | `.doWhile b c` |
| `for` statement with a condition | `UStmt.forLoop init c post b` |
| `CabsSreturn none` | `.ret none` |
| `CabsSreturn (some e)` | `.ret (some e)`, or the return-call lowering of §4.3 when `e` is a direct identifier call |
| `CabsSdecl d` at a block's top level | the declarations of `d`, as a right-nested sequence |
| `CabsSexpr e` in the assignment, call or inc/dec statement shape | `.assign`, `.assignOp`, `.call` |
| anything else | refused by the statement's constructor name |

`seqOf` is `[] ↦ .skip`, one statement `↦` itself, and two or more `↦` a
right-nested `.seq`. A compound statement's translation therefore has the same
shape the source semantics uses, and no effect is dropped.

A statement-level declaration is admitted at the top level of a compound
statement — the function body and every nested block — and refused as
`CabsSdecl` in a branch or loop body that is not a compound statement. A
compound statement that directly contains an object declaration is wrapped in
`.block`, so its names are scoped to it and a later read of one outside the
block is refused by inference. A block with no direct object declaration (an
empty block, or one holding only static assertions, statements or nested
blocks) is flattened to its right-nested sequence; its nested blocks keep their
own wrappers. A function body that is not a compound statement is refused.

A `void` function body whose right spine does not already end in `.ret none` is
normalized to end in an implicit `.ret none`: an empty or `.skip` body becomes
`.ret none`, and any other body becomes `.seq body (.ret none)`. An explicit
`return;` body (including one reached through `.seq` or `.block`) is left
unchanged, and non-void bodies are left unchanged. This matches the source
semantics' body boundary, which still faults `fellOffEnd` for a body that
reaches `stop` without a return (`docs/c-semantics.md` §6); the normalization
uses existing `UStmt` constructors and changes no `Exec` or `Progress` theorem.
The mechanical normalization in C source is to append an explicit `return;`, or
to accept the adapter's implicit `.ret none`.

The source layer's `freshDecls` refuses a block declaration that shadows a
visible name, so a re-declaration in a nested block is a `typeError` with
construct `inferProgram` at the enclosing function's `Loc`.

A `for` statement is admitted only with a condition: `for (;;)` is refused
by the statement's constructor name. A `for` initializer admits only a plain
assignment of an lvalue; a value-position post-increment in that assignment's
right-hand side or in its lvalue index/base is admitted and hoisted into the
initializer sequence so the prelude runs once before the loop condition, while
a post-increment in the `for` condition is refused with the loop-condition
detail (§4.3). An update admits a post-increment of an lvalue or a
comma-separated list of them, joined in source order with `UStmt.seq`. A
non-post-increment operand of a comma update is refused at that operand's `Loc`
by the `for` statement's constructor name. A compound assignment, a plain
assignment in the update, a declaration
initializer, post-decrement, pre-increment and pre-decrement are refused by
the `for` statement's constructor name. Any other clause expression is refused
by the same constructor name. The lowering
is `UStmt.forLoop`: the initializer runs
once, the condition before each iteration, and the body then the update. An
expression initializer is a `.seq` at the enclosing scope. `break`
and `continue` are outside the subset, so no effect is dropped.

### 4.2 Declarations in a body

One `CabsSdecl` of kind `Declaration_base` is translated as follows:

- a non-empty leading attribute list is refused as `Attrs` at the
  declaration's `Loc`;
- any storage class is refused by its constructor name (`SC_typedef` included,
  `SC_auto`, `SC_register`, `SC_static`, `SC_extern`, `SC_Thread_local`);
- an empty declarator list is refused as `Declaration_base`;
- the base type is resolved once from the declaration's specifiers; an object
  whose type is a struct (not a pointer to one) is refused as
  `Declaration_base`;
- each `InitDecl` names one object via `declaratorBinding` (identifier, at most
  one pointer level, no parenthesised declarator) or, for a local array, via
  the one-dimension array rule of §2.5;
- `InitDecl _ d none` becomes `.declUninit d`; `InitDecl _ d
  (some (Init_expr e))` becomes `.decl d e`, and inference wraps a null pointer
  constant initializer in `.cast e t` when the declared type is a pointer
  (§4.4). A value-position post-increment in an initializer expression is
  admitted and its hoists are emitted before the declaration (§4.3);
- a **scalar** `Init_list` is admitted only with exactly one non-designated
  expression, which becomes `.decl d e`; an empty, multi-element, designated
  or nested list is refused as `Init_list` at the initializer's `Loc`;
- a **local array** declaration becomes `.declArray x t n init`: no
  initializer is `none`; a braced list is translated element-wise when its
  element type is integral, every entry is a non-designated expression (no
  designator, no nested list) and the entry count does not exceed the array
  length. A designated, nested or too-long list, and a non-integral element
  type, is refused as `Init_list` at the list's `Loc`; an expression
  initializer for an array is refused as `Init_expr`;
- one declaration with several declarators becomes a right-nested sequence of
  declarations in declarator order.

`Declaration_static_assert` is checked and emits `.skip` when its condition is
a true constant; a false or non-constant condition is a `typeError` with
construct `Declaration_static_assert` at the declaration statement's `Loc`.
`Declaration_attribute` is refused as `Declaration_attribute`.

### 4.3 Assignment, call and inc/dec statements

`CabsSexpr` admits exactly the expression-statement shapes below:

| C statement | emitted `UStmt` |
| --- | --- |
| `x = e;` where `x` is an identifier, a subscript or a field `base->f` | `.assign lv e` |
| `x += e;` where `x` is an identifier, a subscript or an integral field `base->f` | `.assignOp .add lv e` |
| `x -= e;` where `x` is an identifier, a subscript or an integral field `base->f` | `.assignOp .sub lv e` |
| `x++;` / `x--;` where `x` is an identifier, a subscript or an integral field `base->f` | `.assignOp .add/.sub lv 1` |
| `f(args);` where `f` is an identifier outside `libSig` | `.call f args none` |
| `x = f(args);` where both are identifiers and `f` is outside `libSig` | `.call f args (some x)` |
| `f(args);` where `f` is a `libSig` name | `.externCall f args none` |
| `x = f(args);` where `f` is a `libSig` name | `.externCall f args (some x)` |

- The destination and the callee must be identifiers; any other call callee or
  destination is refused as `CabsEcall` or `CabsEassign` respectively, and a
  dot-member destination `x.y = g();` is refused as `CabsEmemberof` with detail
  `dot member access is outside the admitted source subset` (§5.4).
- A callee in `libSig` is a library call; any other identifier is a program
  call. A library call's destination is the variable name, and the source
  typing looks its type up and requires the result assignable to it. Under
  `translateUnitWithExtern`, a name in `libSig` or in the supplied
  `ExternRegistry` is an `.externCall`; the default registry supplies modeled
  `malloc`/`calloc`/`free`/`realloc`/`memcpy` entries (with `libSig "realloc" =
  none`), so the registry-only `realloc` route works through the same
  `.externCall` shape. No new allocator transition, signature or API is added.
- A string literal argument of any call — program, library, extern-registry,
  call-destination, hoisted `if`-condition call or direct return call — is
  lowered to a fresh local byte array,
  `declArray name .u8 (len + 1) (some (bytes ++ [0]))`, and the argument is
  `&name[0]` (`addrOfIndex`); a prefixed literal or an unrecognised escape is
  refused as `CabsEstring`. The hoisted declaration makes the statement a
  `.block` around the declaration sequence and the call. A string literal in
  any other expression position is refused as `CabsEstring` (§4.5). Soundness is
  enforced by existing source typing: the hoisted `&name[0] : .ptr .u8` must be
  assignable to the callee parameter (or accepted by `LibAssignable.objPtr` for
  a library/extern argument), so an integer parameter is a `typeError`
  (`inferProgram`) at the caller's definition and an undefined callee remains a
  `typeError`; no string scalar type or string object is added.
- A direct `return f(args);` whose callee is a plain identifier and whose call
  attributes are empty is lowered in `translateReturnExpr` using existing
  `UStmt` forms: a pre-pass over the external declarations (maintaining the
  typedef environment in order and ignoring prepass errors so the main walk
  keeps its error order) records each defined function's return type in
  `funcReturns`; an extern/library call resolves its result through `libSig` or
  the supplied registry entry, and a program call resolves through
  `funcReturns`. The argument list is translated through the normal
  call-argument path, including string-literal hoists. A non-void result emits
  a fresh scoped temporary `@ret:<callee>:<line>:<col>` with `.declUninit tmp
  ret`, a `.call`/`.externCall` storing into `tmp`, and `.ret (some (.var
  tmp))`; a void result emits the call with no destination followed by `.ret
  none`. Hoists wrap the sequence in `.block` (`wrapHoists`). An undefined or
  prototype-only program callee, a non-identifier callee, a nested non-direct
  call and non-empty call attributes remain refused as `CabsEcall` or `Attrs`
  at the call's `Loc`; calls in every other expression position remain refused
  by the expression rules below. No `UStmt` or `UExpr` constructor is added.
- An `if` whose condition is wholly a call to a `libSig` name (or a registered
  extern name when a registry is supplied) with a scalar result is hoisted: a
  fresh uninitialized local of the result type, the call storing into it, and
  the `ite` on that local, wrapped in a `.block` when the call also hoists
  declarations. A call in any other condition position — an operand of
  `&&`/`||`/`?:`, or a loop condition — is refused as `CabsEcall`.
- The destination of `.call` is the variable name together with the type the
  source layer infers for it; the adapter supplies the name and the source
  typing supplies the type.
- A call's attribute list is refused as `Attrs` at the call's `Loc` when
  non-empty; a non-identifier callee is refused as `CabsEcall`.
- Every assignment operator other than `=`, `+=` and `-=` is refused as
  `CabsEassign`. An assignment with a destination that is not an identifier,
  a subscript or a field `base->f` is refused by the destination's own
  constructor.
- The assignment destination `lv` is translated by `translateLValue`: an
  identifier, a subscript, or a field `base->f` (`CabsEmemberofptr`) becoming
  `.field base idName`, so a field is a destination for plain assignment `=`,
  including the `for`-clause plain-assignment initializer, and an integral
  field is a destination for `+=`, `-=`, statement `++`/`--` and the
  `for`-clause post-increment update (§4.1). Inference resolves the field
  through the layout registry, so an unknown field, unregistered struct,
  malformed layout or size/alignment disagreement fails at inference. A
  pointer-typed field update — compound assignment `+=`/`-=`, statement
  `++`/`--` or the `for`-clause post-increment — is refused by the source
  layer's pointer-compound rule, which requires a pointer variable and a
  literal index; a `for`-clause field post-decrement is refused by the `for`
  statement's constructor.
- Statement position admits `x++` and `x--` on an identifier, subscript or
  integral field (`.assignOp .add/.sub lv 1`); `for`-update post-increment and
  comma lists are admitted in §4.1. Pre-increment and pre-decrement are
  refused in statement position as `CabsEpreincr`/`CabsEpredecr` and in a
  `for` clause by the `for` statement's constructor name; post-decrement is
  refused in a `for` clause by that constructor. `+=`/`-=` lower through
  `inferStmt.assignOp`; the pointer case of `-=` forms `&p[-k]`.
- Value-position post-increment is admitted in unconditionally evaluated
  expression positions and lowered to existing untyped statement forms with a
  fresh deterministic temporary `@post:<line>:<col>` derived from the
  post-increment node's `Loc`: translate the lvalue (a variable, subscript or
  field `base->f`) with its hoists, resolve its type through `inferLValueWith`
  using the local type environment carried by `TransCtx`, emit a prelude
  `.decl tmp lvTy readExpr` followed by `.assignOp .add lv (.num 1)` (where
  `readExpr` is the variable, index or `.fieldLoad` read of the lvalue), and
  replace the expression with `.var tmp`. Hoists propagate left-to-right
  through expression forms; non-declaration statements with hoists are wrapped
  in `.block`, and declaration initializers place the prelude before the
  outward declaration. The old value is read into the temporary before the
  increment, so the expression yields the pre-increment value exactly once.
  The source layer's existing inference lowers `.decl`/`.assignOp`, including
  the pointer variable-and-literal-index rule (`p = &p[1]`). Admitted contexts
  are statement-expression assignment right-hand sides and initializers, `for`
  initializer assignment right-hand sides and assignment lvalue index/base,
  statement call arguments, direct return expressions, `if` conditions, array
  initializer elements, and operands of unconditionally evaluated arithmetic,
  comparison, shift, unary, cast, index and address-of expressions, with a
  pointer operand admitted by the pointer rule and an integral field admitted
  by the field rule. A failed operand inference is a `typeError` with construct
  `CabsEpostincr` and detail `post-increment operand: <message>`, and a
  pointer-typed field update remains refused by the source layer's
  pointer-compound rule.
- Value-position post-increment is refused with `unsupportedConstruct`
  `CabsEpostincr` and a stable excluded-context detail in loop conditions
  (`while`/`do`/`for`), the right operand of a short-circuit `&&`/`||`,
  conditional arms (`?:`), `sizeof` operands, nested lvalue subexpressions,
  static assertion conditions and array size expressions (§5.4). Value-position
  post-decrement, pre-increment and pre-decrement remain refused by their own
  constructors (`CabsEpostdecr`, `CabsEpreincr`, `CabsEpredecr`). The source
  expression layer has no value-position inc/dec node; the adapter lowering
  uses only existing constructors.
- The explicit-layout helper fixtures use this mapping without source edits:
  `subset/helper.c.i`, `tests/coverage-c/units/admit-helper.c.i` and
  `tests/candidate/fixtures/explicit_helper.c.i` combine a registered member
  address and store, null checks and `return 0`, a `void` fall-off or explicit
  return, a string argument, a direct return call, and the
  `malloc`/`realloc`/`free` allocation route.
- `x[f(...)] = e;` is refused because the index operand's call is an
  expression call (`CabsEcall`), not a statement shape.
- A call in any other position, or an assignment used as an expression, is
  refused by the expression rules below.

### 4.4 Expression mapping

| Cabs expression | emitted `UExpr` |
| --- | --- |
| `CabsEident id` | `.var id` |
| `CabsEconst (CabsInteger_const (text, none))` | `.num n` or `.hexNum n` |
| `CabsEconst (CabsCharacter_const (none, body))` | `.num v` (an `int` value) |
| `CabsEsubscript a i` | `.index a i` |
| `CabsEunary CabsPlus a` | the translation of `a` (identity) |
| `CabsEunary CabsMinus a` | `.un .neg a` |
| `CabsEunary CabsNot a` | `.un .not a` |
| `CabsEunary CabsAddress a` with `a` a subscript | `.addrOfIndex b i` |
| `CabsEunary CabsAddress a` with `a = CabsEmemberofptr base id` | `.addrOfField base idName` (inference resolves the registry offset and field type) |
| `CabsEcast tn a` | `.cast a t` |
| `CabsEbinary op a b` | `.arith`, `.shift`, `.cmp`, `.land` or `.lor` |
| `CabsEcond c a b` | `.cond c a b` |
| `CabsEsizeof_type tn` | `.sizeofType t` (`void` refused) |
| `CabsEsizeof_expr e` | `.sizeofExpr e` (a `void` operand is refused at inference) |
| `CabsEalignof tn` | `.alignofType t` (`void` refused) |
| `CabsEoffsetof tn id` | `.offsetofField t f off` (registry resolved) |
| `CabsEmemberofptr base id` | `.fieldLoad base idName` (inference resolves the registry offset and field type) |
| `CabsEpostincr lv` in an admitted value-position context | hoisted `.decl tmp lvTy readExpr` / `.assignOp .add lv 1` prelude, expression `.var tmp` (§4.3) |
| `CabsEmemberof base id` | refused as `CabsEmemberof` with detail `dot member access is outside the admitted source subset` |
| anything else | refused by its outermost constructor (a unary's operator constructor, a constant's payload constructor) |

The binary operators are:

| Cabs | emitted | Cabs | emitted |
| --- | --- | --- | --- |
| `CabsMul` | `.arith .mul` | `CabsLt` | `.cmp .lt` |
| `CabsDiv` | `.arith .div` | `CabsGt` | `.cmp .gt` |
| `CabsMod` | `.arith .mod` | `CabsLe` | `.cmp .le` |
| `CabsAdd` | `.arith .add` | `CabsGe` | `.cmp .ge` |
| `CabsSub` | `.arith .sub` | `CabsEq` | `.cmp .eq` |
| `CabsBand` | `.arith .band` | `CabsNe` | `.cmp .ne` |
| `CabsBxor` | `.arith .bxor` | `CabsAnd` | `.land` |
| `CabsBor` | `.arith .bor` | `CabsOr` | `.lor` |
| `CabsShl` | `.shift .shl` | `CabsShr` | `.shift .shr` |

A cast's type name is resolved like a declaration: its attributes, alignment
specifiers and `Q_Atomic` are refused, its specifiers map through §2.1, and
its abstract declarator is either empty or one pointer level. A nested
abstract pointer is refused as `PDecl`; an abstract direct declarator
(`AbsDecl_direct`) is refused. Because a `type_name` carries no `Loc`, a
refusal of the type name itself is reported at the enclosing cast's `Loc`.

Arrow member access `base->f` is admitted when the base is a pointer to a
registered struct and the field is in the registry: the adapter is type-blind,
so a load emits the name-only `.fieldLoad base f`, a store or field lvalue
emits `.field base idName`, and `&base->f` (`CabsAddress` over
`CabsEmemberofptr`) emits `.addrOfField base idName`. Inference resolves the
field through the supplied layout registry (`structInfo` for the shipped
entry), its offset and field type, and refuses an unregistered struct, a
malformed layout, a size/alignment disagreement and an unregistered field.
Dotted access `base.f` (`CabsEmemberof`) is refused at the member expression
with detail `dot member access is outside the admitted source subset` (§5.4),
as are address-of a non-field or non-subscript operand, array-field decay and
fields outside the registry. Field stores are admitted for plain assignment on any field,
and for compound assignment, statement-position post-increment/post-decrement
and the `for`-clause post-increment update only on an integral field;
pointer-typed field updates stay refused by the pointer-compound rule. The
focused harness `tests/frontend/field-store/` exercises the admitted
field-store and field-address forms, the integral-field `for`-update and the
pointer-field update refusal; the adapter remains tested rather than proved,
the source-layer inference, checking and soundness results are kernel-checked,
and these forms extend the admitted subset recorded on this page rather than a
newly promised stable downstream route.

Null pointer constants introduce no Cabs node and no new `UExpr`/`UStmt`
constructor. A syntactically null pointer constant (`isNullConst`) is the
integer constant zero in its `.int` type (`.num 0 .int` or `.hexNum 0 .int`)
or a cast of one to a pointer type, so the `NULL` spelling `((void *)0)`
reduces to the same form. Inference wraps a null constant in an explicit
`.cast` to a pointer destination for a declaration initializer, assignment,
return, program call argument, conditional arm (`.cond`) and library/extern
`.objPtr` argument (cast to `.ptr .void`); the checker admits the cast through
`CastableExpr` (a castable pair or a null constant to a pointer type). Equality
and inequality with zero (`p == 0`, `0 == p`, `p == (void *)0`, `p != 0` and
the reversed/cast spellings) lower in inference to pointer truthiness (`!p`
and `!!p`); relational pointer/null comparisons such as `p < 0` remain
refused. A nonzero integer-to-pointer cast, a pointer-to-integer conversion,
arithmetic on null and any other integer/pointer mixing remain refused. At
execution, `castVal` converts `.int 0` to the null pointer `.ptr 0 0` for a
pointer destination and faults `invalidCast` for a nonzero integer-to-pointer
conversion. The full admitted and excluded null-pointer list is in §9.

The unary `+` is the identity of its operand, exactly as the source layer's
own reader treats it. Address-of is admitted over a subscript, producing
`.addrOfIndex`, and over a field `&base->f`, producing `.addrOfField`;
address-of any other operand is refused as `CabsAddress`, indirection as
`CabsIndirection`, and bitwise negation as `CabsBnot`. A unary node's refusal
names its operator constructor, not the wrapper constructor.

`sizeof` and `_Alignof` resolve their type name like a cast and emit
`.sizeofType`/`.alignofType`; a `void` operand is refused as
`CabsEsizeof_type`/`CabsEalignof` at the expression's `Loc`. `sizeof` of an
expression translates the operand and emits `.sizeofExpr`; a `void` operand is
refused by the source typing as a `typeError` with construct `inferProgram`, and
a string-literal operand is refused as `CabsEstring`. `offsetof(t, field)`
resolves `t` through the type-name rules, requires `t` to be a struct whose
size and alignment agree with `structInfo`, and requires the field to be a
registry entry; it then emits `.offsetofField t field off` with the registry's
offset. A non-struct base or an unregistered field is refused as
`CabsEoffsetof`; an unregistered or size-mismatched struct is refused as
`TSpec_struct`.

### 4.5 Character constants and other literals

`CabsCharacter_const (pref, body)` is admitted only with no prefix and a body
that is either one basic ASCII character (`'A'`) or one standard escape
sequence (`'\n'`, `'\t'`, `'\r'`, `'\0'`, `'\\'`, `'\''`, `'"'`, `'\a'`,
`'\b'`, `'\f'`, `'\v'`, `'?'`). It becomes `.num v`, typed `.int` by
inference. A prefix (`L`, `u`, `U`), a multi-character constant, or an
unrecognised escape is refused as `CabsCharacter_const`.

`CabsInteger_const (text, suffix)` is admitted only with no suffix and only as
decimal digits or `0x`/`0X` hexadecimal digits:

- decimal digits with no leading zero become `.num n`, typed by `numTy`:
  `.int` when the value is below 2^31, `.long` when below 2^63, and no type
  otherwise;
- `0x`/`0X` hexadecimal digits become `.hexNum n`, typed by `hexNumTy` in C's
  unsuffixed constant order: `.int`, then `.u32` (`unsigned int`), then
  `.long`, then `.u64` (`unsigned long`);
- a leading zero followed by another digit is an octal spelling and is refused
  as `CabsEconst`;
- any suffix is refused as `CabsEconst`;
- a malformed hexadecimal or decimal spelling is refused as `CabsEconst`;
- a floating constant is refused as `CabsFloating_const`.
- a string literal is admitted only as a call argument (program, library,
  extern-registry, call-destination, hoisted `if`-condition call or return
  call), where §4.3 lowers it to a fresh local byte array and `&name[0]`; in
  every other expression position it is refused as `CabsEstring`. A static
  assertion's message is not translated (§3.1), so it is not a refusal.

The untyped literal's annotation is fixed by `numTy`/`hexNumTy` during
inference, and `checkProgram` verifies the annotation. A value with no
representable type has no annotation and is an inference failure
(`typeError`, construct `inferProgram`).

## 5. The refused boundary

### 5.1 The refusal manifest

`tests/frontend/refusal/manifest.tsv` carries one row per parser-reachable
refused form, **67 rows**. Columns:

```text
row  kind  construct  file  line  col  twin  twin_tag
```

Each snippet lives at `tests/frontend/refusal/<row>.c.i`, begins with exactly
one marker line `# 1 "refusal/<row>.c"`, and puts the refused construct on the
next line, so the expected `file` is `refusal/<row>.c` and the expected `line`
is 1. The expected `col` is the 1-based start column of the refused node.
`kind` is `unsupportedConstruct` or `typeError`; `construct` is the outermost
Cabs constructor of the refused node, or the named resolver for a type or
inference failure.

The rows and the construct each names, with the ten further rows named
after the table:

| row | kind | construct | refused form |
| --- | --- | --- | --- |
| `for` | `unsupportedConstruct` | `CabsSfor` | `for (;;)`, no condition |
| `break` | `unsupportedConstruct` | `CabsSbreak` | `break` statement |
| `continue` | `unsupportedConstruct` | `CabsScontinue` | `continue` statement |
| `static-assert` | `typeError` | `Declaration_static_assert` | false constant assertion |
| `static-assert-nonconst` | `typeError` | `Declaration_static_assert` | non-constant assertion |
| `shadow-block` | `typeError` | `inferProgram` | block declaration shadowing a visible name |
| `empty-decl` | `unsupportedConstruct` | `Declaration_base` | declaration with an empty declarator list |
| `struct-type` | `unsupportedConstruct` | `TSpec_struct` | `struct` type specifier outside the registry |
| `union-type` | `unsupportedConstruct` | `TSpec_union` | `union` type specifier |
| `short-type` | `unsupportedConstruct` | `TSpec_short` | `short` type specifier |
| `float-type` | `unsupportedConstruct` | `TSpec_float` | `float` type specifier |
| `double-type` | `unsupportedConstruct` | `TSpec_double` | `double` type specifier |
| `as-type` | `unsupportedConstruct` | `AS_type` | alignment specifier with a type name |
| `as-expr` | `unsupportedConstruct` | `AS_expr` | alignment specifier with an expression |
| `attrs-funcdef` | `unsupportedConstruct` | `Attrs` | attribute list on a translated declaration |
| `array-decl` | `unsupportedConstruct` | `DDecl_array` | array parameter |
| `paren-decl` | `unsupportedConstruct` | `DDecl_declarator` | parenthesised named declarator |
| `ptr-depth2` | `unsupportedConstruct` | `PDecl` | second pointer level |
| `unnamed-param` | `unsupportedConstruct` | `PDeclaration_abs_decl` | unnamed parameter in a definition |
| `variadic` | `unsupportedConstruct` | `Params` | variadic parameter list |
| `unprototyped` | `unsupportedConstruct` | `Params` | unprototyped parameter list |
| `file-object` | `unsupportedConstruct` | `Declaration_base` | file-scope object definition |
| `postincr` | `unsupportedConstruct` | `CabsEpostincr` | post-increment in an excluded value-position context (`y && y++`) |
| `postdecr` | `unsupportedConstruct` | `CabsEpostdecr` | post-decrement in value position |
| `preincr` | `unsupportedConstruct` | `CabsEpreincr` | pre-increment in value position |
| `predecr` | `unsupportedConstruct` | `CabsEpredecr` | pre-decrement in value position |
| `memberof` | `unsupportedConstruct` | `CabsEmemberof` | dot member access on an object |
| `indirection` | `unsupportedConstruct` | `CabsIndirection` | pointer indirection |
| `bitwise-not` | `unsupportedConstruct` | `CabsBnot` | bitwise negation |
| `address-nonsubscript` | `unsupportedConstruct` | `CabsAddress` | address-of a non-subscript, non-field operand |
| `sizeof-type` | `unsupportedConstruct` | `CabsEsizeof_type` | `sizeof(void)` |
| `alignof` | `unsupportedConstruct` | `CabsEalignof` | `_Alignof(void)` |
| `offsetof` | `unsupportedConstruct` | `CabsEoffsetof` | `offsetof` of a non-struct base |
| `string-literal` | `unsupportedConstruct` | `CabsEstring` | string literal in expression position |
| `char-const` | `unsupportedConstruct` | `CabsCharacter_const` | multi-character character constant |
| `int-suffix` | `unsupportedConstruct` | `CabsEconst` | suffixed integer literal |
| `int-octal` | `unsupportedConstruct` | `CabsEconst` | octal integer literal |
| `comma-expr` | `unsupportedConstruct` | `CabsEcomma` | comma expression |
| `assign-expr` | `unsupportedConstruct` | `CabsEassign` | assignment outside a statement shape |
| `call-expr` | `unsupportedConstruct` | `CabsEcall` | call outside a statement shape |
| `unknown-typedef` | `typeError` | `TSpec_name` | use of an undeclared typedef name |
| `opaque-typedef` | `typeError` | `TSpec_name` | use of an opaque typedef name |
| `cast-int-to-pointer` | `typeError` | `inferProgram` | nonzero integer-to-pointer cast |
| `assign-pointer-to-int` | `typeError` | `inferProgram` | pointer-to-integer assignment |
| `char-type` | `unsupportedConstruct` | `TSpec_char` | plain `char` |
| `sc-auto` | `unsupportedConstruct` | `SC_auto` | `auto` storage class |
| `sc-register` | `unsupportedConstruct` | `SC_register` | `register` storage class |
| `sc-thread-local` | `unsupportedConstruct` | `SC_Thread_local` | `_Thread_local` storage class |
| `fs-inline` | `unsupportedConstruct` | `FS_inline` | `inline` function specifier |
| `fs-noreturn` | `unsupportedConstruct` | `FS_Noreturn` | `_Noreturn` function specifier |
| `init-list` | `unsupportedConstruct` | `Init_list` | scalar braced list with several elements |
| `assert-expr` | `unsupportedConstruct` | `CabsEassert` | `assert` expression |
| `block-typedef` | `unsupportedConstruct` | `SC_typedef` | block-scope `typedef` declaration |
| `block-extern` | `unsupportedConstruct` | `SC_extern` | block-scope `extern` declaration |
| `block-static` | `unsupportedConstruct` | `SC_static` | block-scope `static` declaration |
| `struct-definition` | `unsupportedConstruct` | `TSpec_struct` | named field-list struct definition |
| `anonymous-struct` | `unsupportedConstruct` | `TSpec_struct` | anonymous struct definition |

Ten further rows, `preincr-stmt`, `preincr-for`, `postdecr-for`,
`predecr-stmt`, `predecr-for`, `for-update-assign`, `for-update-add`,
`for-update-sub`, `for-init-compound` and `for-decl`, pin the refused
statement, `for`-initializer and `for`-update positions. The statement position
reports the increment or decrement constructor; a `for` clause reports the
`for` statement's own constructor name, the same construct as the `for` row
above.

The three `inferProgram` rows are failures of the source typing rather than of
the mapping: a nonzero integer-to-pointer cast, a pointer-to-integer assignment
and a shadowing block declaration are all outside the source subset's
conversions or freshness discipline, so they reach the checker and are reported
as inference failures at the enclosing function's `Loc`, with the inference
message as detail. The `TSpec_name` rows are type-resolution failures reported
at the type specifier's own `Loc`; the two `Declaration_static_assert` rows are
translation-time constant checks at the declaration statement's `Loc`.

### 5.2 Constructs the C3 parser cannot produce

The expression, statement, external-declaration and type-specifier matches are
exhaustive, and every branch names the Cabs constructor it refuses. A node the
C3 parser cannot currently produce is therefore still refused by name, and
`construct` is always the outermost constructor, never a generic string. This
covers, in addition to §5.1:

- statements `CabsSswitch`, `CabsSgoto`, `CabsSlabel`, `CabsScase`,
  `CabsSdefault`, `CabsSpar`, `CabsSasm`, `CabsScaseGNU`, `CabsSmarker`;
- constants `CabsFloating_const`;
- declarations `Declaration_attribute`, and the external declaration
  constructors `EDecl_magic`, `EDecl_funcCN`, `EDecl_lemmaCN`,
  `EDecl_predCN`, `EDecl_datatypeCN`, `EDecl_type_synCN`,
  `EDecl_fun_specCN`;
- type specifiers `TSpec_enum`, `TSpec_Complex`,
  `TSpec_Atomic`, `TSpec_typeof_expr`, `TSpec_typeof_type`, and the qualifier
  `Q_Atomic`;
- initializers and designators: `Desig_array` (the parser refuses it before the
  adapter); a `Desig_member` entry in a local array initializer reaches the
  adapter and is refused as `Init_list`, so the designator itself has no
  separate row;
- expressions `CabsEgeneric`, `CabsEcompound`,
  `CabsEva_start`, `CabsEva_copy`, `CabsEva_arg`, `CabsEva_end`,
  `CabsEprint_type`, `CabsEbmc_assume`, `CabsElabel_addressGNU`,
  `CabsEgcc_statement`, `CabsEcondGNU`, `CabsEbuiltinGNU`.

A parser-unreachable constructor has no refusal row: the parser refuses it
before `translateUnit` is entered, so a row would not exercise the adapter's
boundary. The exhaustive named matching is that boundary's cover, checked at
compile time by the match's completeness.

### 5.3 Refusal vocabulary

Every refusal carries a non-empty `detail` that names the shape and the reason
(for example `array declarator`, `pointer depth two or more`,
`plain or signed char is outside the source subset`,
`unknown typedef __cerbty_int32_t`). The detail is descriptive context and is
not asserted by a refusal row, except that the row requires it to be non-empty;
the `inferProgram` rows carry the inference message as that detail. The
asserted fields of a refusal row are kind, construct, file, line and column.

A refusal never carries a partial tree: the recursive translation returns
`Except.error` from the point of refusal, and the caller propagates it
unchanged. There is no fallback that drops a statement, substitutes a default,
or truncates a block.

### 5.4 Excluded structural forms: stable diagnostics and normalization

The excluded structural forms have one stable named diagnostic each and one
mechanical normalization rule. The translation-detail strings below are exact
and are asserted by the `--structural` rows and the subset rows; the parser
`_Atomic` rows assert kind, construct and position.

| excluded form | stable named diagnostic | mechanical normalization |
| --- | --- | --- |
| named struct definition `struct S { ... }` | `unsupportedConstruct` / `TSpec_struct` at the `struct` specifier; detail `struct definition is outside the admitted source subset` | delete the field-list definition from the imported source; supply `(size, align, accessed fields)` as a `LayoutRegistry` entry (`translateUnitWith`/`candidateProgram(s)`/`candidateProgramWithExtern`) and spell every use as a tag reference `struct S *` (a by-value struct object is refused as `Declaration_base` with detail `a struct-typed object declaration`) |
| anonymous struct `struct { ... }` | `unsupportedConstruct` / `TSpec_struct` at the `struct` specifier; detail `anonymous struct is outside the admitted source subset` | give the record a tag and register it as above, or rewrite the helper to use a registered tag pointer; no anonymous field-list definition is admitted |
| `_Atomic` qualifier or `_Atomic(T)` type | parser `ParseError` kind `unsupportedConstruct` / `Q_Atomic` (qualifier) or `TSpec_Atomic` (type `_Atomic(T)`); `Translate` also refuses a directly constructed `Q_Atomic`/`TSpec_Atomic` with the same construct names | drop `_Atomic` in single-thread helpers (`_Atomic T` → `T`, `_Atomic(T)` → `T`); atomicity and concurrency are not modelled and no atomic operation is admitted |
| pointer depth two or more (`T **p`, nested `PDecl`) | `unsupportedConstruct` / `PDecl` at the inner pointer; detail `pointer depth two or more` | flatten to one pointer level: use `T *p` with explicit address/index/offset operations or split into one-level pointer parameters; keep registry field types at depth ≤ 1 |
| dot member access (`base.f`, `&base.f`, `base.f++`, `base.f = ...`) | `unsupportedConstruct` / `CabsEmemberof` at the member expression; detail `dot member access is outside the admitted source subset` | rewrite to a pointer-to-registered-struct arrow form: declare or obtain `struct S *p` (pass the address of a local object at the call boundary), rewrite `p.f` → `p->f` and `&p.f` → `&p->f`; the registry supplies the field offset and type |

Existing retained exclusions keep their base names and positions: `break`,
`continue`, `switch`, `goto`, non-argument `CabsEstring`, designators, array
parameters, file-scope objects, general member forms, unregistered fields or
structs, size-mismatched layouts and the pre-form inc/dec positions. For a
value-position post-increment the excluded contexts and their exact details are
in §4.3: loop condition `post-increment in a loop condition (while/do/for) is
outside the admitted expression subset`; short-circuit right operand
`post-increment in a short-circuit right operand (&&/||) is outside the admitted
expression subset`; conditional arm `post-increment in a conditional arm (?:) is
outside the admitted expression subset`; `sizeof` operand `post-increment in a
sizeof operand is outside the admitted expression subset`; nested lvalue
`post-increment nested in an lvalue subexpression is outside the admitted
expression subset`; static assertion condition `post-increment in a static
assertion condition is outside the admitted expression subset`; array size
`post-increment in an array size expression is outside the admitted expression
subset`. Their mechanical normalizations are to hoist the increment into an
explicit statement or temporary before the condition/expression, rewrite a
loop condition such as `while (i++ < n)` to an explicit old-value temporary and
update, replace `sizeof(i++)` by the type's size without the side effect, and
hoist the increment out of an lvalue subexpression into explicit statements.

## 6. Positions and the error taxonomy

### 6.1 The `Loc` convention

A Cabs node that carries a position carries it as `CerbLocation.Loc`. A
refusal reports the `Loc` of the node named by `construct`:

| `Loc` | reported triple |
| --- | --- |
| `.point p` | `(p.file, p.line, p.col)` |
| `.region b _ _` | `(b.file, b.line, b.col)` |
| `.regions ((b, _) :: _) _` | `(b.file, b.line, b.col)` |
| `.unknown` | `("", 0, 0)` |
| `.other` | `("", 0, 0)` |
| `.regions [] _` | `("", 0, 0)` |

The empty file, line 0 and column 0 are the documented **unknown triple**. A
node that has no position of its own reports the nearest enclosing position the
adapter holds:

- a non-empty `Attrs` reports the enclosing declaration's or statement's
  `Loc`;
- a call's attribute list reports the call's `Loc`;
- a cast's `type_name` refusal reports the cast's `Loc`;
- a file-scope declaration has no `Loc` of its own, so a refusal of one of its
  parts reports the first declarator's `Loc`, or the unknown triple when the
  declarator list is empty;
- a block-scope `Declaration_static_assert` reports its declaration statement's
  `Loc`; a file-scope one reports the unknown triple, because an
  `external_declaration` carries no position;
- a missing `for` condition reports the `for` statement's `Loc`; a refused
  initializer or update expression reports that expression's `Loc`;
- an initializer-list refusal (`Init_list`) reports the list's own `Loc`.

Columns are 1-based and count characters from the start of the line as the
parser reports them; the `# 1 "..."` marker gives every refusal snippet line 1.

### 6.2 Error kinds

| kind | raised when | `construct` | position | detail |
| --- | --- | --- | --- | --- |
| `unsupportedConstruct` | a Cabs construct outside the admitted subset | the refused node's outermost constructor | that node's `Loc` | the refused shape and reason |
| `typeError` | a type-resolution failure | `TSpec_name` | the type specifier's `Loc` | `unknown typedef X` or `opaque typedef X: reason` |
| `typeError` | an inference failure | `inferProgram` | the enclosing function definition's `Loc` | the exact `Except String` message from `inferProgram` |
| `typeError` | a false or non-constant static assertion | `Declaration_static_assert` | the declaration statement's `Loc` (block) or the unknown triple (file scope) | the constant-evaluation reason |
| `malformedUnit` | the emitted term fails the source checker | `checkProgram` | the first function definition's `Loc`, or the unknown triple with no functions | `inferred program does not pass checkProgram` |

`malformedUnit` is the invariant guard on the checker: inference succeeded but
`checkProgram` returned false. Under the current inference it should be
unreachable; it is documented as a guard on the authority rather than as a
tested scenario, and no row pins it.

### 6.3 Inference positions are function-wide

An inference failure is located by re-running `inferFunc` per function under
`sigsOf` after `inferProgram` has failed, and reporting the first function
whose inference fails. The position carried by a `typeError` with construct
`inferProgram` is therefore **the enclosing function definition's `Loc`, not
the offending expression's**. This is a deliberate limitation: the source
layer's inference returns a message without an expression position, and the
adapter does not re-implement the typing to recover one. The detail is the
inference message, so the failing operation is still named, but the position is
the function. If no function localises the failure, the position is the unknown
triple and the detail is the original message.

Inference failures are not mapped to `unsupportedConstruct`: the form is inside
the adapter's mapping, and the source typing is the authority that rejects it.
The manifest rows for integer/pointer mixing and for a shadowing block
declaration are exactly this case.

## 7. Trust boundary

The adapter is **tested, not proved**. It adds no theorem, axiom or `sorry`,
and it changes no existing theorem. The trust split is:

**What is checked.** `checkProgram` is the kernel-decidable authority over the
emitted term, and `translateUnit` returns a `Program` only when that checker
accepts it. The emitted term is additionally compared, by a computed test fact
in the harness, with the kernel value of
`Sealean.C.Source.Program.shippedProgram` — the exact term the shipped
theorems are about.

**How the comparison is made.** `shippedProgram` is bound by the
`sourceProgram` command with `addDecl` and no compiler IR, so a direct
reference from an executable test panics and `#eval` fails the same way. A
driver-local command reads `getConstInfo ``shippedProgram`, takes
`.defnInfo.value` verbatim, and adds it with `Lean.addAndCompile` as
`Sealean.C.Frontend.Check.shippedProgramValue`. The comparison is `==` between
the translated `Program` and that compiled copy. The copy is the unchanged
kernel value, not a re-elaboration or a paraphrase, so **no digest is recorded
for it**; a digest would check a different object from the one the theorems
are about. If the comparison disagrees, the run fails rather than adjusting
either side.

**What is not claimed.** The equality is a driver `Bool` result, not a new
theorem about every input. The oracle fixture under `tests/frontend/oracle/`
is a development reference for the differential; the adapter is the delivery
and the checker is the authority. The `.i` unit is produced by the C3
preprocessing vector; the adapter implements no preprocessor. No compiler, ABI,
binary, exploit or reachability claim follows.

## 8. Rows and fixtures

### 8.1 Modes, rows and exit status

`tests/frontend/check.sh` builds the library modules and the staged decoder,
runs `tests/frontend/TranslateRun.lean`, prints one `PASS <row>` line per
passing row on stdout and one `FAIL <row>: <detail>` line per failing row on
stderr, and ends with `N passed, M failed`. It exits 0 when every selected row
passed, 1 on a row failure and 2 on a usage or setup error. It writes only its
temporary stage and `.lake`; it opens no tracked file for writing.

```sh
bash tests/frontend/check.sh            # every group
bash tests/frontend/check.sh --admit    # signature and admitted rows
bash tests/frontend/check.sh --unit     # the seven shipped-unit rows
bash tests/frontend/check.sh --refusals # the 67 refusal rows and their twins
bash tests/frontend/check.sh --controls # the three mutation controls
bash tests/frontend/check.sh --subset   # the 28 subset admitted/refused rows
bash tests/frontend/check.sh --structural # the 12 structural-diagnostic rows
bash tests/frontend/check.sh --docs     # the page-completeness row
bash tests/frontend/check.sh --directives # the 23 directive rows and their refusals
```

The harness needs only Lean and the staged decoder. It does not need gcc, the
Cerberus runtime, the oracle binary, the network or a model. The row-level
record of these rows is `tests/frontend/frontend.contract.md`; this page records
the mapping and the boundary the rows check.

In this section and §9, a path beginning with `units/`, `oracle/` or `refusal/`
is relative to `tests/frontend/`; a path beginning with `tests/`, `c/`, `docs/`,
`Sealean/` or `tools/` is relative to the repository root.

### 8.2 The admit rows

- `admit-signature` parses `units/signature.c.i` and requires
  `f : void → []` and `g : u64 → [(p, ptr u8), (n, u64)]`, in that declaration
  order, with `checkProgram` true. `uint8_t` resolves through the snippet's own
  `typedef unsigned char` and `uint64_t` through
  `typedef unsigned long long`.
- `admit-admitted` parses `units/admitted.c.i`, requires `checkProgram` true,
  and requires the translated `Program` to equal an expected `Program` literal.
  The snippet exercises the admitted spellings and forms the shipped unit does
  not: `uint8_t`, `uint32_t`, `uint64_t`, `int32_t`, `int64_t`, `long`, a
  hexadecimal literal, a cast, `&a[1]`, a pointer index read and write, `+=`, a
  conditional, shifts, logical not and unary minus, `do`/`while`, `if`/`else`,
  call-with-destination, and a declaration without an initializer. Because
  locations are not part of `Program`, the expected literal is location-free. A
  mapping that silently narrows the set fails this row. The `void sink` body in
  the expected literal is the normalized `.ret none`.

### 8.3 The shipped-unit rows

The unit is `units/json_parser.c.i`, the preprocessed `c/json_parser.c`. Its
decoded oracle Cabs is `oracle/json_parser.cabs.json`. Seven rows:

1. `unit-cabs` — `compareTranslationUnit` of the parser's Cabs and the decoded
   oracle Cabs returns `ok`; the two are structurally equal. This is the
   precondition that makes the next comparison meaningful.
2. `unit-translate` — translating the parser's Cabs and the decoded oracle
   Cabs both succeed and yield the same `Program`.
3. `unit-shipped` — the translated `Program` equals
   `Sealean.C.Frontend.Check.shippedProgramValue`, the compiled copy of
   `shippedProgram`'s unchanged `.defnInfo.value`.
4. `unit-check` — `checkProgram` is true for the translated `Program`.
5. `unit-signatures` — the translated signatures equal the pinned list, in
   definition order, and each pinned signature has a matching line in
   `c/json_parser.c` under the row's own spelling rule (a leading `static`
   stripped, the return spelling and name at the line's start, every
   parameter's spelling and name contained on that line). The nine signatures:

   ```text
   scan_string   : u64 -> [(p, ptr u8), (start, u64), (n, u64)]
   literal       : u64 -> [(p, ptr u8), (i, u64), (n, u64)]
   scan_number   : u64 -> [(data, ptr u8), (n, u64), (i, u64)]
   rfc_number    : u64 -> [(data, ptr u8), (i, u64), (n, u64)]
   scan_token    : u64 -> [(p, ptr u8), (i, u64), (n, u64)]
   grammar_step  : u64 -> [(st, u64), (tag, u64)]
   json_lex      : u64 -> [(data, ptr u8), (n, u64), (tape, ptr u64), (cap, u64)]
   json_machine  : u64 -> [(tape, ptr u64), (count, u64)]
   json_parse    : u64 -> [(data, ptr u8), (n, u64), (tape, ptr u64), (cap, u64)]
   ```

6. `unit-census` — the `SExpr`/`SStmt` constructor histogram of the translated
   program equals the pinned list, in first-appearance order:
   `seq 72, decl 17, arith 206, var 554, num 450, loop 5, land 90, cmp 218,
   ite 82, index 134, assign 80, lor 38, ret 23, skip 33, un 3, call 10,
   cond 1`. This is a change detector pinned to the first passing run; the
   independent guarantee is the equality with the compiled copy, not the
   histogram.
7. `fixtures-readonly` — the checked-in `units/json_parser.c.i` and
   `oracle/json_parser.cabs.json` bytes read at run time equal the bytes
   embedded in the driver at build time, before the rows run, and re-reading
   them after the rows shows no change. This row is a fixture control, not a
   translation outcome.

### 8.4 The refusal rows and the twin rule

There are 67 refusal rows. The row set grew by two in the subset extension:
`struct-definition` (`struct S { int x; } v;`) and `anonymous-struct`
(`struct { int x; } v;`) pin the named and anonymous field-list definitions as
`TSpec_struct` at the `struct` specifier, with their exact details asserted by
the `--structural` group and the structural-diagnostics contract F13. The
earlier growth from 56 rows kept the rejected statement and `for`-clause
positions (`preincr-stmt`, `preincr-for`, `postdecr-for`, `predecr-stmt`,
`predecr-for`, `for-update-assign`, `for-update-add`, `for-update-sub`,
`for-init-compound`, `for-decl`), `static-assert-nonconst`, `shadow-block`, the
removed `memberofptr`/`nested-decl`/`sizeof-expr` rows, and the twelve
additions and three removals of that boundary move. `for` keeps the
condition-less snippet; `static-assert` is a false constant assertion and
`static-assert-nonconst` a non-constant one; `array-decl` is an array parameter;
the post-increment row's snippet is now the excluded short-circuit right operand
`x = y && y++;` (still construct `CabsEpostincr`), and the post-decrement row
stays a value-position refusal; the four pre-form inc/dec rows pin the statement
and `for`-clause positions; `sizeof-type`, `alignof` and `char-const` are refused
operands; `init-list` is a scalar list with several elements (the parser refuses
an array designator before the adapter); and `cast-int-to-pointer` is a nonzero
cast `p = (unsigned long *)1;` that stays a `typeError` while the zero null cast
is admitted. Each row
requires, in order:

1. the snippet parses;
2. `translateUnit` returns exactly the manifest's kind, construct, file, line
   and column, with a non-empty detail;
3. the row's twin parses, translates, passes `checkProgram`, and defines the
   function named by the manifest's `twin_tag`.

Printing is `PASS refuse <row>` (the driver prefixes the manifest row name with
`refuse `). The row's twin is an **affirmative control**: it is an admitted
near-miss unit that exercises the shape the refusal is adjacent to, so a
refusal that fired for the wrong reason cannot pass alongside a twin that does
not translate. The twin pool is six snippets:

| twin | file | admitted shape |
| --- | --- | --- |
| `loop` | `refusal/twin/loop.c.i` | `void loop(void) { }` |
| `decl` | `refusal/twin/decl.c.i` | `void decl(void) { int x; }` |
| `assign` | `refusal/twin/assign.c.i` | `void assign(void) { int x; x = 1; }` |
| `index` | `refusal/twin/index.c.i` | a pointer index read |
| `arith` | `refusal/twin/arith.c.i` | `x = 1 + 2;` |
| `call` | `refusal/twin/call.c.i` | a call statement |

The `twin` column in the manifest selects the file; `twin_tag` names the
function the row requires in the twin's emitted program. The twins are
validated only through the harness, not against the oracle Cabs.

### 8.5 Mutation controls

`--controls` runs three rows:

- `negative-literal` rewrites the first decimal integer constant in the
  decoded oracle Cabs and nothing else, requires the perturbed text to differ
  from the original, requires the perturbed unit to translate, requires
  `checkProgram` true, and requires the perturbed `Program` to differ from
  `Sealean.C.Frontend.Check.shippedProgramValue`. The same run shows the
  perturbation changed the input.
- `negative-annotation` builds a `Program` whose literal `0` is annotated
  `.long` even though `numTy 0` is `.int`, and requires `checkProgram` to
  return false. This shows the checker reads annotations rather than trusting
  them.
- `negative-comparator` requires `compareTranslationUnit` on the perturbed
  Cabs against the original to return an error with a non-empty detail. This
  shows the differential is sensitive to the perturbation.

### 8.6 The docs row

`--docs` runs `docs-page`, which requires 84 tokens of this page, each
literally: the 48 distinct `construct` values of
`tests/frontend/refusal/manifest.tsv` in row order, the 27 C spellings (the 19
specifier spellings of §2.1 and the 8 fixed-width typedef names of §2.4), and
the 9 `STy` names of §2.2. The row also runs an in-memory control: it deletes
the first occurrence of the `for` row's construct token from the page text and
requires exactly that token to be reported missing, so a matcher that finds
nothing cannot pass.

The row does not compare the page's refusal-row count or its table membership;
those counts are kept by review rather than asserted by the row.

### 8.7 Manifests and pinned digests

The checked-in fixtures and their pins:

| file | bytes | sha256 |
| --- | --- | --- |
| `units/json_parser.c.i` | 11,492 | `117f842af233faaf0cc3008e10240db28504ec40fc58ea5a2909063ff8631913` |
| `units/signature.c.i` | 163 | `1a90d28e9244ee6893724899394ba192aad58fe38f93c19cc8452cff4f4834c4` |
| `units/admitted.c.i` | 897 | `89063c6aa4653e63d6aeb80d39b2d29eea0993e83e59592cd03233cd3be0ea98` |
| `oracle/json_parser.cabs.json` | 1,155,455 | `0a471777631d7a204cfd78f6a43e0101b5ee54c3b8b8c4fc95dd9f33cb3864ee` |

The oracle fixture's schema is `cabs-json/tunit/v1` and its decoder driver
identity is `cerberus-lean@77229f8463f27c86b9ed1fa8d9cfbd8888b7d070`. Both
manifests record the host-independent cpp vector text rather than an absolute
host path:

```text
units/manifest.tsv:   unit  source  bytes  sha256  cpp
oracle/manifest.tsv:  unit  fixture  bytes  sha256  cpp  driver  schema
```

The unit manifest also records the handwritten `signature` fixture with `cpp`
spelling `handwritten`. `units/admitted.c.i` has no manifest row: its pin is
recorded both in the `Pinned values` list of `tests/frontend/README.md` and in
the table above, whose byte count and sha256 are its second record. The
`fixtures-readonly` row (§8.3) compares only `units/json_parser.c.i` and
`oracle/json_parser.cabs.json` with the bytes embedded in the driver at build
time, so the `signature` and `admitted` digests rest on their recorded pins
rather than on that row. The refusal manifest's columns are §5.1.

`units/json_parser.c.i` is regenerated by running the C3 cpp vector on
`c/json_parser.c` in the oracle staging layout; `units/signature.c.i` and
`units/admitted.c.i` are checked-in snippets that this vector does not produce.
The oracle fixture is regenerated by running the built OCaml driver, never by
editing `tools/cerberus_oracle`, and compacting its output by stripping
line-leading whitespace and joining with one trailing newline. Both recipes and
their acceptance digests are recorded in `tests/frontend/README.md`, which
refers to `docs/planning/lean-c-parser.md` §2.1 and
`docs/planning/cerberus-oracle.md` §3–4. Regeneration is **not a gate**: it
needs the oracle binary, the gcc wrapper and the runtime, and neither
`lake build` nor `check.sh` runs it.

### 8.8 The subset rows

`--subset` reads `tests/frontend/subset/manifest.tsv` and runs its 28 rows:
19 admit rows comparing the whole emitted `Program` and 9 refusal rows
checking the kind, construct, file, line and column. The admit rows are
`string-arg`, `return-call`, `return-call-extern`, `return-call-malloc`,
`return-call-void`, `return-call-string`, `postincr-assign`, `postincr-decl`,
`postincr-if`, `postincr-index`, `postincr-return`, `postincr-pointer`,
`postincr-field`, `null-ptr`, `null-cmp`, `null-cond`, `null-arg`,
`null-return` and `helper` (their fixtures are under `tests/frontend/subset/`;
`postincr-field` and `helper` exercise a registered `struct map_range` field,
and `helper` also lowers `malloc`/`free` calls). The refusal rows are
`string-arg-unsound`, `string-arg-undefined`, `return-call-undefined`,
`postincr-loop-cond`, `postincr-for-cond`, `postincr-short-circuit`,
`postincr-conditional-arm`, `postincr-sizeof` and `postincr-nested-lvalue`.
The type-error rows pin `inferProgram` at the caller's definition, and the
post-increment exclusion rows pin `unsupportedConstruct CabsEpostincr` with the
exact context detail of §4.3/§5.4. F7 in
`tests/frontend/frontend.contract.md` is the row-level contract.

### 8.9 The structural rows

`--structural` runs 12 rows over the exact-detail diagnostics of §5.4 and the
preserved registry details. The translation rows are `struct-definition`
(`TSpec_struct`, `struct definition is outside the admitted source subset`),
`anonymous-struct` (`TSpec_struct`, `anonymous struct is outside the admitted
source subset`), `memberof-statement`, `memberof-address` and
`memberof-postincr` (`CabsEmemberof`, `dot member access is outside the admitted
source subset`), `pointer-depth` (`PDecl`, `pointer depth two or more`),
`struct-tag-unknown` (`TSpec_struct`, `struct tag S is outside the layout
registry`), `struct-object` (`Declaration_base`, `a struct-typed object
declaration`), and `atomic-qual-translate`/`atomic-type-translate` (directly
constructed `Q_Atomic`/`TSpec_Atomic` with non-empty detail). The two parser
rows `atomic-qual-parse` and `atomic-type-parse` pin `ParseError` kind
`unsupportedConstruct` with construct `Q_Atomic`/`TSpec_Atomic` on the existing
`tests/parser/refusal/atomic-qual.c.i` and `atomic-type.c.i` fixtures. F7b of
`tests/frontend/frontend.contract.md` records the rows; the pinned F13 contract
is `tests/frontend/structural-diagnostics/structural-diagnostics.contract.md`.

## 9. Limits

- **Inference positions are function-wide.** A `typeError` with construct
  `inferProgram` carries the enclosing function definition's `Loc`, not the
  offending expression's (§6.3).
- **The equality with the shipped program is a computed test fact**, not a
  theorem over every input, and it is against a compiled copy of the kernel
  value rather than against a digest or a re-elaboration (§7).
- **The adapter is tested, not proved.** No new theorem, axiom or `sorry` is
  introduced; `checkProgram` supplies the kernel-checked verdict over the
  emitted term.
- **The `.i` unit and the oracle fixture are environment products.** Their
  digests pin the environment as much as the source; a regeneration that moves
  either digest means a different environment or source revision and must be
  reported rather than refreshed.
- **The pretty JSON digest was not retained.** The oracle manifest pins the
  compact fixture's bytes and sha256 only, so the whitespace-only compaction
  cannot be re-checked against a retained pretty file. Provenance rests on the
  compact digest, the recorded cpp vector and the driver identity.
- **The oracle fixture is a development reference.** It is read-only at every
  stage and is not the delivery; the adapter and the checker are.
- **Twins are validated through the harness, not the oracle.** A twin proves
  the admitted shape translates and checks; it does not compare the twin's
  Cabs with an oracle fixture.
- **Pre-increment and pre-decrement are refused in update positions.**
  `CabsEpreincr` is parser-admitted but occurs in the shipped fixtures only
  as a nested value expression (22 per btree fixture, 66 total), which the
  adapter refuses in value position; it has no statement or `for`-clause
  occurrence, so the adapter refuses it there too. `CabsEpredecr` is absent
  from every fixture and is refused in every adapter position. The parser's
  focused rows and the position-refusal rows are their evidence.
  **Post-decrement is admitted only in statement position.** The shipped
  fixtures contain three post-decrement statements and no post-decrement in
  a `for` update; the adapter refuses `i--` in a `for` clause by the `for`
  statement's constructor name.
- **A `for` initializer admits only a plain assignment and an update only
  post-increments.** A compound assignment, a plain assignment in the update
  and a declaration initializer are refused by the `for` statement's
  constructor name. Every unit `for` clause uses a plain-assignment
  initializer and a single post-increment update: the eight decoded-fixture
  clauses and the tracked Pillow projections' clauses agree. The
  comma-separated update is admitted by §4.1 and exercised by the newuidmap
  grammar fixtures.
- **The census is a change detector.** The node histogram is pinned to the
  first passing run and detects drift; it is not an independent semantic
  guarantee. The guarantee is the equality with the compiled copy.
- **Name distinctness is only partly a translation outcome.** A block
  declaration that shadows a visible name is refused by `freshDecls` as a
  `typeError` with construct `inferProgram`; duplicate parameter names and
  duplicate top-level locals are preserved and checked for types only, and
  `wellFormed` is not run by `translateUnit`.
- **Struct layout is the registry's accessed-field projection.** A struct tag
  resolves only through `structInfo`; a tag outside it, a struct definition, an
  anonymous struct, a field outside the accessed projection and a struct-typed
  object are refused. Arrow member access on a pointer to a registered struct
  is the admitted registry-backed `.fieldLoad` for loads, `.field` for field
  lvalues and stores, and `.addrOfField` for `&p->f`; field compound assignment,
  statement-position post-increment/post-decrement and the `for`-clause
  post-increment update are admitted on an integral field only, with
  pointer-typed field updates refused by the pointer-compound rule. The
  focused harness `tests/frontend/field-store/` exercises these forms; the
  adapter remains tested rather than proved. Dotted access, array-field decay
  and struct definitions remain refused. No general layout function is added.
- **Arrays are local objects only.** A local array declarator is one
  dimension with a positive constant length; array parameters, file-scope
  arrays, multi-dimensional arrays and qualified, attributed or `static` array
  declarators remain refused, and the initializer rules are the scalar and
  integral-element lists of §4.2.
- **String storage is the call-argument storage.** A string literal is lowered
  to a fresh local byte array only as an argument of a call (program, library,
  extern-registry, call-destination, hoisted `if`-condition or return call, §4.3);
  in every other expression position it is refused as `CabsEstring`, and the
  only position the adapter ignores is a static assertion's message (§3.1,
  §4.5). Soundness is enforced by the source typing: a pointer parameter or
  `LibAssignable.objPtr` accepts the `&name[0]` argument, while an integer or
  non-pointer parameter is a `typeError` (`inferProgram`) at the caller's
  definition.
- **Null-pointer constants are zero-only.** A null pointer constant is the
  integer constant zero in `.int` type or a cast of one to a pointer type
  (`isNullConst`), admitted as a pointer initializer, assignment, return,
  program/library call argument, explicit `(T *)0`/`(void *)0` cast, conditional
  arm and `==`/`!=` comparison with a pointer (lowered to pointer truthiness).
  Nonzero integer-to-pointer casts, pointer-to-integer conversions, relational
  pointer/null comparisons and pointer arithmetic on null remain refused; the
  source typing's `Castable`/`Assignable` relations are unchanged and
  `CastableExpr` admits the syntactic null cast. `castVal` converts `.int 0` to
  `.ptr 0 0` for a pointer destination and faults `invalidCast` for a nonzero
  integer-to-pointer conversion.
- **Value-position post-increment is admitted only in unconditionally evaluated
  contexts.** It is refused in loop conditions, short-circuit right operands,
  conditional arms, `sizeof` operands, nested lvalue subexpressions, static
  assertion conditions and array size expressions with the exact
  `CabsEpostincr` details of §4.3/§5.4; value-position post-decrement and the pre
  forms remain refused. The lowering uses the existing `@post` declaration and
  `.assignOp` forms and adds no typed expression or statement constructor.
- **Return of a call is direct only.** Only a direct `return f(args);` to an
  identifier with empty call attributes is lowered; undefined or prototype-only
  program callees, non-identifier callees, nested calls and non-empty attributes
  remain refused (`CabsEcall` or `Attrs`), and calls in every other expression
  position stay refused. The emitted sequence uses existing `declUninit`,
  `call`/`externCall` and `ret` constructors with the `@ret:<callee>:<line>:<col>`
  temporary for a non-void result or call + `.ret none` for a void result.
- **Void fall-off is normalized, not modelled.** The adapter appends `.ret none`
  to a `void` body whose right spine does not already end in it; explicit
  `return;` bodies and non-void bodies are unchanged, and `Exec`/`Progress` keep
  faulting `fellOffEnd` at the body boundary. In C source, append `return;` or
  accept the implicit `.ret none`.
- **Excluded structural forms have exact diagnostics and mechanical
  normalizations.** Struct definitions/anonymous structs (`TSpec_struct`),
  `_Atomic` (`Q_Atomic`/`TSpec_Atomic`), pointer depth two (`PDecl`) and dot
  member access (`CabsEmemberof`) are refused with the stable details and
  normalization rules of §5.4; no general layout, atomic or concurrency model,
  or multi-level pointer form is added.
- **The shipped unit exercises less than the mapping.** `units/admitted.c.i`
  is the affirmative evidence for the admitted spellings and statement and
  expression forms the shipped unit does not use, and it is compared as a whole
  `Program` literal.
- **The pinned units do not exercise interleaved declaration kinds.** They
  declare their typedefs and prototypes before the first definition, so the
  file-order and environment rules of §1 and §3 rest on the declaration walk's
  structure rather than on a row that interleaves a typedef or a prototype
  after a definition.
- **No compiler, ABI or binary claim** follows from any mapping or row. The
  LP64 data model is stated over `STy.target`, not over a machine.
