# C semantics and contracts

## 1. Scope and status

This document is the normative description of the C subset Sealean models and
of the contract language stated over it. It is not a compiler description and
it makes no claim about generated code, LLVM, a C compiler, or machine
instructions. The deliverable is the semantic surface a C contract is written
against: a value and memory model, an operational semantics for statements, a
fault vocabulary, and pre/post predicates with a satisfaction relation.

The model is Lean, with no dependencies. `Sealean/Checks.lean` pins the
executable facts and the axiom reports; the modules under `Sealean/Examples/`
are worked, kernel-checked contracts. Where this document and a Lean definition
differ, the Lean definition is the implementable form and this document is the
intent; a disagreement is resolved by amending both in one change.

The model is a subset of C11 as a C programmer would read it, with the semantic
centre taken from CompCert's Clight. It is not ISO C: the differences are
listed in section 8, and every one of them narrows the modelled language or
replaces an indeterminate result with a named fault.

## 2. What is borrowed, and from where

[CertiRocq](https://zoep.github.io/blog/2026/12/04/certirocq-verified-compiler/)
compiles Rocq programs to C and proves that the generated C returns a memory
layout of the source value, unless the garbage collector aborts. Its C target is
**Clight**, the C-like intermediate language of
[CompCert](https://compcert.org/), whose memory model is CompCert's.

We need the meaning of that C, not the compiler theorem. The relevant layer is
therefore CompCert's `cfrontend/Clight.v`, `common/Values.v`,
`common/Memdata.v` and `common/Memory.v`, not CertiRocq's pass pipeline. The
CertiRocq statement is still useful as a shape: it says a source value is
represented in memory by a `layout` relation, and it permits an abort only for
resource exhaustion. Sealean keeps the C-side half of that idea (values are
canonical words and pointers; memory representation is explicit) and drops the
source-language half, because there is no source language to compile.

That borrow is conceptual: Sealean imports no Clight AST and contains no
C-to-Clight compiler. The admitted-C readers (`Sealean/C/Frontend.lean`,
`Sealean/C/Source/Program.lean`, and the named candidate and pinned-slice
readers in `Sealean/C/Source/Candidate.lean` and
`Sealean/C/Source/PinnedSlice.lean`) parse pinned bytes into
`Sealean.C.Source`; each reader is a named trust boundary.

| Concept | CompCert origin | Sealean module |
| --- | --- | --- |
| Values | `Values.val`: `Vundef`, `Vint`, `Vlong`, `Vptr` | `Core/Val.lean` |
| Memory cells | `Memdata.memval`: `Undef`, `Byte`, `Fragment` | `Core/Mem.lean` (`MemVal`) |
| Encoding/decoding | `Memdata.encode_val`, `decode_val` | `Core/Mem.lean` (`Chunk.encode`, `Chunk.decode`) |
| Blocks and heaps | `Memory.mem`: contents, access, `nextblock` | `Core/Mem.lean` (`Alloc`, `Mem`) |
| Load/store | `Mem.load`, `Mem.store`, `valid_access` | `Core/Mem.lean` (`Mem.load`, `Mem.store`) |
| Allocation | `Mem.alloc`, `Mem.free` | `Core/Mem.lean` (`Mem.alloc`, `Mem.free`) |
| Pure expressions | Clight `expr`, `eval_expr` | `Core/Expr.lean`, `Semantics/Eval.lean` |
| Effects in statements | Clight `statement`, `state`, continuations | `Core/Stmt.lean`, `Semantics/Step.lean` |
| Local environment | Clight `temp_env` / `fn_vars` | `Core/Val.lean` (`Env`) |

The parts of CertiRocq we deliberately do not take are its ANF and λ_ANF
pipeline, closure conversion, garbage collector, and the end-to-end
compiler-correctness theorem. They answer "does the generated code compute the
source program"; this repository asks "what does a C statement do, and what may
a contract promise about it".

## 3. Values and types

Types (`Core/Ty.lean`) are `void`, `bool`, the fixed-width unsigned and signed
integers `u8`…`u64` and `i8`…`i64`, pointers, arrays of known length, and a
`struct` carrying the size and alignment a front end computed. A struct field is
an lvalue: `field` carries the byte offset the front end computed for it and the
field's type, so field access needs no layout function in the model. There are
no floats and no variable-length arrays.

A value (`Core/Val.lean`) is one of:

```lean
inductive Val where
  | undef
  | int (v : Int)
  | ptr (b : Block) (o : Offset)
```

`Val.int` is canonical: `0 ≤ v < 2^width`, with the width taken from the C type
of the expression. Signedness is a property of the type, not the value, exactly
as the two's-complement representation separates the word from its
interpretation. `ptr b o` is a block identity and a byte offset; a null pointer
is `ptr 0 0`, and block `0` is never allocated. This replaces CompCert's
`Vint`/`Vlong` split with one constructor plus a width, and drops the float
constructors.

`Val.undef` is not the same as uninitialized memory. It is produced when bytes
are read as a type they were not stored as (a pointer read from bytes, an
integer read from pointer fragments). CompCert represents the same situation
with `Vundef`. Any operation that needs a concrete value rejects `undef` with
`Fault.undefinedValue`; a byte load of uninitialized memory is a separate,
earlier fault (section 4).

Arithmetic is performed at the expression's C type:

- unsigned `+`, `-`, `*`, `<<` wrap modulo `2^width`;
- signed `+`, `-`, `*`, `<<` fault when the mathematical result is outside the
  signed range (`Fault.signedOverflow`);
- `/` and `%` fault on a zero divisor, and signed `min / -1` faults;
- a shift count outside `[0, width)` faults;
- `&`, `|`, `^`, `~` act on the canonical word;
- comparisons produce `0` or `1`; signed ordering interprets the word as
  signed, unsigned ordering does not.

This is narrower than CompCert's total `Val` operations, which wrap and let a
later source-level argument establish that the wrap is observable only for
undefined programs. A contract-oriented model can be stricter: the fault is
where the obligation is, and a contract that needs a signed operation promises
its range.

The source layer (`Sealean/C/Source/Syntax.lean`) narrows this vocabulary to
the C types a checked translation unit uses. Its `STy` has `void`, `u8`, `u32`,
`u64`, `int`, `long`, one pointer level, and the two aggregate types a struct
field or a fixed-length array needs:

- `array t n` is `n` objects of type `t`. Its target type is `Ty.array`, its
  size is `STy.sizeOf t * n` and its alignment is `STy.alignOf t`.
- `struct name size align` is a named struct with the size and alignment its
  declaration recorded. Its target is `Ty.struct`, and its size and alignment
  are the recorded ones.

`STy.sizeOf` and `STy.alignOf` are the target's layout functions applied to the
type's target type. Neither aggregate is integral or a pointer, so neither
promotes, takes part in the usual arithmetic conversions, or has a scalar
chunk; the kernel checks that a chunk exists only for the scalar types.

The struct's *fields* are not part of the inductive: `STy.struct` carries no
field table, so the type stays a plain algebraic type with decidable equality.
The field table is the front-end layout registry
`LayoutRegistry := String → Option (Nat × Nat × List (String × Nat × STy))`
in `Sealean/C/Source/Typing.lean`. The shipped registry is
`shippedRegistry := structInfo`, and `structInfo : LayoutRegistry` is keyed by
the struct's name and holds the *accessed-field projection* of the pinned
size/offset tables (`docs/planning/wal-source-pin.md` §2,
`docs/planning/pillow-source-pin.md` §2) — the fields the admitted bodies
access, not the complete table. It
records `Wal` (size 144, align 8; `hdr` at 72 as a
`WalIndexHdr`, `szPage` at 56 as `u32`) and `WalIndexHdr` (size 48, align 4;
`bigEndCksum` at 13 as `u8`, `aFrameCksum` at 24 and `aSalt` at 32 as
`u32[2]`). Beside the WAL structs it records the Pillow JPEG decoder's
accessed fields (`docs/planning/pillow-source-pin.md` §2, §11):
`ImagingCodecStateInstance130` (size 88, align 8; `xsize` at 24 as `int`,
`bytes` at 52 as `int`, `buffer` at 64 as `u8 *`, `context` at 72 as
`void *`), `ImagingCodecStateInstance123` (size 80, align 8; the same four
fields with `buffer` at 56 and `context` at 64), `JPEGSTATE` (size 1080,
align 8; `cinfo` at 16 as a `jpeg_decompress_struct`) and
`jpeg_decompress_struct` (size 632, align 8; `output_width` at 136 as `u32`,
`output_components` at 148 as `int`). Beside the Pillow structs it records the
newuidmap slice's two entries: `passwd` (size 48, align 8; `pw_name` at 0 as
`u8 *`, `pw_uid` at 16 as `u32`), the host C library's LP64 `pwd.h` record,
and `map_range` (size 24, align 8; `upper` at 0, `lower` at 8 and `count` at
16, each `u64`), the pinned `lib/idmapping.h:14-18` declaration. Those offsets
rest on the LP64 widths `docs/planning/newuidmap-source-pin.md` §2 records.
The two codec-state keys carry a release
suffix because the registry is keyed by name and one C tag carries two pinned
layouts: each suffix names the release whose layout probe recorded the entry,
so the 13.0.0 and 12.3.0 forms are distinct keys rather than one entry
standing for both. The shipped table carries no `sync_sem_t` entry. A
registry is a plain value: `LayoutRegistry.extend base extra` layers `extra`
over `base`, so a supplied registry and the shipped one coexist without
editing the shipped table. Source typing, checking and inference accept a
supplied registry (the generic `*With` judgments, checkers and inference
functions, with the shipped wrappers as the default). The supported frontend
entry is `translateUnit`, which resolves struct tags, `offsetof`, static
assertions and array-size evaluation at `shippedRegistry`; the
supplied-registry frontend parameterization (`translateUnitWith` and its
internal helpers) is an implementation parameterization exercised by
`tests/layout/` and `tests/frontend/field-store/`, not a stable downstream
contract interface. Each field,
address, decay and `offsetof` rule consults the supplied registry entry and
requires it to pass `layoutOK`. `fieldOf?` is the lookup by struct and field
name, and `layoutOK` decides the registry's consistency: each field's offset
plus its size is within the struct's size, each offset meets the field's
alignment, and the struct's size is a multiple of its alignment. The
`layoutError?` diagnostic agrees with `layoutOK`: it is `none` exactly when the
layout is accepted, and otherwise names the struct and the first layout fault:
zero alignment, a size that is not a multiple of the alignment, an
out-of-bounds field (naming the field, offset and size), or a misaligned field
(naming the field, offset and alignment). Every field-access rule below
compares its node's `(fname, off, t)` against the supplied registry entry, so
the offset is the recorded one and not a number the reader chose; a supplied
`sync_sem_t` layout can therefore check a field-accessing slice without
editing `structInfo`.

A decimal literal is typed by value as
`int`, then `long` (`STy.numTy`); an unsuffixed hexadecimal literal follows C11
6.4.4.1 and takes the first of `int`, `unsigned int` (`u32`), `long`,
`unsigned long` (`u64`) that represents it (`STy.hexNumTy`). This is why
`0xFF000000` is `u32`, so a hexadecimal literal does not widen the checksum's
`&` and `<<` to 64 bits. `u32` still targets `Ty.u32` with rank 32, unsigned
and integral, so it promotes to itself and converts to `long` or `u64` in the
usual arithmetic conversions; the new aggregate constructors add no rank and no
conversion.

A character constant is a source-layer literal: the reader translates one
basic ASCII character or one standard escape sequence to the integer literal
that is its value (`'A'` is `65`, `'\n'` is `10`), and the resulting `.num`
node is typed `int` by the same rules as any other decimal literal. A
prefixed or multi-character constant has no translated form and is refused by
the adapter, so it never reaches the source syntax.

## 4. Memory

Memory (`Core/Mem.lean`) is CompCert's block model without physical addresses.

- `Block` is an allocation identity; `Alloc` has an extent, a per-byte cell,
  and a per-byte write permission.
- A cell (`MemVal`) is `undef`, a concrete `byte`, or a `frag v q i`: the
  `i`-th byte of the `q`-byte representation of `v`. Only a complete, matching
  fragment sequence decodes back to the pointer.
- `Chunk` is the access width and interpretation: `i8`…`u64` and `ptr`.
  `Chunk.encode` and `Chunk.decode` are `Memdata.encode_val`/`decode_val`
  restricted to these chunks. Integers are little-endian bytes; pointers are
  fragments in the pointer chunk.
- `Mem.alloc m size` returns `(m', b)` with a fresh `b = m.next`, an allocation
  of `size` undefined, writable bytes. Identities are never reused.
  `Mem.free` removes a block.
  Allocation and release are also extern kernels (`Sealean/Semantics/Alloc.lean`):
  `alloc(size)` requires `Mem.nextFresh` (the next identity is not null and no
  live block occupies it) and returns the base pointer of a fresh block with
  exactly `size` undefined, writable bytes and no cell at or beyond the size;
  `free(p)` requires a base pointer to a live block and releases it. Each
  kernel's pre/post and `Kernel.Satisfies` proof is the boundary through which
  a program allocates.
- `Mem.load m c b o` and `Mem.store m c b o v` are partial. They fault on a
  dead block, an out-of-bounds range, a misaligned access, an uninitialized
  byte on load, or a non-writable byte on store. A successful load returns a
  concrete value; a store updates exactly `c.size` cells and leaves the rest of
  the heap unchanged.
- Pointer addition is `Mem.ptrAdd m p k`: same block, nonnegative result, at
  most one past the end. One-past is a valid pointer value and is not
  dereferenceable. Null arithmetic faults.

Alignment is a property of the offset inside the block (`o % c.align = 0`), not
of a physical address, because blocks are abstract. That is enough for
`uint8_t *` kernels and for contracts that quantify over block/offset pairs; a
concrete ABI belongs to a later correspondence item, not to the semantics.

An address-taken local is a heap cell. `SStmt.declCell x t` allocates
`STy.sizeOf t` fresh, undefined, writable bytes with `Mem.alloc` and binds `x`
to the cell's base address at the pointer type `.ptr t`; the name therefore
denotes the address, and a read or a write of the stored object is the indexed
lvalue `x[0]` at type `t`. The cell is aligned at offset 0 of its own block, so
every scalar access through it meets the chunk's alignment. The cell is a
fresh block allocated at the declaration and is not released by the model: a
caller observes the new block and an advanced `Mem.next`, while every block of
the initial heap is unchanged. A contract over a caller that invokes such a
function states that fresh-block effect. A local whose address is never taken
stays a register (`decl`), and `&x` on it still faults `addressOfLocal`.

The source layer's library operations are byte-level and defined over
`Mem.load .u8` and `Mem.store .u8`, so each byte's initialization and write
permission is observed:

- `loadBytes m b o n` reads `n` bytes left to right and stops at the first
  fault (a dead block, an out-of-bounds range, or an uninitialized byte).
- `copyBytes m src dst n` copies `n` bytes one at a time. The source byte is
  loaded first, then stored at the destination, so an uninitialized source byte
  is a fault even when the destination would have been writable. A fault after
  some bytes have been copied reports the fault and no partial copy: the
  caller's outcome is a fault, not the half-written heap.
- `bytesEqual m a b n` reads all `n` bytes of each range and compares them; a
  fault on either side is the comparison's fault.
- `bswap32Word x` is the pinned `BYTESWAP32` arithmetic on the canonical
  32-bit word: the four masked bytes exchanged, little-endian storage giving
  C's byte reversal of the `uint32_t`.

A successful `copyBytes m src dst n` therefore writes only inside the
destination range: `Contracts.copyBytes_frame` states that a run reaching
`.ok m'` changes no byte outside `Footprint.range dst.1 dst.2 n`, and
`Contracts.copyBytes_within_capacity` widens that to any capacity with
`n ≤ capacity`; `Contracts.writes_within_capacity` states the same
prefix-induction shape over a generic list of write extents.

`memcpy`'s destination range must be in bounds and writable and its source
range initialized; the destination need not be disjoint from the source, and
the semantics performs the copy byte by byte, so an overlapping copy has the
byte-by-byte result rather than the `memmove` result. C leaves overlapping
`memcpy` undefined, so no contract may rely on either behaviour; the model's
choice names the outcome instead of leaving it indeterminate.

The fault vocabulary is the observable "this C program is undefined here" set:

| Fault | Cause | C reading |
| --- | --- | --- |
| `undefinedValue` | an operation needed a concrete value; the operand was `undef` | indeterminate value used |
| `invalidPointer` | the block is not live (never allocated, or freed) | dangling or null dereference |
| `outOfBounds` | the range or pointer arithmetic left the allocation | out-of-bounds access |
| `misaligned` | the offset does not meet the chunk's alignment | unaligned typed access |
| `uninitializedRead` | a load reached a byte that was never initialized | read of indeterminate storage |
| `readOnly` | a store reached a non-writable byte | write to a read-only object |
| `divisionByZero` | `/` or `%` by zero | division by zero |
| `signedOverflow` | signed arithmetic left the range | signed overflow |
| `invalidShift` | shift count outside `[0, width)` | invalid shift |
| `invalidCast` | a nonzero integer-to-pointer or pointer-to-integer conversion, which the model excludes | implementation-defined conversion |
| `unboundVariable` | a local was read before binding | ill-formed core, not source C |
| `fellOffEnd` | the body ended without a return | missing return |
| `breakOutsideLoop` | `break` with no enclosing loop | constraint violation |
| `continueOutsideLoop` | `continue` with no enclosing loop | constraint violation |
| `addressOfLocal` | `&x` on a register-local | model restriction (section 8) |
| `badChunk` | the type has no scalar chunk | model-internal, not source C |

## 5. Expressions

Expressions (`Core/Expr.lean`, `Semantics/Eval.lean`) are pure and left to
right, as in Clight. `evalExpr env m e` returns `Except Fault Val`:

- a literal is its value; a local is its binding, or `unboundVariable`;
- `*p` evaluates `p`, then loads the expression's type from the pointer;
- `&lv` evaluates the lvalue's address (locals have none);
- `a[i]` is `*(a + i)`, with the index interpreted at its own C type;
- unary, binary, comparison and cast nodes evaluate their operands in order and
  call the value operations;
- `&&` and `||` short-circuit and yield `0`/`1`;
- `sizeof` and `alignof` yield the layout facts of the type.

The source layer's `SExpr` is the annotated form its checker and evaluator
consume (`Sealean/C/Source/Typing.lean`, `Exec.lean`). On top of the core
expression forms it has:

- `cast e t`, an explicit cast. Integral-to-integral and object-pointer-to-
  object-pointer conversions are admitted (`Castable`), and a null pointer
  constant (the integer constant zero of type `int`, or a cast of a null
  pointer constant to a pointer type) converts explicitly to any pointer type
  (`CastableExpr.nullCast`); inference also wraps a null pointer constant in a
  pointer initializer, assignment, return, call argument or conditional arm in
  such an explicit cast. Pointer-to-integer and nonzero integer-to-pointer
  conversions are rejected at typing, and a nonzero integer-to-pointer cast
  faults `invalidCast` at the value layer; `castVal` converts `.int 0` to the
  null pointer `.ptr 0 0` when the destination is a pointer type and passes
  `Val.undef` through unchanged, so a conversion of an uninitialised value
  stays undefined rather than faulting at the conversion.
- `addrOfIndex a i t`, the address `&a[i]` at the pointer type `t = .ptr τ`. It
  evaluates the pointer and the index and forms the scaled address
  `a + i * sizeof τ` without a load.
- `arith op a b t` includes `&`, `|` and `^` (`SArithOp.band`, `.bor`, `.bxor`),
  which use the usual arithmetic conversions exactly as `+` does.
- `shift op a b t` (`<<`, `>>`; `SShiftOp`) is a distinct node, not an
  `SArithOp`: its result is the promoted left operand, and evaluation converts
  the left operand to the result type and the right operand only to its own
  promotion.
- `ptrCmp op a b`, a relational comparison (`<`, `<=`, `>`, `>=`) of two
  identical pointer types. Its typing rule requires a relational operator
  (`SCmpOp.isRelational`); evaluation requires both values to be pointers to
  the same live block, with both offsets in `[0, size]` (one past the end
  included). It compares their offsets; a dead block, an offset outside the
  allocation's extent, or a different block faults `undefinedValue`. Equality
  and inequality of pointers stay in `cmp` and use `Val.compare`. Equality and
  inequality of a pointer with a null pointer constant are lowered by
  inference to pointer truthiness (`p == 0` and `0 == p`, including the
  `(void *)0` spelling, become `.un .not p .int`, and `p != 0` becomes
  `.un .not (.un .not p .int) .int`); relational pointer/null comparisons and
  nonzero integer/pointer comparisons remain refused.
- `undef t`, an undefined value at type `t`; an uninitialised declaration binds
  it.
- An array object is an assignable source: `Assignable.decay` admits the
  conversion of `.array τ n` to `.ptr τ` in an assignment or an argument, and
  the runtime passes the array's pointer through. Indexing an array object or a
  pointer denotes the element type `indexElemTy` returns, and the address
  stride is that element type's size.
- Assignment conversion is the relation `Assignable`: identity, any
  integer-to-integer conversion, array-to-pointer decay, and the `void *`
  object-pointer conversions in both directions (`Assignable.voidPtr` for
  `.ptr .void` to `.ptr t` and `Assignable.ptrVoid` for `.ptr t` to
  `.ptr .void`). The decision procedure `assignable` is widened to match the
  pointer clauses `decide (τ = σ) || decide (τ = .void) || decide (σ = .void)`,
  and `assignable_sound` proves that every accepted pair is `Assignable`.
  A syntactically null pointer constant is admitted as an explicit cast to the
  pointer destination type (the checker admits the cast through
  `CastableExpr`); `Assignable` itself is unchanged. Runtime conversion is
  `castVal`: array-to-pointer decay passes the pointer through, while a
  pointer-to-pointer conversion calls `Val.cast`, whose pointer-to-pointer
  branch returns the same `.ptr b o` without changing the offset, so a
  `void *` allocation result binds to an object-pointer destination such as
  `.ptr .u8`; an integer constant zero converted to a pointer destination
  yields the null pointer `.ptr 0 0`, a nonzero integer-to-pointer conversion
  faults `.invalidCast`, and an undefined value stays `.undef`. Integer/pointer
  mixing is otherwise excluded.
- `sizeofType t`, `sizeofExpr e`, `alignofType t` and
  `offsetofField base f off`, the layout forms. The first three are `u64` and
  evaluate through `STy.sizeOf`/`STy.alignOf`; `sizeofExpr` uses its operand's
  declared type, so `sizeof` of a local array is the array's own size.
  `offsetofField` carries the registry offset and is typed only when
  `offsetofCheck` accepts the base struct, its size and alignment, the field
  and the offset (`Typing.lean`); evaluation returns the offset. `constEval`
  folds all four, which is what a static assertion reads.
- `fieldLoad base fname off t`, a struct field's value. The base's type is
  `.ptr (.struct sname size align)`, the registry entry for `sname` matches the
  type's size and alignment, and `fieldOf? fields fname = some (off, t)`. It
  evaluates the base once and loads the chunk of `t` at `(b, o + off)`; a
  non-pointer base faults `undefinedValue` and a type with no scalar chunk
  faults `badChunk`.
- `addrOfField base fname off t`, the field's address `&base->fname`. The same
  registry premises hold and the node's type is `.ptr ft` where `(off, ft)` is
  the entry. It evaluates the base and forms the address `.ptr b (o + off)`
  with no load.
- The untyped surface carries `UExpr.addrOfField` (`&base->f`) and
  `ULValue.field` (`base->f` store); inference resolves the field through the
  supplied `LayoutRegistry` with `layoutOK` and emits `SExpr.addrOfField` and
  the index-0 `SLValue.index` over it. No `SExpr`, `SLValue` or executor
  constructor changed: a field store is the existing index-0 lvalue over the
  field address. Refusals name the struct and field or registry entry: a
  non-struct base, an unregistered struct, a malformed layout, a
  size/alignment disagreement and an unknown field.
- `decay base fname off t`, the explicit array-to-pointer decay of a field.
  The registry entry is `(off, .array τ n)` and the node's type is `.ptr τ`; the
  value is the same address as `addrOfField`, so the conversion is visible in
  the term rather than implicit.
- `memcmp a b n`, the byte comparison of two pointer operands over `n` bytes.
  Both operands are object pointers; the value is `.int 0` when every byte of
  the two ranges is equal and `.int 1` otherwise, with the byte-read faults of
  section 4. C's negative/positive sign convention is not modelled, and the
  admitted C bodies compare the result against zero only.
- `bswap32 a`, the compiler builtin `__builtin_bswap32` on a `uint32_t`
  operand; the value is `bswap32Word` of the operand's canonical word, an
  undefined operand faults `undefinedValue`.

Forming a field address is not checked against the heap. `addrOfField` and
`decay` evaluate their base and add the field's byte offset, so a pointer into
a dead block or past the allocation's end can be formed; the liveness,
in-bounds and alignment checks are the ones the load or store performs when the
address is used (`invalidPointer`, `outOfBounds`, `misaligned`,
`uninitializedRead`). `addrOfIndex` is the exception among the address
formations: it scales the index and adds it with `Mem.ptrAdd`, which checks that
the block is live and the result is at most one past the end.

The `cmp` node itself is unchanged: it converts both operands to the common
operand type and applies `Val.compare`. Pointer ordering is therefore a
separate node rather than a change to the comparison rule, and the established
comparison facts continue to hold verbatim.

```mermaid
flowchart TD
  E[Expr] -->|evalExpr| V[Val]
  V -->|arith / compare / cast| V
  M[Mem] -->|load| E
  S[Stmt] -->|Step| O[Outcome]
  O -->|step| S
  O -->|ret| R[return value and heap]
  O -->|fault| F[named fault]
  C[Contract pre / post] --> H[HaltsTo]
  S --> H
```

## 6. Statements

Locals are registers (`Env = VarName → Option Val`), the Clight `temp_env`
discipline: they have values but no address. Objects whose address is taken
must be caller-provided heap objects behind a pointer; `&x` on a local faults.
This keeps a first-order model where a store through a pointer cannot silently
overwrite a loop counter, and it makes the frame a heap frame. It is a real
restriction on the admitted C, recorded in section 8.

The source layer's `SStmt` is the typed statement form. The untyped statement
surface (`UStmt`) adds forms that lower to it, so the core statement form gains
no constructor; `SStmt` itself gains the block and array declaration forms
below, which the reader resolves from a compound statement and a declaration,
and the two direct forms that follow them:

- `block body` scopes the declarations of a compound statement. Typing returns
  the enclosing environment, and `freshDecls` refuses a block declaration that
  shadows a visible name (the check that rejects a re-declaration in a nested
  block); execution steps into the body with the same continuation, so the
  run-time environment is not restored when the block exits. The leftover
  binding is unobservable: freshness forbids shadowing it, and later well-typed
  code cannot name a declaration whose static scope has ended. A block with no
  direct object declaration is flattened to its statement sequence by the
  reader, so `block` appears only where a declaration actually needs the scope.
- `declArray x t n init` allocates one block of `n` objects of type `t` and
  binds `x` at the array type. `init = none` leaves the elements uninitialized,
  and a read faults `uninitializedRead`; `init = some xs` stores the listed
  elements and zero-fills the rest (`declArrayExec`). The element type is
  integral and the length positive. An index into the array denotes its element
  type (`indexElemTy`), an assignment from the array to a pointer to its
  element type is `Assignable.decay`, and a library argument carrying the array
  uses `LibAssignable.objArray`.
- `declUninit x t` lowers to `decl x t (.undef t)`: the local binds `Val.undef`,
  and an operation that consumes the value faults `undefinedValue` when it
  needs a concrete value.
- `for (init; c; post) body` lowers through `UStmt.forLoop`/`SStmt.forLoop`:
  the initializer once (a declaration initializer is wrapped in a `block`), the
  condition before each iteration, then the body followed by the update. The
  lowering is exact because `break` and `continue` are outside the subset. The
  adapter admits only a plain-assignment initializer and a post-increment
  update; `UStmt.forLoop`/`SStmt.forLoop` themselves accept any initializer and
  update, but the adapter is the only producer.
- `do body while (c)` lowers to `SStmt.doWhile body c = seq body (loop c body)`;
  the body runs once before the first test and no effect is dropped. A
  declaration directly in the loop body (not inside a compound statement) is
  refused at annotation, as for `while`; a block in the body is admitted and
  scoped.
- `lv += rhs` on an integral lvalue lowers to
  `assign lv (arith add lv.toExpr rhs t)` at the usual arithmetic conversion `t`
  of the lvalue's type and the right-hand side's type, so the result converts
  back to the lvalue's type on assignment. On a pointer variable `p` with a
  decimal literal index `k` it lowers to `p = &p[k]` (`addrOfIndex`); `-=`
  mirrors this with `p = &p[-k]`. Every other compound operator is refused.
- A post-increment or post-decrement in statement position (`x++;`, `x--;`)
  lowers to `assignOp .add/.sub` with the literal `1`; pre-increment and
  pre-decrement are refused in statement position and in a `for` clause. The
  source expression layer has no typed value-position inc/dec node; the adapter
  lowers an admitted value-position post-increment to a hoisted `@post`
  temporary declaration and `.assignOp .add` prelude and replaces the
  expression with the temporary, while value-position post-decrement,
  pre-increment, pre-decrement and the excluded post-increment contexts remain
  refused (see `docs/planning/c-frontend.md` §4.3/§5.4).
- Field stores lower through `translateLValue` to `.field`: a plain assignment
  `base->f = rhs` is admitted when the value is assignable to the field type,
  and on an integral field compound assignment (`+=`/`-=`), statement-position
  post-increment/post-decrement and the `for`-clause post-increment update are
  admitted; all lower to the index-0 lvalue over `.addrOfField`, and `&base->f`
  lowers through `translateExpr` to `.addrOfField`. A pointer-typed field
  update — compound assignment, statement post-increment/post-decrement or the
  `for`-clause post-increment — stays refused by the existing pointer-compound
  rule, which requires a pointer variable and a literal index; a `for`-clause
  field post-decrement is refused by the `for` statement's constructor (not
  widened).
- A static assertion is not a statement: `inferExpr`, `checkExpr` and
  `constTrue` decide its condition at translation time, a true assertion emits
  no statement (or `skip` inside a declaration list), and a false or
  non-constant one is a `typeError`. Nothing about the assertion reaches the
  execution relation.
- `*p++` is not a typed expression: `UExpr.postIncDeref p` is refused by
  `inferExpr`. The reader lowers `lv += *p++ + rest` to a load of `p[0]`, the
  pointer store `p = &p[1]`, and the `+=` at `lv`, in that order, so the load's
  address, the cursor increment and the updated accumulator are all preserved.

Two typed statement forms are not lowered from the untyped surface, because the
source text they come from is a declaration and a call the reader resolves
directly:

- `declCell x t` is the addressable-local promotion. The declaration allocates
  a cell of the declared type and binds the name to its address (section 4).
  The reader promotes a local to a cell when the body takes its address, emits
  the reads and writes of the object as `x[0]` and `&x` as the pointer `x`, and
  leaves a local whose address is never taken a register. The promoted name
  has type `.ptr t`, so the typing judgment sees the address type and the
  reads and writes are the existing indexed lvalue at offset 0; `SStmt` needs
  no dereference lvalue and the core relation is unchanged.
- `externCall name args dest` is a library call statement. On the legacy path
  its typing uses the signature table `libSig` over `externSigs`, which has 87
  entries: the 85 frozen rows of `Sealean.Extern.rows` and the two
  front-end-only `jpeg_*` entries (`jpeg_read_scanlines` and
  `jpeg_destroy_decompress`, marked unfrozen), with direct bindings for
  `memcpy`, `have_sub_uids` and `seprintf` (the direct `memcpy` case keeps the
  source layer's earlier binding of two object-pointer parameters, a size
  parameter and a `void` result). An object-pointer argument must have a
  pointer type and a size argument an integral type (`LibAssignable`); a
  trailing varargs position accepts any number of further arguments, each
  typed at its own type with no declared conversion (`LibVarArgsTyping`); a
  call to a name outside the table is untyped. `externSigs` has 87 entries of
  which 85 are frozen (`externSigTable_length`,
  `externSigTable_frozen_length`), `libSig` covers every frozen row and agrees
  with each frozen signature (`libSig_covers_rows`, `libSig_agrees_signatures`),
  and the spellings are distinct. `libSig "realloc" = none`: the frozen table
  carries `reallocarray`, not `realloc`. Legacy execution evaluates the
  arguments left to right with those conversions (`evalLibArgs`), runs the
  library transition `externExec`, binds the result into the destination when
  the call names one (`externBind`), and resumes. `externExec` has only the
  `memcpy` byte copy (returning `Val.undef`); any other `libSig` name is typed
  but its execution faults `undefinedValue` — the two JPEG entries and the
  two newuidmap entries sit in that family, the Pillow slice reaches the read
  and does not execute it, and the newuidmap extern transitions belong to the
  World extern contracts. The legacy `SStep` relation has one rule per outcome:
  success (`externOk`), an argument or transition fault (`externCallFault`), a
  destination conversion fault (`externDestCastFault`), and a name outside the
  table (`externUnresolved`, which faults `unboundVariable`). The registry-aware
  path described below resolves the same statement through an `ExternRegistry`
  instead of `libSig` alone.

The decoder reader's own lowerings are over the pinned text, not over an untyped
node:

- The pinned `sqlite3Get4byte` has four preprocessor branches. The reader
  selects the profile's branch by its directive line,
  `#elif SQLITE_BYTEORDER==1234 && GCC_VERSION>=4003000`, takes the statements
  up to the next `#elif`/`#else`/`#endif`, and refuses a pin where the directive
  or those statements are absent. The selected statements must be exactly
  `u32 x;`, `memcpy(&x,p,4);`, `return __builtin_bswap32(x);`; the reader checks
  the typed term they lower to, so a pin whose selected branch differs is
  refused rather than silently emitting a different helper.
- That helper is the address-taken cell of section 4. `u32 x;` becomes
  `declCell x u32`, `memcpy(&x,p,4)` becomes `externCall "memcpy"` with the cell
  pointer `x`, the source `p` and the byte count `4`, and
  `return __builtin_bswap32(x)` becomes `ret (some (bswap32 x[0]))`: the value
  use of the promoted local is the index-0 load, and `&x` is the cell pointer.
  A local whose address is never taken stays a register, and the address of a
  register local or of a parameter is refused.
- A program call in a condition is hoisted to a statement call with a top-level
  temporary. In the decoder's `||` guard, `sqlite3Get4byte(&aFrame[16])` and
  `sqlite3Get4byte(&aFrame[20])` become two `call` statements on `u32`
  temporaries, and `if (A || B) { return 0; }` becomes
  `seq (call A) (ite testA (ret 0) (seq (call B) (ite testB (ret 0) skip)))`.
  The second call therefore runs only on the first comparison's false branch:
  the order and the short-circuit are the shape of the emitted statements, which
  the kernel checks (`hasShortCircuitCall`), not a side condition on a reader
  rule. A `memcmp(...) != 0` condition stays a pure `memcmp` node inside a
  `cmp`, with no hoisting. A condition that contains a program call and has a
  non-`skip` `else` branch is refused. The refusal is conservative: lowering the
  call with its nested `if` would duplicate the else branch and bind the call on
  each path, a statement shape the reader does not emit, so it refuses rather
  than choosing a duplication.
- `*p` is the existing index-0 lvalue: `*piPage = pgno` is
  `piPage[0] = pgno`, and `*pnTruncate = sqlite3Get4byte(&aFrame[4])` is a call
  to a `u32` temporary followed by `pnTruncate[0] = tmp`. No dereference lvalue
  is added, so the core statement relation is unchanged.

A `void` function whose body falls off its end is a `return;` in C, but the
statement relation's body boundary faults `fellOffEnd`; the relation is not
changed to admit fall-off. The reader (and the Cabs adapter for a `void`
function body) emits the implicit `return;` as an explicit `ret none` on the
emitted body's right spine, which is what `walChecksumBody` ends in. This is a reader lowering over the pinned
body, not a change to the model's `stop` semantics: a body that reaches `stop`
without such a return still faults, and the emitted term's terminal statement
is kernel-visible (`walChecksum_retNone : endsWithRetNone walChecksumBody =
true`, with `endsWithRetNone_skip` the rejecting control).

A machine state is `⟨env, mem, stmt, k⟩`, where `k` is a continuation: `stop`
(the function body boundary), `seq b k` (run `b` next), `loop c body k` (the
enclosing loop), `block k` (leave a nested scope), or `frame env' dest k` (a
pending call, holding the caller's locals, the caller's destination for the
result when it named one, and the caller's continuation). The statement
semantics is a syntax-directed small-step relation
`Step : State → Outcome → Prop` with three outcomes: the next state, a scalar
return with its heap, or a fault. `break` and `continue` unwind to the nearest
`loop` continuation; a `while` re-tests its condition when the body resumes and
when `continue` is taken.

A call statement `f(args)` evaluates its argument list left to right, stopping
at the first fault, binds the parameters in a fresh local environment, and runs
the callee's body under a frame holding the caller's continuation. A `return`
unwinds the callee's own continuations, discarding its pending statements and
loops, and at the frame restores the caller's locals, binds the result into the
caller's destination when the call named one, and resumes the caller's
continuation. Falling off the end of a body inside a frame faults `fellOffEnd`,
and `break`/`continue` never cross a frame: they fault `breakOutsideLoop` and
`continueOutsideLoop`. Calls are first order — a call names its `Func` term
directly, there is no global environment and no recursion. Argument arity,
argument conversions and the conversion of a returned value are the front end's
obligations, not the semantics'.

An extern statement `extern kd(args)` evaluates its arguments left to right,
faulting at the first fault, and runs a verified kernel's abstract transition
`kd.kernel.exec` under its named precondition. When the precondition holds, the
kernel's `VerifiedKernel.sound` witness yields a successful result meeting the
kernel's postcondition; the step binds that result into the destination when
the statement names one and resumes the continuation. A call whose
precondition does not hold is still observable — it steps to the kernel's
result, if the kernel returns one, but promises no postcondition — and faults
if the kernel faults. The kernel descriptor is a named summary, not an
instruction model: `Kernel.pre`, `Kernel.post` and `Kernel.exec` are the
contract, and `Sealean/Contracts/Extern.lean` contains one verified kernel and a
two-call composition proved total correct.
Allocation and release are two such kernels (`Sealean/Semantics/Alloc.lean`);
an allocation or release is an extern statement over their `VerifiedKernel`
values, so no allocation statement form is added to the syntax.

### Typed library-call contract registry

The source layer also carries an extensible typed-call contract registry in
`Sealean/C/Source/ExternContract.lean`. A registry is a plain value, never
global state, so a downstream module can layer a new primitive over the default
registry without editing SeaLean source.

An `ExternContract` carries `name : String`, `params : List LibParam`,
`result : STy`, a computable precondition `pre : List Val → Mem → Bool`, a
postcondition `post : List Val → Mem → Val → Mem → Prop`, an `ExternEffect`,
a `TrustLabel`, and a defaulted non-returning predicate
`aborts : List Val → Mem → Prop := fun _ _ => False`. The default declares no
aborting input, so existing contract literals keep their meaning and name no
non-returning call. `TrustLabel` is `.modeled` for a contract SeaLean proves
against a transition, or `.assumed id` for an opaque contract with a
caller-visible assumption id (`AssumptionId := String`). `ExternEffect` has
fields `reads` and `writes : Footprint`, `bufferWrites : List Nat`, `ownership :
OwnershipEffect`, and `failure : FailureEffect`. The `reads` and `writes`
fields are static `Footprint` annotations naming blocks and offsets known
independently of argument values, not runtime read or write sets: the default
entries leave them `∅` because their extents are argument-dependent, not
because the calls read or write no memory. `bufferWrites` lists parameter
indices whose pointed-to range the call may write. Argument-dependent read and
write extents are governed by the contract's `pre`/`post` (`memcpyPre` and
`memcpyPost_footprint`, `reallocPre` and `reallocPost`), not by a dynamic
footprint field; out-of-precondition faults are likewise outside the declared
`FailureEffect`. `OwnershipEffect` is
`.none`, `.acquire` (the result owns a fresh block), `.release arg` (argument
`arg` names a live base block released), or `.reallocate arg` (the argument is
released and the result owns a fresh block). `FailureEffect` records whether
the call may fault (`mayFault`), which faults it may report (`faults`), and
whether it may return a null failure value (`nullOnFailure`).
`ExternContract.Realized c` is the assumption predicate
`∀ args m, c.pre args m = true → ∃ v m', c.post args m v m'`, and
`ExternContract.assumptionId?` returns `some id` for `.assumed id` and `none`
for `.modeled`. The predicate statement is unchanged: a contract with an
always-false `post` or a `NonReturning` contract on a satisfiable precondition
has no returning `Realized` witness (`not_realized_of_post_false`,
`nonReturning_not_realized`). Alongside it,
`ExternContract.PartialRealized c` states that every precondition-satisfying
call either has `¬ c.aborts args m` and a returning post witness or has
`c.aborts args m` and no returning post witness, and
`ExternContract.NonReturning c` states that every precondition-satisfying call
has `c.aborts args m` and no returning post witness;
`partialRealized_of_nonReturning` derives `PartialRealized` from `NonReturning`.

An `ExternEntry` is `.modeled c h exec sound` — a contract whose trust
label is `.modeled`, a concrete transition `exec : List Val → Mem → Except
Fault (Mem × Val)`, and a proof `sound` that every precondition-satisfying
call returns a result and heap satisfying `post` — or
`.modeledPartial c h exec sound` — a contract whose trust label is `.modeled`,
a transition `exec : List Val → Mem → Except Fault ExternRun` over `ExternRun`
(`.returns (m : Mem) (v : Val)` or `.aborts`), and a proof `sound` that every
precondition-satisfying call either takes `.aborts` with `c.aborts args m` and
no returning post witness or returns a postcondition-satisfying result with
`¬ c.aborts args m` — or `.opaque c id h` — the
contract and its visible assumption id with no transition and no
implementation claim. `ExternEntry.exec?` returns the transition only for a
`.modeled` entry and `none` for a `.modeledPartial` or opaque one;
`ExternEntry.toKernel` returns
`some VerifiedKernel` only for a `.modeled` entry (adapting the memory-first
outcome to `KernelOutcome`) and `none` for a `.modeledPartial` or opaque one;
`ExternEntry.assumptionId?` exposes the assumption
id of an opaque entry and `none` for a `.modeled` or `.modeledPartial` entry.
`modeledPartial_shape` states that a `.modeledPartial` entry has
`exec? = none`, `assumptionId? = none` and `toKernel = none`, and
`modeledPartial_partialRealized` derives its contract's `PartialRealized`
from the soundness premise. The contract constructors `mkNonReturningOpaque`
and `mkPartialOpaque` build opaque entries whose contracts carry `post := False`
and `aborts := pre` (non-returning) or the caller's exclusive partition
(partial), with `mkNonReturningOpaque_nonReturning`,
`mkNonReturningOpaque_not_realized` and `mkPartialOpaque_partialRealized`;
`mkNonReturningModeled` and `mkPartialModeled` build modeled-partial entries,
with `mkNonReturningModeled_partialRealized`,
`mkNonReturningModeled_not_realized` and `mkPartialModeled_partialRealized`.
`mkOpaque`, `mkModeled` and `Realized` remain unchanged. The theorem
`opaque_entry_shape` states that an opaque entry has `exec? = none`,
`assumptionId? = some id` and `toKernel = none`; `opaque_call_under_assumption`
uses an opaque contract only under an explicit `c.Realized` hypothesis.

`ExternRegistry` is `List ExternEntry`. `ExternRegistry.lookup reg name`
returns the first entry whose contract has the exact C spelling `name`, and
`ExternRegistry.extend base extra` layers `extra` over `base` (`extra ++ base`)
with the added entries taking precedence (`ExternRegistry.lookup_extend`).
`ExternRegistry.assumptions reg` lists every opaque entry as `(name, id)`, and
`ExternRegistry.assumptions_extend` concatenates the added entries' assumptions
ahead of the base registry's.

`ResolveError` names every resolution failure by symbol: `unregistered`,
`signatureMismatch`, `argCountMismatch`, `argTypeMismatch` and
`resultMismatch`; `ResolveError.message` renders each as a diagnostic naming
the symbol and the fault (`ResolveError.message_names_symbol`).
`resolveTypedCall R name` looks the name up in `R` and returns
`.error (.unregistered name)` when no entry exists; when the frozen table
`libSig name` declares the name, the entry's `(params, result)` must agree
with it or resolution returns `.error (.signatureMismatch name)`, and when
`libSig name = none` (as for `realloc` and downstream-only names) the entry's
own signature is accepted. `resolveTypedCall_sound` records the entry,
signature and frozen-table agreement. `checkCallTypes R name argTys dest`
resolves the signature, checks the declared or variadic argument count
(`argCountMismatch`), checks each argument type with `libAssignable`
(`argTypeMismatch`), and, when a destination type is present, checks
`assignable ret dest` (`resultMismatch`); because `assignable` admits `void *`
conversions, a `malloc` result binds to `.ptr .u8` while a `.u64` destination
fails with `resultMismatch "malloc" (.ptr .void) .u64`.

`defaultExternRegistry` holds five modeled entries and no opaque assumptions
(`defaultExternRegistry_assumptions = []`,
`defaultExternRegistry_all_modeled = true`): `malloc`, `calloc`, `free`,
`realloc` and `memcpy`. `registry_signatures_agree_frozen` records that its
signatures agree with the frozen table where it declares the name and that
`libSig "realloc" = none`. `malloc` (`[.size] → .ptr .void`) uses
`allocKernel` through `execOfKernel`, with `allocPre`/`allocPost`, ownership
`.acquire`, and empty reads/writes and `failure := ⟨false, [], false⟩`;
`calloc` (`[.size, .size] → .ptr .void`) allocates a fresh zeroed block of
`n * s` bytes with ownership `.acquire`; `free` (`[.objPtr] → .void`) runs
`freeKernel` with ownership `.release 0`; `realloc` (`[.objPtr, .size] →
.ptr .void`) requires a live base block at offset 0 and `Mem.nextFresh`,
releases the old block, allocates a fresh block at `m.next`, copies the prefix
below both the old size and the requested size, and declares ownership
`.reallocate 0`;
`memcpy` (`[.objPtr, .objPtr, .size] → .void`) keeps the `.void` result
(`memcpyPost_result : memcpyPost ... → v = .undef`), runs the existing
`externExec "memcpy"` byte copy, declares `bufferWrites := [0]` and ownership
`.none`, and its footprint post `memcpyPost_footprint` derives
`agreesOutside m m' (Footprint.range db doff n.toNat)` from
`Contracts.copyBytes_frame`. Its precondition `memcpyPre` for
`[.ptr db doff, .ptr sb soff, .int n]` requires `0 ≤ n`, the disjoint-range
condition `decide (Footprint.Disjoint (Footprint.range db doff n.toNat)
(Footprint.range sb soff n.toNat))`, and a successful
`copyBytes m (sb, soff) (db, doff) n.toNat`: overlapping source and
destination ranges are outside the contract pre-domain and unspecified by the
contract, while the unguarded `copyBytes`/`externExec` still runs the copy
sequentially if reached outside the contract. All five declare `reads := ∅`,
`writes := ∅`, and `failure := ⟨false, [], false⟩`; only `memcpy` declares
`bufferWrites := [0]`. The empty `reads` and `writes` are static-annotation
defaults for argument-dependent extents, not claims that the calls read or
write no memory: the dynamic extents live in each entry's `pre`/`post`. On the
precondition domain every call succeeds and returns a value, source `Mem.alloc`
is total and has no out-of-memory arm, and out-of-precondition faults are
unspecified rather than part of the declared failure effect.
`realloc` is a default-registry entry only and not a frozen table row; the
frozen inventory still has 87 entries of which 85 are frozen.

The registry-aware typing judgment `StmtTypingWithExtern L R p rt` (with
`FuncTypingWithExtern` and `ProgramTypingWithExtern`) mirrors
`StmtTypingWith` except that its extern-call rules use `resolveTypedCall R`
for the signature. `checkStmtWithExtern`/`checkProgramWithExtern` decide it
(`checkStmtWithExtern_sound`, `checkProgramWithExtern_sound`) and
`inferStmtWithExtern`/`inferFuncWithExtern`/`inferProgramWithExtern` annotate
the untyped forms through the same registry. Their diagnostic rule is loud and
by symbol: a resolution failure returns `e.message`, an argument count or type
failure returns the matching `ResolveError.message`, a bad destination returns
`ResolveError.resultMismatch name ret t |>.message`, and an undeclared
destination names the symbol. `Fault` is not extended and carries no symbol;
execution of a call whose signature does not resolve faults `unboundVariable`
in `SStepWith.externResolveFault`, so the named failure is guaranteed before
execution in inference and checking. The legacy
`libSig`/`StmtTyping`/`checkStmt`/`inferStmt` path remains in place and is not
registry-parameterized; the registry-aware forms accept the registry
explicitly, and a downstream-only name is checked and translated through them.
The registry-aware C-text route (`translateUnitWithExtern` and the
registry-aware pinned-slice/candidate commands) lowers a call to a name in
`libSig` or the registry to `.externCall` without manual
`SStmt.externCall`/`UStmt.externCall` AST construction, while legacy
`translateUnit`/`translateUnitWith` still resolve calls through `libSig`.

Registry-aware execution defines `externExecWith R name m vs`, which runs a
modeled entry's transition on evaluated arguments, maps a modeled-partial
entry's `.ok (.returns m' v)` to `.ok (m', v)` and its `.ok .aborts` to
`.error .undefinedValue` (passing an `.error f` through), and faults
`undefinedValue` for an opaque or absent entry, and
`externCallExecWith R env m name args`,
which resolves the signature, faults `unboundVariable` on a resolution
failure, evaluates arguments with `evalLibArgs`, and runs `externExecWith`.
`externExecWith_modeled_post` proves that a successful precondition-satisfying
modeled call satisfies the entry's postcondition;
`externExecWith_modeledPartial_post` proves that a successful
precondition-satisfying modeled-partial call has `¬ c.aborts vs m` and
satisfies the entry's postcondition. A modeled-partial entry remains in
`boundary.modeled` and contributes no assumption
(`trustBoundary_modeledPartial_mem`). Registry-aware admissibility is
`CallStepAdmissible R s o` and `SStepAssumed R s o = SStepWith R s o ∧
CallStepAdmissible R s o` in `Sealean/C/Source/SourceRun.lean`: at a resolved
opaque or modeled-partial `.externCall` state whose evaluated arguments
satisfy `c.pre` and `c.aborts`, no outcome is admissible, `NonReturningCall R s`
records the state and `no_ssStepAssumed_of_nonReturningCall` proves no
`SStepAssumed` step exists from it; an opaque call without a declared abort
keeps the witness-or-refusal branches, and a modeled-partial call without a
declared abort imposes no restriction, so a returning transition steps through
the ordinary `SStepWith.externOk` path
(`ssStepAssumed_of_externModeledPartial`). `SReachesNonReturningWith R s`
inductively records an admissible run ending at a `NonReturningCall`, and
`AbortsWith R p entry args m` states that some run of the named entry reaches
it. `callStepAdmissible_opaque_iff`, `callStepAdmissible_opaque_witness` and
`ssStepAssumed_of_externOpaque` carry the declared-abort exclusion. Opaque entries have no
computable transition: `resolveTypedCall` may resolve an opaque entry,
`externCallExecWith` evaluates its arguments and `externExecWith` returns
`.error .undefinedValue` for it, so without an `AssumedCall`/`Realized` witness
the call takes the `SStepWith.externCallFault` refusal fault rather than
stepping successfully. An absent entry instead fails resolution and steps
through `SStepWith.externResolveFault` with `.unboundVariable`. `AssumedCall R
name args m v m'` is the relation carrying a lookup of an opaque entry, a true
precondition and an explicit postcondition witness; `SStepWith R` copies
`SStep` with `externOk`, `externCallFault`, `externDestCastFault`,
`externResolveFault` and `externOpaque`, and a successful opaque step exists
only as `externOpaque` from an explicit `AssumedCall` witness
(`externOpaque_step_under_realized` takes an explicit `c.Realized` hypothesis
and yields the postcondition witness together with the step from continuation
`.seq .skip .stop` to state `.step ⟨env, m', p, retTy, .skip, .stop⟩`).
`SStepWith` is relational and claims no determinism: when a witness exists for
an opaque call, both derivations remain possible for the same state — the
`externCallFault` refusal fault because `externExecWith` still returns
`.error .undefinedValue`, and the `externOpaque` witness step; the core `Step`
relation and its determinism claims are unchanged. The assumption id is visible
on the contract, entry and registry (`assumptionId?`, `assumptions`); no
theorem claims SeaLean implements an opaque entry. The World-oriented
`ExternStep.lean` layer remains the frozen-inventory projection and trust layer
and is described separately in section 9.

The core `Step` relation is syntax-directed: for a state whose statement is
`s`, only the rules for `s` apply, and the premises are equalities of the
computable evaluation functions. It is deterministic: `Step_iff_stepFun`
identifies the relation with the computable step function, and
`HaltsTo_deterministic` and `run_deterministic` fix the terminal outcome; the
contract layer therefore states fault-freedom separately rather than inferring
it from a returning run. The registry-aware relation `SStepWith` is relational
and claims no determinism, as described above.

### Reachability and progress over the source semantics

`Sealean/C/Source/Progress.lean` states the source-layer progress and
classification results over the legacy `SStep` relation. `StmtRetSafe` and
`ContRetSafe` are a syntactic return-safety invariant implied by typing
(`stmtTyping_retSafe`, `programTyping_retSafe`); `StateSafe` bundles program
typing, statement return safety and continuation return safety.
`AdmittedEntryState entry s` means `s.prog` passes `checkProgram`, `entry`
names a function in that program and `s` is `initState` for that function and
some arguments and memory; the predicate is program-generic and does not use
`shippedProgram` or `wellFormed`. `Reach s0 s` is the reflexive-transitive
closure of continuing `SStep` steps.

The kernel-checked results are:

- `SStep_safe`, `call_step_stateSafe` and `return_step_stateSafe`: safety is
  preserved by continuing steps, call entry and return resumption;
- `reach_stateSafe` and `reachable_progress`: every reachable state of a safe
  initial state is terminal or has a continuing `SStep` successor;
- `admittedEntry_progress` and `admittedEntry_not_stuck`: every state reachable
  from an admitted entry is terminal or stepping and is not stuck;
- `StuckState`, `ReturningState`, `FaultingState`, `DivergingState` and
  `TerminalState` with mutual-exclusion lemmas, plus distinct kernel-checked
  witnesses for all four verdicts and a call-reached stuck control.

Limits: progress applies only to reachable states of admitted entries and
means terminal or one continuing step, not termination — the admitted
`spinProg` diverges. The stuck witness is necessarily non-admitted because
typing admits `.ret none` only at a `void` return type; `stuckState_not_admitted`
and `callStuck_unadmitted` prove this, while `callStuck_reachable_stuck` shows
that reachability alone does not exclude it. The classification is over legacy
`SStep`, not `SStepWith`.

## 7. Contracts

A contract (`Contracts/Contract.lean`) is a precondition on the argument list
and initial heap, and a postcondition on those plus the returned value and
final heap:

```lean
structure Contract where
  pre  : List Val → Mem → Prop
  post : List Val → Mem → Val → Mem → Prop
```

`initState f args m` binds the parameters, puts the body in the context `stop`,
and starts from `m`. `HaltsTo s o` is the finite-run relation:

- `HaltsTo.ret` from a state whose one step returns;
- `HaltsTo.fault` from a state whose one step faults;
- `HaltsTo.step` from a state that takes a step and then halts.

There is no constructor for divergence: a diverging run simply has no
`HaltsTo` outcome. The satisfaction predicates are:

```lean
def SatisfiesPartial (f) (c) : Prop :=
  ∀ args m, c.pre args m →
    ∀ v m', HaltsTo (initState f args m) (.ret v m') → c.post args m v m'

def SatisfiesTotal (f) (c) : Prop :=
  ∀ args m, c.pre args m →
    ∃ v m', HaltsTo (initState f args m) (.ret v m') ∧ c.post args m v m'

def FaultFree (f) (c) : Prop :=
  ∀ args m, c.pre args m → ∀ fl, ¬ HaltsTo (initState f args m) (.fault fl)

def Verified (f) (c) : Prop := SatisfiesTotal f c ∧ FaultFree f c
```

This is the same shape as the total-correctness predicate used for the Zig
surface: an existential finite execution to a return plus its postcondition.
`FaultFree` remains a separate contract component; `satisfiesTotal_verified`
packages a total-correctness proof with fault-freedom into `Verified`. A
returning run and a faulting run cannot both exist for one call.

Assertions (`Contracts/Assertion.lean`) are predicates on the heap, each with a
finite footprint (`Contracts/Footprint.lean`):

| Assertion | Meaning | Footprint |
| --- | --- | --- |
| `allocated b` | block `b` is live | empty |
| `initialized b o len` | every byte of the range holds a defined cell | `range b o len` |
| `writable b o len` | every byte of the range is writable | `range b o len` |
| `bytes b o bs` | the range holds exactly these bytes | `range b o bs.length` |
| `pointsTo b o c v` | `load c b o = ok v` | `range b o c.size` |
| `pure φ` | a pure fact | empty |
| `star P Q` | both hold and their footprints are disjoint | union |

`Contracts.agreesOutside m m' fp` says `m` and `m'` agree on every byte outside
`fp`; it is the frame a postcondition uses. The footprints are sets of
`(block, offset)` locations, so separation is byte-exact and does not depend on
the C type of the object.

A worked contract:

```lean
def storeByteFunc : Func where
  name := "store_byte"
  params := [{ name := "p", ty := .ptr .u8 }]
  ret := .void
  body := .seq (.assign (.deref (.var "p" (.ptr .u8)) .u8) (.const (.int 42) .u8))
               (.ret none)

def storeBytePre (args) (m) : Prop :=
  ∃ b o, args = [.ptr b o] ∧ m.inBounds b o 1 = true ∧ m.writable b o 1 = true

def storeBytePost (args) (m) (v) (m') : Prop :=
  ∃ b o, args = [.ptr b o] ∧ v = .undef ∧
    m'.load .u8 b o = .ok (.int 42) ∧
    (∀ b' j, b' ≠ b → m'.cell? b' j = m.cell? b' j) ∧
    (∀ j, ¬ (o ≤ j ∧ j < o + 1) → m'.cell? b j = m.cell? b j)
```

`storeByte_totalCorrect : SatisfiesTotal storeByteFunc storeByteContract` is
proved through the statement triple. `satisfiesTotal_of_triple` closes the
total-correctness statement from a triple at the empty continuation; the store
is framed by `store_frame`, whose load fact is `Mem.stored_load` and whose two
unchanged-region conjuncts come from the store's footprint agreement; the
assignment and `return;` are discharged by `assignHeap_rule` and
`retNone_rule`. Its axiom report is `[propext, Classical.choice, Quot.sound]`.

The loop rule is `while_triple`: an invariant that holds at the loop head, a
strictly decreasing natural-number variant, and three premises on the
condition, with the conclusion closed over the loop head as a triple.
`while_rule` remains the one-state form the existing loop proofs use, and
`loop_total` is the worked adoption of `while_triple`.

### Statement triples and the loop rule

The statement rules are stated over a continuation-indexed total-correctness
triple (`Sealean/Proofs/Hoare.lean`):

```lean
def Triple (P : Env → Mem → Prop) (st : Stmt) (k : Cont) (Q : Outcome → Prop) : Prop :=
  ∀ env m, P env m → ∃ o, Q o ∧ HaltsTo ⟨env, m, st, k⟩ o

def Returns (R : Val → Mem → Prop) : Outcome → Prop
  | .ret v m => R v m
  | .step _ => False
  | .fault _ => False
```

The continuation is part of the state the triple is indexed by because that is
the shape `Step` already has: `Step.seq` rewrites `⟨env, m, .seq a b, k⟩` to
`⟨env, m, a, .seq b k⟩`, so the sequence rule is the step constructor's own
shape and needs no intermediate state assertion. A run's final outcome is only a
return or a fault, and `Returns` states the return-only postcondition once.
`HaltFrom`, the outcome-level resumption relation that turns a continuation's
result back into a run, is declared in `Sealean/Proofs/Hoare.lean` too.

The rules, each sound against `Step` and proved in `Sealean/Proofs/Hoare.lean`,
are `skip_rule` (the continuation's resumption satisfies the postcondition),
`seq_rule` (the first statement under the second's continuation),
`assignLocal_rule` (the evaluated value's resumption or the evaluation fault),
`assignHeap_rule` (the stored heap's resumption or either fault arm, for a
non-local lvalue) and
`retNone_rule` (`return;` unwound to the continuation).
`satisfiesTotal_of_triple` is the bridge from a triple at the empty
continuation, with the parameters bound and the initial heap fixed, to
`SatisfiesTotal`.

The store frame rule turns the region agreement a store produces into the
footprint-indexed frame a postcondition uses. `store_agreesOutside` reads the
region agreement off `Contracts.Frame.mem_store`, whose relation is indexed by a
block and a region rather than by a footprint; `mem_store_cells_outside`
converts it to `Contracts.agreesOutside` at
`Footprint.range b o (Chunk.size c)`, with `Contracts.Frame.cell_other` covering
another block and the region conjunct covering the written block, the equalities
used in the symmetric direction because the region relation records the new heap
in terms of the old.

Preservation is a premise, not a theorem. `Assertion.holds` is opaque and its
footprint does not determine it, so `Stable P b o len` states that `P` is
insensitive to writes in the region, and `store_preserves` composes it with
`store_agreesOutside`. The frame rule `store_frame` concludes
`(Assertion.star P (Assertion.pointsTo b o c v)).holds m'` together with the
footprint agreement
`Contracts.agreesOutside m m' (Footprint.range b o (Chunk.size c))`. Its
`hd : P.fp.Disjoint (Footprint.range b o (Chunk.size c))` is exactly the
`star`'s disjointness component, and the caller's load fact
`hload : m'.load c b o = .ok v` is packaged beside the preserved assertion
rather than derived.

The recorded gap: the region relation fixes neither the written block's write
permission (cell agreement never observes permissions) nor whether it is dead or
live with extent at most the region's end, so a `Stable` instance for the
written block's `allocated`, `writable` or `pointsTo` is not derivable from it.
A `Mem.store` preserves both liveness and permission, so a consumer needing such
an instance takes the store-specific route. `star` is not weakened for this. The
worked contract needs only the pure instance: `stable_pure` and `pure_disjoint`
discharge the two premises for `Assertion.pure True`.

The loop rule `while_triple` (`Sealean/Proofs/While.lean`) states the same
invariant, strictly decreasing natural-number variant and three condition
premises as `while_rule`, with the conclusion closed over the loop head as a
`Triple`, so a loop composes with the straight-line rules. `while_rule` remains
the one-state form the existing loop proofs use, and it carries the induction:
`while_triple` is its universally quantified conclusion. `loop_total`
(`Sealean/Proofs/While.lean`) is proved by `while_triple`, and
`storeByte_totalCorrect` (`Sealean/Examples/StoreByte.lean`) is proved through
`satisfiesTotal_of_triple`, `seq_rule`, `assignHeap_rule`, `retNone_rule` and
`store_frame`.

### Safety laws

`Sealean/Contracts/Safety.lean` states the generic safety laws a contract uses
over the contract layer; the Pillow `ScanlineRead` instance is stated in
`Sealean/Pillow/Jpeg/Safety.lean`. They are model-level facts about `Mem`, under
the admissions and trust boundaries of section 9; none of them is a claim about
a compiler, a binary, an ABI, or attacker reachability. The full record, with
the btree case and the claim boundary, is [docs/safety.md](safety.md).

A write extent (`WriteExtent`) is a block, an offset, the number of bytes
actually written, and the buffer capacity; `WriteExtent.Within` is
`written ≤ capacity`. `writeAdmitted written capacity` is the computable guard
`decide (written ≤ capacity)`, and `guardedWrite w exec m` is `Except`-valued:
a failing guard returns `.error .outOfBounds` before `exec` runs, and a passing
guard invokes `exec m` (`guardedWrite_admits`, `guardedWrite_refuses`,
`guardedWrite_refuses_not_ok`, `writeAdmitted_iff`). The composed extent law is
`guardedWrite_within`: an extern whose result agrees with the initial heap
outside the written range, called successfully through the guard, changes no
byte outside the capacity footprint. Its unguarded core is
`exactExtent_capacity` and its record form is `WriteExtent.frame`; the
`guardedWrite_within` conclusion is `agreesOutside` at
`Footprint.range block off capacity`.

The loop law is `writes_within_capacity`: when every write of a sequence lies in
one block, starts at or after `base`, and ends by `base + capacity`, every
location of every write's footprint lies in `Footprint.range b base capacity`.
`copyBytes_frame` is its real instance over the byte-wise copy — a successful
`copyBytes m src dst n` changes no byte outside `Footprint.range dst.1 dst.2 n`
— proved by induction on the byte count with `range_succ_same` splitting off the
first byte and `agreesOutside_union` joining the frame; `copyBytes_within_capacity`
widens the extent to any capacity `n ≤ capacity`.

Disjoint-frame composition is stated over heap predicates: `Framed P fp` says
two heaps that agree outside `fp` cannot disagree on `P`, so `P` is invariant
under changes confined to `fp`; `Framed.preserved` moves a framed predicate
across such an agreement. `Framed.mono` is the antitone reading — a predicate
framed by `fp` is framed by every `r` contained in `fp` — and `framed_and`
composes two framed predicates over a common region `r` contained in both
footprints, never over their union; `framed_and_witness` is the concrete
instance. `frame_cells_preserved` is the disjoint-frame guarantee: a write
confined to `fq` cannot change a cell of a disjoint `fp`. The agreement
relation itself is transported and composed: `agreesOutside_same` transports
the statement across equal footprints, `agreesOutside_trans` composes two
steps transitively, `agreesOutside_union` joins two steps over the union of
their footprints, and `agreesOutside_mono` weakens the statement under
footprint inclusion.

The length arithmetic is overflow-checked. `byteLength_le_iff` is the
`ceil(bits * width / 8) ≤ capacity` guard in `Nat` arithmetic,
`mul_le_of_le_div` turns `a ≤ max / b` into `a * b ≤ max`, and its 64-bit form
`u64_mul_le_of_le_div` bounds the `size_t` product when the mathematical product
fits below `2 ^ 64`. `sizeTMulChecked` is the checked product (`none` when it
does not fit) with `sizeTMulChecked_sound`, `sizeTMulChecked_some`,
`sizeTMulChecked_none` and `sizeT_mul_toNat` pinning it, and `alloc_extent_le`
carries an allocation's requested size into the same capacity vocabulary.

The no-fault link is `satisfiesTotal_faultFree`: total correctness already
excludes faults through determinism, since a returning run and a faulting run
cannot both exist. `verified_safety` packages the consequence a caller uses:
every admitted call of a totally correct function returns a heap satisfying any
safety predicate implied by the postcondition, and no run of it faults.
`stage1Compose_safety` is the concrete instance for the composed two-call
function.

Two instances close the law over the shipped externs. `memcpy` is
`memcpy_guarded_no_write_outside`: a checked count `n.toNat ≤ capacity` plus a
successful call through `guardedWrite` changes no byte outside
`Footprint.range db doff capacity`, with `externExec_memcpy_frame` and
`memcpy_within_capacity` stating the unguarded extent. The Pillow
`ScanlineRead` instance lives in `Sealean/Pillow/Jpeg/Safety.lean` under
namespace `Sealean.Pillow.Jpeg`; its main law is
`Sealean.Pillow.Jpeg.scanline_guarded_no_write_outside`: a passing
geometry guard gives `written ≤ bytes` by `guard_pass_scanline_fits`, and given
the exact-extent write the `jpeg_read_scanlines` call is trusted to perform, a
successful guarded write changes no byte outside the row-buffer capacity
`Footprint.range block off bytes`. That exact-extent premise is the libjpeg
trust entry of section 9, not a proved fact; the theorem is conditional on it.
`scanline_guard_admits` is the admitted instance, `scanline_pass_witness` the
passing-geometry instance of the law at a 600-byte row buffer of width 600 and
one component, and `sof3_scanline_rejected` the pinned refusal.

## 8. Deliberate differences from CompCert and C

| Aspect | CompCert / C | Sealean |
| --- | --- | --- |
| Integer values | `Vint` (32-bit) and `Vlong` (64-bit) constructors | one canonical `Val.int` plus the C type's width |
| Uninitialized load | `Mem.load` can return `Vundef` | `Fault.uninitializedRead`; a contract promises initialization |
| Signed overflow | `Val` operations wrap; source definedness is argued separately | `Fault.signedOverflow` at the operation |
| Signed left shift | shifting a negative value is undefined behaviour | admitted when the result fits the signed range; only a non-representable result faults |
| Pointer ordering | CompCert defines an ordering of pointer values | core `eq`/`ne` only and ordering faults; the source layer's `ptrCmp` orders two pointers in one live block only when both offsets lie in the allocation's extent (`[0, size]`, one past included), and a dead block, an out-of-extent offset, or a cross-block pair faults; the block is the model's object unit, an approximation of C's same-array-object rule |
| Integer/pointer casts | implementation-defined in C | integer zero converts to a pointer destination as the null pointer `.ptr 0 0`; nonzero integer-to-pointer and pointer-to-integer casts are excluded (`Fault.invalidCast`) |
| Locals | Clight has `temp_env` and addressable `fn_vars` | a local is a register; a local whose address is taken is promoted to a heap cell (`declCell`) and the name denotes the cell's address, while `&x` on a register local still faults `addressOfLocal` |
| Control flow | Clight `Sloop`, labels, `goto`, `switch` | structured `while`, `break`, `continue`; no `goto`/`switch` |
| Source-layer declarations, loops, assignment | initialized declarations, `while`, `+=`, `*p++` | uninitialised declarations bind `undef`; `do`/`while` is the `seq`/`loop` lowering; `+=` lowers to `=`; `*p++` is lowered by the reader before typing; `*p = v` is the index-0 lvalue `p[0] = v`, with no dereference constructor |
| Assignment conversion | C converts between `void *` and any object pointer in either direction | `Assignable` admits identity, integer-to-integer, array-to-pointer decay and the `void *` object-pointer conversions in both directions (`voidPtr`/`ptrVoid`); `assignable` is widened to match and `assignable_sound` proves it sound; a null pointer constant is wrapped by inference in an explicit cast to the pointer destination (`CastableExpr.nullCast`), and `castVal` converts `.int 0` to `.ptr 0 0`; `castVal` passes array decay through and calls `Val.cast` on a pointer-to-pointer conversion, whose pointer branch preserves `.ptr b o`, so a `void *` allocation result binds to an object-pointer destination |
| Calls and globals | Clight functions, global environment | calls of a `Func` term through a frame continuation; no global environment, no recursion |
| Extern kernels | CompCert external functions | named `Kernel` descriptors with pre/post/exec, admitted only through `VerifiedKernel`; no instruction model, no foreign ABI; the source registry's total modeled entries (`ExternEntry.modeled`) expose the same verified-kernel shape through `ExternEntry.toKernel`, while modeled partial entries (`ExternEntry.modeledPartial`) record `toKernel = none` (`modeledPartial_shape`); `malloc` and `free` reuse `allocKernel`/`freeKernel` through `execOfKernel`, and `calloc` and `realloc` use their own direct modeled transitions `callocExec` and `reallocExec` with `calloc_satisfies`/`realloc_satisfies` |
| Source library calls | C calls `memcpy`, `memcmp`, `__builtin_bswap32` | a library call is the typed statement `externCall name args dest`; the legacy path types it over `libSig` (`externSigs` has 87 entries, 85 frozen `Sealean.Extern.rows` rows plus the two front-end-only `jpeg_*` rows, with direct `memcpy`/`have_sub_uids`/`seprintf` bindings, and `libSig "realloc" = none`), while the registry-aware path resolves it through an `ExternRegistry` (`resolveTypedCall`/`checkCallTypes`, `StmtTypingWithExtern`/`checkStmtWithExtern`/`inferStmtWithExtern`, and named `ResolveError` diagnostics), with `defaultExternRegistry` supplying modeled `malloc`/`calloc`/`free`/`realloc`/`memcpy` entries and opaque entries carrying an explicit `Realized`, `PartialRealized`, or `NonReturning` predicate/proof; `memcmp` and `bswap32` are pure expression nodes with byte-level definitions; a name with no contract is untyped on the legacy table and unregistered in the registry |
| Structs, arrays | fields and array types | source `STy.array`/`STy.struct`; field access is the explicit `fieldLoad`/`addrOfField` whose offset and type must be the front-end registry entry's (the accessed-field projection), array-to-pointer decay is the explicit `decay` node, and element addresses are scaled by the element size |
| Struct layout | a front end computes it | the model holds no layout function: the accessed fields are a registry value (`LayoutRegistry`), with the shipped default `shippedRegistry := structInfo` holding the `Wal`/`WalIndexHdr` entries, the Pillow `ImagingCodecStateInstance130`/`ImagingCodecStateInstance123`/`JPEGSTATE`/`jpeg_decompress_struct` entries, and the newuidmap `struct passwd`/`struct map_range` entries (the host C library's LP64 `pwd.h` record and `lib/idmapping.h`), and no `sync_sem_t` entry; `LayoutRegistry.extend` layers a supplied registry over a base so registries coexist, source typing/checking/inference (`*With` forms) consult a supplied registry, while the supported frontend entry `translateUnit` resolves struct-tag/`offsetof`/static-assert/array-size paths at `shippedRegistry` (the supplied-registry frontend parameterization `translateUnitWith` is an implementation parameterization exercised by `tests/layout/` and `tests/frontend/field-store/`, not a stable downstream contract interface), every field rule checks the node's entry against the consulted registry and requires `layoutOK`, and `layoutError?` names the struct and the first layout fault; the complete size/offset tables are the pinned pins (`docs/planning/wal-source-pin.md` §2, `docs/planning/pillow-source-pin.md` §2), not model data |
| Fall-off the end of a `void` body | C reaches the closing brace, which is `return;` | the model's body boundary faults `fellOffEnd`; the reader and the Cabs adapter emit the implicit `return;` as an explicit `ret none` on the emitted body's right spine, so the pinned bodies do not rely on a changed `stop` semantics |
| Floats | `Vfloat`/`Vsingle` and chunks | not modelled |
| Addresses | CompCert's `Ptrofs`, target pointer width | abstract blocks and byte offsets; no physical address |
| Resource failure | CertiRocq's GC may abort on exhaustion | allocation is total; no GC and no out-of-memory outcome |
| Code generation | Clight to assembly via CompCert | no code generation; the model ends at `Outcome` |

An out-of-contract extern call is deliberately unspecified by the
postcondition; it is recorded as a step so determinism and the interpreter stay
syntax-directed, not as a promise about the foreign code. The last row is the
scope decision this repository makes. A verified compiler
would need a lowering relation and a target semantics; a contract surface needs
the source semantics and a proof calculus. Sealean is the second, and the C
semantics it borrows is the same one a compiler would target.

## 9. Limits and trust

- A contract is stated over a core `Func` term. For the shipped JSON parser
  translation unit there is a checked front end: `Sealean/C/Frontend.lean`
  parses the admitted subset of `c/json_parser.c` and `c/json_parser.h`, and
  `Sealean/C/SourceSemantics.lean` elaborates the exact bytes at build time and
  has the kernel check that each emitted definition equals its proved model.
  The front end is trusted — the kernel checks the term equality, not that
  elaboration preserves C meaning — and it covers that translation unit only.
  Source-layer forms beyond the JSON unit's (`u32` and hexadecimal literals,
  casts, indexed address-of, `&`/`|`/`^`, shifts, `ptrCmp`, uninitialised
  declarations, `do`/`while`, `+=`, the reader's `*p++` lowering, the aggregate
  types with their field-load, field-address and array-decay nodes, the
  null-pointer constant forms (the integer constant zero, or `(T *)0` and
  `(void *)0`, as pointer initializers, assignments, returns, call arguments,
  explicit casts and `==`/`!=` comparisons lowered to pointer truthiness), and
  the library statement `externCall` with the `memcmp` and `bswap32`
  expressions) extend the checked subset; a translation unit that uses them is
  read by its own trusted reader. Nonzero integer-to-pointer conversions,
  pointer-to-integer conversions, relational pointer/null comparisons and
  pointer arithmetic on null remain excluded and outside the normalization
  rules. The kernel checks the emitted term's typing and shape
  controls, and for the WAL units it also checks execution theorems over the
  term — `walChecksum_correct`, `walDecodeFrame_correct`, and the decoder rows
  `scan_accept_row` and `scan_reject_row` over the prefix scan in
  `Sealean/Sqlite/Wal/Prefix.lean` — which are claims about the emitted term
  under the stated admissions, not about the C source's meaning. The scan's own
  equations and fold laws are properties of the format model, not of an
  execution. The WAL checksum unit is the first such translation unit:
  `Sealean/Sqlite/Wal/Program.lean` reads the pinned `c/sqlite/wal_pin.c` at
  elaboration time, strips comments, tokenizes, locates the unique
  `static void walChecksumBytes` definition,
  applies the pinned `BYTESWAP32` definition through the reader's fixed
  four-mask expansion with the pure argument substituted, lowers the
  `do`/`while` loop, `+=`, the hoisted `*aData++` temporary and the
  uninitialised `tmp` declaration, and annotates the body with `inferProgram`
  to emit `walChecksumProg`. The kernel checks that emitted
  term: `walChecksum_typed_check` typechecks it, `walChecksum_census` names the
  swapped loop, the 64-byte unrolled loop, the ordinary pair, the pointer test,
  the seed branch and both output stores in it, and
  `walChecksum_mutation_sensitive` requires a one-line data-dependent mutation
  of the pinned bytes to produce a structurally different program, and pins
  the seed operand each body names (`s2` in the pinned body, `s1` in the
  mutant). The reader refuses an unrecognised construct, a second definition,
  an unrecognised macro use, or a post-increment outside the admitted
  lowering, and the elaboration refuses a no-op mutation or an unchanged term.
  `tools/check_parser_source.sh` covers the JSON front end only, so the WAL
  source binding is the focused re-elaboration of
  `Sealean/Sqlite/Wal/Program.lean`; that reader is trusted, and the pinned
  bytes are read when that module is elaborated — a plain `lake build` does not
  track the included file, so elaborating the module again is what re-checks
  the emitted term.
  The decoder unit is the second such translation unit:
  `Sealean/Sqlite/Wal/Decoder.lean` reads the same pinned file at elaboration
  time, strips block comments, selects the `sqlite3Get4byte` branch as section
  6 describes (refusing a pin without it), parses the selected statements and
  the `walDecodeFrame` body into typed terms, and emits `walHelperProg`,
  `walDecoderPairProg` and the full `walDecoderProg` — the checksum function,
  the helper and the decoder. The reader omits the pinned `assert(...)`
  statements; the recorded build defines `NDEBUG`
  (`docs/planning/wal-source-pin.md` §2), which compiles `assert` out, so the
  omission is faithful to that configuration. The kernel checks that term:
  `walDecoder_typed_check` typechecks it, `walDecoder_census` names the pinned
  field reads, the index-0 stores, the salt `memcmp` at its frame offset, a
  `memcmp` compared against zero in either operand order, the hoisted
  short-circuit guard with each call's destination appearing in the test that
  directly follows it, the helper calls at their frame offsets and the
  five-argument checksum calls,
  and `walDecoder_mutation_sensitive` requires the one-line salt-offset mutation
  (`&aFrame[8]` to `&aFrame[16]`) to change the emitted program, through a
  complete structural equality and the census at both offsets.
  `walDecoder_walkers_discriminate` is the near-miss control for the two shape
  walkers: a bare `memcmp` used as a condition, a `memcmp` compared against a
  nonzero literal, and a call/`if` pair with no destination, no `&aFrame`
  argument and no test mentioning a bound temporary are each rejected, so the
  census establishes the relations it names rather than the presence of a node.
  `walGet4byte_run` is a concrete run of the emitted helper on a four-byte
  block: `declCell` allocates the fresh cell, `memcpy` fills it, and
  `__builtin_bswap32` of its index-0 load returns the big-endian word
  `0x00010203`, leaving the caller's block unchanged. The decoder elaboration
  re-runs on the pinned bytes for the same reason: a plain `lake build` does
  not track the included file.
  A source-span-carrying front end for arbitrary C, with adjacent contract
  attachment, is still open (section 10).
- The extended source forms of sections 5 and 6 — the four layout nodes,
  character constants, `SStmt.block`, `SStmt.declArray` with its braced
  initializer, the `for` lowering and statement-position inc/dec — are modelled
  in `Sealean/C/Source` and checked by `checkProgram`; the Cabs adapter that
  produces them is tested rather than proved (`docs/planning/c-frontend.md`),
  and the core `Stmt` relation and its theorems are unchanged. The adapter's
  boundary is exact: `&base->f` and field stores are admitted when the
  field resolves through the layout registry, with field compound assignment,
  statement-position post-increment/post-decrement and the `for`-clause
  post-increment update admitted only on an integral field and pointer-typed
  field updates refused by the pointer-compound rule; the focused harness
  `tests/frontend/field-store/` exercises these forms, the source-layer
  lowering, checking and inferred-term soundness results are kernel-checked,
  and the forms extend the admitted subset recorded here rather than a newly
  promised stable downstream route. The Cabs adapter's other lowerings —
  value-position post-increment to a hoisted `.decl`/`.assignOp` prelude and
  `@post` temporary, return of a call to existing `declUninit`/call/`ret`
  statements, string call arguments to a local `declArray` and `&name[0]`,
  void body fall-off to a terminal `.ret none`, and null-pointer coercion and
  equality/inequality lowering — emit only existing `SExpr`/`SStmt` nodes.
  String expressions outside call arguments (no string scalar type exists),
  designators, array parameters, struct definitions, file-scope objects,
  dotted member access, address-of other operands, unregistered fields/structs
  and size-mismatched layouts, pointer depth beyond one, `_Atomic`, and
  `break`/`continue`/`switch`/`goto` have no source-layer form and are refused
  before a term is built; the excluded structural forms keep the stable
  diagnostics and mechanical normalization rules in
  `docs/planning/c-frontend.md` §5.4. The coverage rows and the full boundary
  are recorded in `docs/planning/c-coverage.md`.
- Pointer order in these theorems is the source layer's `pointerOrder`
  (`Sealean/C/Source/Exec.lean`): it orders two pointers in one live block by
  offset only when both offsets lie in the allocation's extent (`[0, size]`,
  one past included), and faults `undefinedValue` for a dead block, an
  out-of-extent offset, or a cross-block pair. `walChecksum_correct` is sound
  on its admitted domain because each compared pair lies in one bounded
  admitted block, whose admission and loop invariants supply liveness and both
  offsets' in-extent facts. `walDecodeFrame_correct` does not use pointer
  ordering, so it makes no such claim. It approximates C's
  same-live-array-object rule by taking the block as the object unit. The
  trusted-reader boundary is explicit: the kernel checks the emitted term and
  the execution theorems over it, not that elaboration preserves C meaning; the
  projection is textual and the selected preprocessor branches are those
  recorded in the pin.
- The source layer's library and builtin contracts are its trust ledger: each
  is an assumption about the C library or compiler, recorded here rather than
  proved, and a contract that rests on one inherits it.
  - Modeled registry entries (`defaultExternRegistry`: `malloc`, `calloc`,
    `free`, `realloc`, `memcpy`) are proof-carrying transitions: each
    `ExternEntry.modeled` carries an executable transition and a proof that
    every precondition-satisfying call returns a postcondition-satisfying
    result, `externExecWith_modeled_post` states the postcondition from a
    successful call, and `defaultExternRegistry_assumptions = []` with
    `defaultExternRegistry_all_modeled = true` records that the registry adds
    no opaque trust assumption. Their contracts are stated in source `Mem`,
    whose allocation is total and has no out-of-memory outcome; `malloc` and
    `free` reuse `allocKernel`/`freeKernel` and their proved pre/post,
    `calloc`'s direct transition `callocExec` is proved by `calloc_satisfies`,
    and `realloc`'s direct transition `reallocExec` with its release-and-copy
    post is proved by `realloc_satisfies` with `reallocPost_ownership`.
    `memcpy` keeps the
    `.void`/`.undef` source result (`memcpyPost_result`), declares
    `bufferWrites := [0]`, and `memcpyPost_footprint` derives its destination
    footprint from `Contracts.copyBytes_frame`. `memcpyPre` also requires the
    source and destination ranges to be disjoint
    (`decide (Footprint.Disjoint (Footprint.range db doff n.toNat)
    (Footprint.range sb soff n.toNat))`), so overlapping copies lie outside
    the contract pre-domain and are unspecified by the contract; the unguarded
    `copyBytes`/`externExec` still runs sequentially if reached outside the
    contract. The `ExternEffect` `reads`/`writes` fields are static `Footprint`
    annotations, not runtime sets: these entries declare `∅` because their
    extents depend on argument values, and argument-dependent read/write
    extents are governed by `pre`/`post` (`memcpyPre`, `memcpyPost_footprint`,
    `reallocPre`, `reallocPost`), with `bufferWrites` naming written parameter
    indices. The trust boundary for `memcpy`'s byte semantics and obligations
    is the `memcpy` entry below; the modeled registry adds no other
    assumption. Modeled partial entries (`ExternEntry.modeledPartial`, built by
    `mkPartialModeled` or `mkNonReturningModeled`) are likewise modeled
    entries with a proved transition, `modeledPartial_partialRealized` deriving
    their contract's `PartialRealized` and `modeledPartial_shape` recording
    `exec? = none`, `assumptionId? = none` and `toKernel = none`;
    `trustBoundary_modeledPartial_mem` places them in `boundary.modeled` with
    no assumption. Their declared abort maps to `.error .undefinedValue` in
    `externExecWith`, has no `SStepAssumed` outcome
    (`no_ssStepAssumed_of_nonReturningCall`), and is not a returning post
    witness.
  - Assumed (opaque) registry entries carry `TrustLabel.assumed id` with a
    caller-visible assumption id (`ExternContract.assumptionId?`,
    `ExternEntry.assumptionId?`, `ExternRegistry.assumptions`). An opaque
    `ExternEntry` has no executable transition (`exec? = none`) and no
    `VerifiedKernel` (`toKernel = none`), and no theorem claims SeaLean
    implements it: a successful opaque call requires an explicit
    `ExternContract.Realized` hypothesis or postcondition witness
    (`opaque_call_under_assumption`, `AssumedCall`,
    `externOpaque_step_under_realized`); without one
    `externExecWith`/`externCallExecWith` faults `undefinedValue`, which
    `SStepWith.externCallFault` records as the refusal fault (no implementation
    is claimed). A successful opaque step exists only through `externOpaque`
    from an explicit witness, and `externOpaque_step_under_realized` yields the
    postcondition witness together with the `.seq .skip .stop` step state;
    because `SStepWith` is relational and claims no determinism, both the
    refusal `externCallFault` and the `externOpaque` step remain derivable when
    a witness is supplied. An absent entry faults `.unboundVariable` through
    `externResolveFault`. Extending a registry with an opaque
    entry records its assumption id (`ExternRegistry.assumptions_extend`);
    the entry is a new trust assumption, not a proof. The default registry
    contains no opaque entry. Non-returning and partial opaque declarations
    (`NonReturningPrimitive`, `declareNonReturning`, `addNonReturning`,
    `PartialPrimitive`, `declarePartial`, `addPartial`) lower through
    `mkNonReturningOpaque`/`mkPartialOpaque` to opaque entries carrying their
    `(name, assumptionId)` pair into `ExternRegistry.assumptions` and
    `trustBoundary.assumptions`, with `exec? = none` and `toKernel = none`
    (`declareNonReturning_trustBoundary_mem`, `declarePartial_trustBoundary_mem`,
    `addNonReturning_assumptions`, `addPartial_assumptions`). Their contracts
    carry an explicit `NonReturning` or `PartialRealized` predicate proof:
    `declareNonReturning_nonReturning` and `declareNonReturning_not_realized`
    show a non-returning primitive has no returning realization on a satisfiable
    precondition, `declarePartial_partialRealized` carries the caller's
    exclusive returning-or-abort partition, and
    `PartialNamedAssumption.partialRealized` exposes the same explicit
    hypothesis for composition. No implementation, runtime abort, OS, signal
    or exception semantics, and no `Fault` or `SOutcome` constructor, is
    claimed; `aborts` is a contract-level predicate.
  - The World-oriented contract layer in `ExternStep.lean` over
    `Sealean.Extern.rows` is a separate frozen-inventory projection and trust
    layer: it dispatches the frozen rows' contracts through
    `contractCall`/`ExternOracle` over `Sealean.Extern.World`
    (`externCallExecC`, `externCallExecO`, `contractCall_faithful`,
    `externCallExecO_faithful`), and its `Realized` hypotheses concern those
    external rows. The source `ExternRegistry` is a separate typed-call
    contract layer; the two layers do not duplicate or replace each other's
    trust assumptions, and `defaultExternRegistry` adds no assumption copied
    from the World layer. The reconciliation theorems record where they
    differ: `memcpyPost_footprint` links the source `memcpy` post to
    `Contracts.copyBytes_frame`, and `allocPost_not_CallEffect_Holds` proves
    that the World `CallEffect.Holds` fixes `m'.next = m.next` and therefore
    cannot express an allocation, which is why the source registry carries
    its own `ExternEffect` and contract vocabulary.
  - `memcpy` (`externCall "memcpy"`, `externExec`, and the modeled
    `memcpyEntry` in `defaultExternRegistry`): libc copies `n` bytes
    byte-wise from the source to the destination. The model's obligation is
    that the source range is initialized and the destination range is in
    bounds and writable; it performs the copy one `u8` load and store at a
    time, in increasing offset order. C leaves overlapping ranges undefined,
    and the model's byte order is the analogue of the libc one-pass copy, so no
    contract may depend on the overlap behaviour. The modeled registry entry's
    `memcpyPre` refuses overlapping source and destination ranges, putting them
    outside the contract pre-domain and unspecified by the contract, while the
    unguarded `copyBytes`/`externExec` still copies sequentially if reached
    outside the contract. The guarded write's extent is
    proved inside the destination capacity:
    `Contracts.memcpy_guarded_no_write_outside` states that a checked count
    `n.toNat ≤ capacity` plus a successful call through `guardedWrite` changes
    no byte outside `Footprint.range db doff capacity`, with
    `Contracts.externExec_memcpy_frame` and `Contracts.memcpy_within_capacity`
    the unguarded extent. The source-range initialization and
    destination-range in-bounds and writability obligations, and the overlap
    caveat above, remain this entry's trust assumptions.
  - `jpeg_read_scanlines` (`externCall "jpeg_read_scanlines"`): libjpeg's
    scanline read; a successful call returns `1` and writes
    `output_width * output_components` bytes at `state->buffer`. This is the
    named trust boundary of `docs/planning/pillow-source-pin.md` §9 item 2.
    The model does not execute the call (`externExec` has no entry): the
    emitted slice's run stops at the read statement, and no step of the call
    succeeds — a step into it faults, `undefinedValue` once its arguments
    evaluate (section 6). The write extent is P1's `ScanlineRead`; the extent
    itself is the trust assumption recorded here, and
    `Sealean.Pillow.Jpeg.scanline_guarded_no_write_outside` is the conditional law that
    consumes it: a passing geometry guard and a successful exact-extent read
    change no byte outside the row-buffer capacity
    `Footprint.range block off bytes`. The law's exact-extent premise is this
    trust entry, not a proved fact.
  - `jpeg_destroy_decompress` (`externCall "jpeg_destroy_decompress"`): libjpeg
    releases the decompression context; the model does not execute it
    (`externExec` has no entry). The P2 slice's executed error row is the
    return, and the reader requires the pinned destroy call between the guard
    and `state->state++;` without emitting it; it has its own typed statement,
    `jpegDestroyStmt`.
  - `memcmp` (`SExpr.memcmp`): libc compares two byte ranges. The model reads
    all `n` bytes of each and yields `0` exactly when the ranges are equal and
    `1` otherwise; it does not model C's negative/positive sign convention,
    which the admitted bodies never observe (they compare against zero).
  - `__builtin_bswap32` / `BYTESWAP32` (`SExpr.bswap32`): the compiler's
    byte-reversal of a canonical 32-bit word, with the pinned macro's four
    masked bytes exchanged. The model's `bswap32Word` is that arithmetic, and
    the load feeding it is the little-endian `u32` load of the promoted cell.
  - The promoted cell (`SStmt.declCell`): an address-taken local's effective
    type is the declared type and its alignment is the type's (`alignOf`), at
    offset 0 of its own block, so a `u32` read through it is an aligned
    little-endian `u32` load. The reader promotes a local only when the body
    takes its address; the pinned helper's `x` in `memcpy(&x,p,4)` is the
    cell.
  - The reader's branch selection and lowerings: `sqlite3Get4byte` is emitted
    from the `SQLITE_BYTEORDER==1234 && GCC_VERSION>=4003000` branch (the
    `memcpy`-then-`__builtin_bswap32` form), which is the selected pinned
    configuration; the reader is trusted machinery, and the kernel checks the
    emitted term rather than that the branch was chosen correctly. The decoder
    reader's condition-call hoisting order, its nested-`if` short-circuit, its
    `*p` index-0 lowering and its address promotion are part of the same trust:
    `walDecoder_census` checks the emitted statements' shape, not that the
    reader read the C correctly.
- The Pillow JPEG decoder unit is the third such translation unit:
  `Sealean/Pillow/Jpeg/GuardProof.lean` emits the 13.0.0 slice's geometry guard
  and `jpeg_read_scanlines` call and the 12.3.0 slice's unguarded read over the
  pinned spans, types both, and checks execution theorems over the emitted
  terms. The emitted 13.0.0 slice returns the i32 word for `-1` on a firing
  geometry (`jpegPatched_guard_fires_returns_error`,
  `sof3_patched_returns_error`) and reaches the read on a passing one
  (`jpegPatched_guard_passes_reaches_read`, `pass_patched_reaches_read`), while
  the 12.3.0 slice's SOF3 read reports a 1200-byte write that exceeds the
  600-byte row buffer (`sof3_vulnerable_overrun`); the model does not execute
  the call. The kernel checks the emitted terms and these
  theorems, not the reader: the projection is the trusted boundary stated
  above, and libjpeg's write extent is the named trust entry for
  `jpeg_read_scanlines`.
- Nothing here claims that a C compiler compiles the modelled function to the
  behaviour of the model. That is a correspondence theorem, not part of this
  deliverable.
- Determinism is proved (`Step_iff_stepFun`, `HaltsTo_deterministic`,
  `run_deterministic`); `FaultFree` remains a separate contract component, and
  `satisfiesTotal_verified` composes the two into `Verified`.
- There is no global environment, no recursion and no struct layout function.
  The store frame rule exists: `store_frame` (`Sealean/Proofs/Hoare.lean`)
  concludes a separating conjunction over `Assertion.star` and
  `Footprint.Disjoint`, with the explicit `Stable` preservation premise because
  `Assertion.holds` is opaque and its footprint does not determine it; the gap
  that premise records is stated in section 7.
- The model deliberately rejects forms rather than approximating them. An
  admitted program that uses a rejected form is a modelling gap to add with a
  test and an update to this document, not something to widen silently.

## 10. Open items

1. Determinism and existence of a step are proved (`Step_iff_stepFun`,
   `HaltsTo_deterministic`, `run_deterministic`); `satisfiesTotal_verified`
   composes `SatisfiesTotal` and `FaultFree` into `Verified`.
2. Assignment, sequence, store and return rules are stated and sound against
   `Step` (`Sealean/Proofs/Hoare.lean`), and the loop rule is stated over the
   triple (`while_triple`, `Sealean/Proofs/While.lean`). The `ite`, extern,
   block, `break` and `continue` rules remain open, and so does a statement
   rule for calls; the call step and its frame continuation are in place
   (section 6).
3. Add a global environment and recursion, and compose contracts across calls;
   the call rule and its frame continuation are in place.
   Allocation and release are extern kernels with freshness, extent and release
   contracts (section 4); allocation is total, with no out-of-memory outcome.
4. The struct layout is delivered as the front end's extensible accessed-field
   registry: `LayoutRegistry` is the registry interface, the shipped default
   `shippedRegistry := structInfo` holds the pinned `Wal`/`WalIndexHdr`,
   Pillow JPEG (`ImagingCodecStateInstance130`,
   `ImagingCodecStateInstance123`, `JPEGSTATE`, `jpeg_decompress_struct`) and
   newuidmap (`passwd`, `map_range`) entries and no `sync_sem_t` entry,
   `LayoutRegistry.extend` layers a supplied registry over a base, source
   typing/checking/inference (`*With` forms) consult a supplied registry, and
   the legacy frontend entry `translateUnit` resolves the struct-tag,
   `offsetof`, static-assert and array-size paths at `shippedRegistry`; the
   registry-aware frontend entry `translateUnitWithExtern` (and its internal
   `translateUnitWith` parameterization, exercised by `tests/layout/` and
   `tests/frontend/field-store/`) supplies both the layout registry and an
   `ExternRegistry`, and is the public C-text route for registry-only calls;
   every field rule checks its node against the consulted entry and requires
   `layoutOK`, and `layoutError?` names the struct and the first layout fault.
   What remains open is a complete layout
   function for arbitrary structs, deriving the full size/offset table from
   declarations instead of holding the accessed projection; the complete
   pinned tables stay in `docs/planning/wal-source-pin.md` §2 and
   `docs/planning/pillow-source-pin.md` §2, and the newuidmap entries rest on
   the pinned `lib/idmapping.h:14-18` declaration and the host C library's LP64
   `pwd.h` record (`docs/planning/newuidmap-source-pin.md` §2).
5. Addressable locals are closed: a local whose address is taken is promoted by
   the reader to a cell (`declCell`), and its reads, writes and address are the
   indexed lvalue at 0 and the cell pointer, so `&x` no longer restricts the
   admitted subset to register-only locals. The register-local `&x` fault
   remains for a local the reader did not promote.
6. Extend the C front end beyond the shipped translation unit: a parser and
   elaborator for the admitted surface that carries source spans and attaches
   adjacent Lean contracts to functions. The shipped JSON parser is already
   elaborated: the five required definitions `json_parse`, `json_lex`,
   `json_machine`, `grammar_step` and `scan_number` have their kernel-checked
   term equalities, the remaining helper bodies have their own source-body
   theorems, and section 9 states the boundary. The WAL checksum unit and the
   decoder unit each have a module-specific reader that emits their bodies and
   carries a mutation control; a reader for either unit that carries source
   spans and attaches adjacent contracts is not yet built. The general front
   end and contract attachment remain open.
7. Extend the frame rule to access confinement. The preservation half is
   delivered (`store_frame`, section 7); what remains is a postcondition that
   states exactly which footprint was written and a trace or effect projection
   for out-of-footprint access.
8. If a compiler claim is ever wanted, add a translation-validation bridge to
   CompCert's Clight rather than a new code generator. That is a separate
   scope decision, not an extension of this document.
9. The typed library-call contract registry is delivered (`ExternContract`,
   `ExternRegistry`, `resolveTypedCall`, `checkCallTypes`,
   `defaultExternRegistry`, section 6): `malloc`, `calloc`, `free`, `realloc`
   and `memcpy` are modeled entries with proved transitions and effects, a
   downstream module can extend the registry with an opaque contract carrying
   a visible assumption id and check/infer calls through it, and missing or
   mismatched contracts fail by symbol name in the resolution diagnostics.
   Declared non-returning and partial outcomes are also delivered:
   `ExternContract.aborts` defaults to no aborting input, `Realized` and the
   returning `OpaquePrimitive`/`NamedAssumption` API are unchanged,
   `ExternEntry.modeledPartial` and `mkPartialModeled`/`mkNonReturningModeled`
   carry proved `ExternRun` transitions and explicit `PartialRealized`
   evidence, `mkNonReturningOpaque`/`mkPartialOpaque` and the
   `NonReturningPrimitive`/`PartialPrimitive` declarations keep non-returning
   and partial opaque contracts as visible assumptions with explicit
   `NonReturning`/`PartialRealized` proofs, and `CallStepAdmissible`,
   `SStepAssumed`, `NonReturningCall`, `SReachesNonReturningWith` and
   `AbortsWith` exclude every outcome at a declared-aborting call and record
   reachability of the declared non-returning outcome. What remains open is the
   model boundary around this layer: no
   out-of-memory, `errno`, or null-return branch is modelled (`Mem.alloc` is
   total and `Mem` carries no `errno`; `FailureEffect` records the declared
   failure contract only, and out-of-precondition faults stay unspecified);
   the legacy C frontend (`translateUnit`/`translateUnitWith`) and admission
   checker remain on `libSig` and are not parameterized by an `ExternRegistry`;
   the additive registry-aware C-text route (`translateUnitWithExtern` and the
   registry-aware pinned-slice/candidate commands) translates registry-only
   names without manual `SStmt.externCall`/`UStmt.externCall` construction; and
   a successful opaque call requires
   an explicit `ExternContract.Realized` hypothesis or postcondition witness
   (`AssumedCall`, `externOpaque`), with no executable transition
   (`exec? = none`) and no runnable oracle for opaque entries; without such a
   witness `externExecWith`/`externCallExecWith` faults `undefinedValue`,
   recorded as the `externCallFault` refusal step (no implementation is
   claimed), while `SStepWith` is relational and claims no determinism, so a
   supplied witness leaves both the refusal `externCallFault` and the
   `externOpaque` step derivable. The model boundary also leaves two
   vocabulary limits explicit: `memcpyPre` restricts the contract to disjoint
   source and destination ranges, so overlapping copies are outside the
   pre-domain and unspecified by the contract (the unguarded
   `copyBytes`/`externExec` still runs sequentially), and `ExternEffect`'s
   `reads`/`writes` are static `Footprint` annotations rather than runtime
   read/write sets, with default `∅` for argument-dependent extents and
   `bufferWrites` naming written parameter indices while dynamic extents live
   in `pre`/`post`, since no dynamic footprint field is added. A World-layer
   `CallEffect` vocabulary
   that can express allocation also remains open
   (`allocPost_not_CallEffect_Holds`).

## References

- Zoë Paraskevopoulou, [The CertiRocq Verified Compiler](https://zoep.github.io/blog/2026/12/04/certirocq-verified-compiler/), 2026.
- CertiRocq, [`theories/Codegen/pipeline_correctness_C.v`](https://github.com/CertiRocq/certirocq/blob/main/theories/Codegen/pipeline_correctness_C.v).
- CompCert, [`cfrontend/Clight.v`](https://github.com/AbsInt/CompCert/blob/master/cfrontend/Clight.v), [`common/Values.v`](https://github.com/AbsInt/CompCert/blob/master/common/Values.v), [`common/Memdata.v`](https://github.com/AbsInt/CompCert/blob/master/common/Memdata.v), [`common/Memory.v`](https://github.com/AbsInt/CompCert/blob/master/common/Memory.v).
