# newuidmap object model and LP64 layout

This page states the C object model the newuidmap refinement's importer types
denote: the LP64 type vocabulary, the record/union/bitfield/enum/function-pointer
layout, the allocation, store, load and initialization rules, and the effective
type and byte views. It is the ABI and object-model item of
[ROADMAP.newuidmap-refinement.md](ROADMAP.newuidmap-refinement.md); the admission
study and its frozen tables are
[newuidmap-refinement-admission.md](newuidmap-refinement-admission.md), and the
scope decision is in [ROADMAP.md](ROADMAP.md).

It is a model, not a compiler interface. There is **no compiler/ABI correspondence**
claim: the LP64 widths, record layouts and bitfield positions
are the model's own rules, checked against the observations in the admission
study's frozen tables, and the tables remain observations of one recorded host
and toolchain. The model's typing, memory and layout are SeaLean's.

## 1. Status and what this page owns

The page owns the object-model layer under `Sealean/Core` and the source bridge
under `Sealean/C/Source`. It does not change the existing C source semantics
(`Ty`, `STy`, `SExpr`, `SStmt`, and their proofs), the Clang importer, or the
admission tables. The source subset keeps its meaning; the object model is the
type vocabulary and memory semantics for the vocabulary the subset cannot
express, and every existing type embeds into it.

The layer is additive:

- `Sealean/Core/OTy.lean` — `OTy`, the layout vocabulary, `packStruct` and
  `packUnion`, and the layout laws.
- `Sealean/Core/ObjMem.lean` — effective-type memory, scalar store/load, the
  byte view, width-1 bitfields, aggregate initialization, compound literals and
  the varargs cursor.
- `Sealean/C/Source/Abi.lean` — `ofSTy`, the nine admitted record definitions,
  the enum tags, and the pinned layout rows.

No existing module imports these; `lake build` compiles them because the
library glob is `Sealean.*`.

## 2. Assumptions

1. **LP64.** `char` is 1 byte, `short` 2, `int` 4, `long` 8, a pointer 8,
   `size_t` 8, `uid_t`/`gid_t`/`mode_t` 4, `_Bool` 1. An array is its element
   size times its length; a record carries the size and alignment its definition
   records; an enum is its base type's size and alignment; a function type is
   not an object. A record or union field whose type has alignment 0 is a
   malformed type: `packStruct` and `packUnion` refuse it (`none`) rather than
   pack it, so every successfully packed layout has positive field alignment.
2. **plain char is signed on x86-64 gcc.** A plain or `signed char` is `.i8`
   in the model; `unsigned char` and `_Bool` are `.u8`. `short`/`unsigned short`
   are `.i16`/`.u16`.
3. **One recorded profile.** The record set, offsets and bit positions come from
   the configured build and Clang layout dump of
   [newuidmap-refinement-admission.md](newuidmap-refinement-admission.md) §3-§6,
   under the pinned source, profile, gcc and clang. A different profile or
   toolchain is different evidence, not a change to the model.
4. **The tables are observations, not axioms.** `c/newuidmap/admission/layouts.tsv`
   (44 rows over nine records), `constructs.tsv`, `target.tsv` and the page
   digests are the checked observations; the model's `packStruct`/`packUnion`
   rules produce them and the tests compare them, rather than assuming a
   compiler's output.
5. **Little-endian chunks.** The core `Chunk` encodes integers little-endian and
   pointers as eight fragments; the object model reuses that representation.
6. **Enum base.** `subid_type` and `subid_status` are modelled at `.i32`, the
   observed 4-byte underlying type. The model makes no further claim about an
   implementation-chosen enum base.
7. **A bitfield run fits one storage unit.** A maximal run of bitfields shares
   one storage unit of its base type at an aligned offset; the run's total width
   must not exceed `8 * sizeOf base`. The **bitfield width ≤ 8 within one byte**
   is the operation's bound; the checked bitfield laws are width 1.
8. **Function pointers are eight-byte pointer objects.** A function type is not
   an object; `T (*)(...)` is `.ptr (.func ...)` and stores/loads through the
   pointer chunk. A **function-pointer call is not modelled**.
9. **`va_list` is a cursor.** In the model's terms, va_list is a cursor; the
   varargs layer is an argument list with an index, and it models no calling
   convention, no register/stack split and no bytes of a C library `va_list`.
10. **No union and no designated initializer in the pinned profile.** There is
    no union in the pinned profile, and there is no designated initializer in
    the pinned profile; both are modelled and tested on the object model's own
    fixtures so the importer has a rule for the constructs the grammar admits.
    The pinned program's compound literals and aggregate initializers are
    covered by the initialization rules.
11. **Pointer provenance.** A pointer is a block identity and a byte offset.
    Block `0` is null and never allocated; a one-past offset is a valid pointer
    value and is not dereferenceable. The object model does not add a second
    provenance notion.

## 3. Pinned inputs

The layout pins are transcribed from the frozen table
`c/newuidmap/admission/layouts.tsv` and checked by `abiLayoutPins`; the tests
also diff the model's emitted rows against that file. The construct anchors are
`c/newuidmap/admission/constructs.tsv` (`bitfield`, `function-pointer`, `enum`,
`compound-literal`, `init-list`, `struct-def`). The nine records are:

| Record | Size | Align |
|---|---:|---:|
| `commonio_entry` | 40 | 8 |
| `commonio_db` | 1088 | 8 |
| `commonio_ops` | 56 | 8 |
| `subid_nss_ops` | 40 | 8 |
| `map_range` | 24 | 8 |
| `cleanup_info_mod` | 24 | 8 |
| `itemdef` | 16 | 8 |
| `subid_range` | 16 | 8 |
| `subordinate_range` | 24 | 8 |

The bitfields are the five `commonio_db` flags at byte 1080, bits 0-4
(`changed`, `isopen`, `locked`, `readonly`, `setname`), and
`commonio_entry.changed` at byte 32, bit 0; all are `_Bool` width 1. The
function-pointer members are the `commonio_ops` table and the `subid_nss_ops`
table; the enums are `subid_type` and `subid_status`.

## 4. Types and layout

`OTy` is the object-type vocabulary: `void`, the LP64 integers
`i8 u8 i16 u16 i32 u32 i64 u64`, `ptr`, `array t n`, `record name size align`,
`enum name base`, and `func ret params variadic`. A record's field table is a
`RecordDef` of `Field`s; a `Field` has a name, its `OTy`, and an optional
bitfield width. `FieldLayout` is a packed member: its byte offset, its type (the
storage-unit type for a bitfield), its relative bit offset and width.

`packStruct` lays out a declaration in field order:

- an ordinary field is placed at `alignUp current (alignOf ty)`, and the cursor
  advances by `sizeOf ty`;
- a maximal run of bitfields is placed in one storage unit of the first field's
  base type at `alignUp current (alignOf base)`; each member's bit offset is the
  running width, and a run whose total width exceeds `8 * sizeOf base` is
  refused;
- the record's alignment is `max 1 maxAlign` and its size is
  `alignUp cursor maxAlign`.

 `packUnion` places every member at offset 0, refuses a bitfield member, and
 sets the size to `alignUp (max member size) (max member align)` with alignment
 `max 1 (max member align)`; the union size is alignUp of the maximum member size.
 `packRecord` dispatches on the record's kind.

The laws are:

- `packStruct_sound`: the alignment is positive and divides the size; every
  member's extent is within the record; every member offset meets its type's
  alignment; every bitfield's relative bit offset plus width fits its storage
  unit.
- `packStruct_nonoverlap`: distinct ordinary members have disjoint byte ranges,
  an ordinary member does not intersect a bitfield storage unit, and two
  bitfields share a unit only when they are members of one run (same offset and
  storage type).
- `packUnion_sound`: the alignment is positive and divides the size, every
  member is at offset 0, and every member's size is within the union's.

The nine `RecordDef`s and the 44 pinned `FieldLayout` rows are in
`Sealean/C/Source/Abi.lean`; `abiLayoutPins` states that each pin's
`packRecord` is exactly its recorded size, alignment and field rows. The
`--layouts` test group emits the model's 44 rows and diffs them against
`c/newuidmap/admission/layouts.tsv`; the table is read, never edited.

## 5. Allocation, store and load

`ObjMem` is the core `Mem` plus a per-byte effective-type annotation
`eff : Block → Offset → Option OTy`. The annotation records the type a byte was
most recently written at; a load interprets the bytes at the requested type and
does not enforce C's aliasing rules as a dynamic check.

- `storeScalar m r t v` uses the chunk of `t`; it faults `badChunk` when `t` has
  no chunk, and otherwise stores through `Mem.store`. On success, every byte of
  `[r.off, r.off + sizeOf t)` has effective type `some t`; the frame law leaves
  every other cell and every other effective-type entry unchanged.
- `loadScalar m r t` uses the chunk of `t`; it returns the chunk's decoded value.
   So a signed load returns the signed interpretation of the stored word
   (`Chunk.interpret`), and a store of the canonical word `255` at `.i8` loads
   as `-1`. `Encodable t v` is the chunk's encodability (not `undef`; no undefined
  cell in the encoding) and `encoded t v` is the decoded value; `Canonical t v`
  is the chunk fixpoint (`v = encoded t v`). The scalar law states
  `loadScalar` after `storeScalar` is `encoded t v`, and the canonical corollary
  returns `v` when `v` is the fixpoint.
- `byteView m r len` returns the `len` memory cells at `r` as `List MemVal`; a
   dead or out-of-bounds range faults, and an undefined cell faults. Here
   pointer fragments are not bytes: a pointer's representation is eight
   fragments, and the byte view of a pointer has no byte encoding claim. `byteView_storeScalar` states that the
  view of a scalar store at its chunk size is the chunk's encoding.
- A bitfield is read and written through the byte at its storage-unit offset.
  `loadBit` extracts `width` bits at `bit`; `storeBit` performs a byte
   read-modify-write preserving the other bits. The checked bitfield law: width 1
   (`storeBit_loadBit` and `storeBit_frame`); `bitFits` refuses a field that
   crosses the byte or has zero width, and width 2 at bit 7 is refused.
- A union member is at offset 0, so the scalar store/load law applies to the
  member's own type; a load through a different member is the byte reinterpretation
  the core `Chunk` decode gives, not a value conversion.
- An enum uses its base type's chunk. A function pointer uses the pointer chunk;
  `funcPtr_store_load` states the round trip. There is no function-pointer call
  in this item.

Allocation is the core `Mem.alloc`: a fresh block of `sizeOf t` undefined,
writable bytes, aligned at offset 0 of the block. A compound literal allocates
the packed record size at the next block, zero-fills and initializes it, and
returns the fresh reference; `compoundLit_fresh` states the block identity is
`m.mem.next`, the next identity advances, the block was not live before and the
new block has the packed size and is writable. A one-past pointer is produced by
`Mem.ptrAdd` and is a valid value; a load or store at it faults `outOfBounds`.

## 6. Initialization and the varargs cursor

`initRecord m r d es` zero-fills the whole packed object at `r`, then applies the
initializer entries in order. An entry is a path and a value: an empty path is
the next positional member, `.field name` is a designated member, and
`.index i` selects a member by position; any other path is refused, and a
bitfield is written through `storeBit`. A later entry overrides an earlier one.
The laws are `initRecord_zero` (an empty initializer leaves all packed bytes
zero), `initRecord_designated` and its canonical corollary (a designated
ordinary member reads back the stored or decoded value), and
`compoundLit_fresh`.

`VaList` is an argument list and an index; `vaStart` opens at index 0,
`vaArg` returns the value at the index and advances, and an exhausted cursor
faults `undefinedValue`; `vaEnd` has no effect. `vaArg_advance` states the index
and value relation and `vaArg_exhausted` states the refusal. `va_list` is a
cursor, not a byte layout.

## 7. Laws and witnesses

Every law in this table is kernel-checked at the delivered revision.
`bash tests/frontend/abi/check.sh` exits 0 on the delivered bytes, and its
`Check.lean` census reports each of the 30 theorem names within the allowed
axiom set below, with no `sorryAx`; the concrete witnesses in the table name
the check's `--laws` and `--controls` rows, and a law with no direct row is
evidenced by the kernel census.

| Law | Statement | Witness |
|---|---|---|
 | `packStruct_sound` | alignment divides size; members in bounds, aligned; bitfields fit | the `commonio_db` and `commonio_entry` pins; the zero-alignment counterexample is refused |
| `packStruct_nonoverlap` | ordinary ranges disjoint; ordinary/bitfield and bitfield-run non-intersection | `pack-pins` + `ctrl-overlap` |
| `packUnion_sound` | aligned size; members at 0; within size | a `char[5]` + `int` union packs `(8,4)` |
| `storeScalar_eff` | the stored range's effective type is `t` | `.u64` store of 7 at `(1,0)` |
| `storeScalar_load` | the load is `encoded t v` | `.u64` 7; `.i8` 255 loads `-1` |
| `storeScalar_load_canonical` | a chunk fixpoint loads back | `.u64` 7 |
| `byteView_storeScalar` | the chunk view is the chunk encoding | `.u64` 7's eight little-endian bytes |
| `storeScalar_frame` | other cells and effective types unchanged | a store at `(1,0)` leaves `(1,8)` unchanged |
| `storeBit_loadBit` | width-1 store then load returns the bit | `commonio_db.changed` bit 0 |
| `storeBit_frame` | other bits of the byte unchanged | bit 1 after a bit-0 store |
| `enum_store_load` | enum round trip through the base chunk | `subid_status` `.i32` |
| `enum_store_load_canonical` | canonical enum round trip | `subid_status` value 2 (`pointer-enum`) |
| `funcPtr_store_load` | function pointer round trip | `subid_nss_ops.has_range` |
| `initRecord_zero` | empty init leaves zero bytes | `subordinate_range` |
| `initRecord_designated` | designated member loads the value | `subordinate_range.start` |
| `initRecord_designated_canonical` | a canonical designated value loads back | `designated` (canonical `.u64` values 5 and 7) |
| `compoundLit_fresh` | fresh block, next advances, packed size | the `compound-lit` row on `subordinate_range` |
| `vaArg_advance` | index and value relation | a two-argument list |
| `vaArg_exhausted` | exhausted cursor faults | index 2 of two arguments |
| `abiLayoutPins` | each pin is its `packRecord` | the nine pins |
| `ofSTy_size`/`ofSTy_align` | the source type's size/alignment is preserved | `array u32 2`, `struct map_range` |
| `abiRecord_coverage` | every registered name resolves | the nine tags in `Abi.lean`; the kernel theorem (no `--laws` row) |
| `resolveType_sound` / `checkTypeofLocal_sound` | the resolved type is the checked operand's type; the initializer is typed and assignable | `typeof(x)` at `.u32` accepted; a mismatched initializer refused |
| `resolveType_named` | a named type form resolves to itself | kernel census; the `typeof` controls |
| `resolveType_typeof` | a checked `typeof` operand resolves to its inferred type | `typeof` row |
| `checkTypeofLocal_typeof` | an accepted local's resolved type is the operand's type and the operand is typed | `typeof` row |
| `checkTypeofImport_sound` | the import's operand is typed and its initializer is typed and assignable | kernel census; `typeof` row |
| `checkTypeofLocal_objTy` | the resolved type embeds with `ofSTy` size and alignment | `ofsty` row + kernel census |

The axiom policy is the repository's: `propext`, `Classical.choice` and
`Quot.sound`, with no `sorryAx`. The runner's `Check.lean` census and the
worker receipt are the evidence for the delivered bytes.

## 8. The importer's types

`ofSTy` embeds the existing source-subset type: `void`, `u8`, `u32`, `u64`,
`int` (`.i32`), `long` (`.i64`), pointer, array and struct (as a record). The
object vocabulary the subset cannot express is the importer's target:

| C type | Object type |
|---|---|
| plain or `signed char` | `.i8` |
| `unsigned char`, `_Bool` | `.u8` |
| `short`, `unsigned short` | `.i16`, `.u16` |
| `int`, `unsigned int` | `.i32`, `.u32` |
| `long`, `unsigned long` | `.i64`, `.u64` |
| `size_t` | `.u64` |
| `uid_t`, `gid_t`, `mode_t` | `.u32` |
| `T *` | `.ptr (ofSTy T)` |
| `T[n]` | `.array (ofSTy T) n` |
| struct tag | `.record tag size align`, kind struct |
| union tag | `.record tag size align`, kind union |
| `enum tag` | `.enum tag .i32` |
| function declarator in object position | `.ptr (.func ret params variadic)` |
| bitfield declarator | a `Field` with `bitWidth = some w` |
| `FILE *` | `.ptr .void` |
| `va_list` | the `VaList` cursor, not a byte type |

The importer owns the Clang-to-Cabs mapping: attributes are dropped, `typeof`
and `_Generic` are desugared, project typedefs are retained and system typedefs
are expanded to the canonical type they name. Those are the importer's
conventions, not this model's claims; this page only fixes what the resulting
types denote.

The source typing and execution of the new constructs (char/short/enum/union
fields, function-pointer members, compound literals, initializers and varargs)
remains the importer and whole-program admission work; this item supplies their
object semantics, not their source terms.

`typeof(expr)` is a type form in this layer. The importer supplies the operand
as an untyped expression at the `typeof` syntax node; the resolver infers it
with the source typing algorithm and requires the inferred expression to check,
so the resolved type is the operand's `ExprTyping` type and not a guessed
spelling. The resolved `STy` embeds through `ofSTy`. A `typeof`-typed local
carries the same form and its initializer; the check accepts only when the
initializer's inferred expression checks and its type is assignable to the
resolved type, and refuses otherwise. The configured profile selects the
`typeof` branches at `lib/typetraits.h:14-24` (`maxof`/`minof`) and
`lib/alloc/malloc.h:22` (`sizeof(typeof ...)`). The interface from the importer
is the syntax node and its operand expression plus the initializer; R1 maps the
Clang `TypeOfExprType`/`TypeOfType`, and R2 resolves and checks. A
`PredefinedExpr` is a compile-time string constant used only for logging and is
not a typing concern; a `RecoveryExpr` is an import refusal and never reaches
this layer.

## 9. What this page does not claim

- No compiler, binary, ABI, linker, machine-code or kernel correspondence.
- No function-pointer call semantics; only the pointer object's storage.
- No varargs calling convention and no C library `va_list` byte layout.
- No union and no designated initializer in the pinned profile; their model
  rules are tested on the object model's own fixtures.
- No nested aggregate initializers or file-scope objects; those remain the
  source admission work.
- No `goto`, `switch`, `break`/`continue`, statement expressions, `_Generic`,
  atomics, string storage or call-in-expression; those are outside this item's
  vocabulary. `typeof` is a type form here, not a source execution rule.
- No `PredefinedExpr`/`RecoveryExpr` semantics: the former is a logging-only
  compile-time string, the latter an import refusal.
- No portability claim: the widths, offsets and bit positions are the recorded
  host's and toolchain's observations, checked by the model's rules.

## 10. Reproduction

All Lean runs on the pinned worker through the lane's remote runner; the host
runs no `lake`/`lean`. With the worktree synced and the pinned toolchain on the
worker:

```sh
$HOME/.elan/bin/lake build Sealean.C.Source.Abi
bash tests/frontend/abi/check.sh
```

The runner's groups are `--layouts` (the live diff against
`c/newuidmap/admission/layouts.tsv`), `--laws` (the concrete witnesses),
`--controls` (the mutated layout/law refusals) and `--docs` (this page's
required assumption and exclusion lines). A checkout with a local toolchain may
set `LAKE`; the check uses `$HOME/.elan/bin/lake` when it exists.

The delivered theorem census is `tests/frontend/abi/Check.lean`; the worker
receipt `$HOME/omp-proof receipt Sealean/C/Source/Abi.lean <evidence-dir>` binds
the source digest and import closure, and `$HOME/omp-proof axioms <evidence-dir>`
prints the per-theorem assumption census.

## References

- [newuidmap-refinement-admission.md](newuidmap-refinement-admission.md) — the
  admission study, the closure, the nine records and the frozen R4 target.
- `c/newuidmap/admission/layouts.tsv` — the 44 layout rows over the nine
  records.
- `c/newuidmap/admission/constructs.tsv` — the construct anchors, including the
  `bitfield`, `function-pointer`, `enum` and `compound-literal` rows.
- [newuidmap-source-pin.md](newuidmap-source-pin.md) — the source pin and the
  declared profile.
- [../c-semantics.md](../c-semantics.md) — the existing C source semantics and
  its `Ty`/`STy` vocabulary; this page is the object layer above it.
