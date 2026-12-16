# newuidmap allocation, reallocation and ownership contracts

This page is the normative record of the allocation layer of the SeaLean
`newuidmap` work, as stated and proved in `Sealean/Newuidmap/Alloc.lean`:
`calloc_T`, `xmalloc_T`, `free` and `reallocf_T` over the abstract heap of
`Sealean/Semantics/Alloc.lean`, the `struct map_range` layout and checked
extent, the initialized-region predicate behind a fault-free field load, the
initialized-prefix invariant of the output buffer, the failure outcomes, the
checked witnesses, and the axiom footprint of the 89 kernel-checked
declarations.

The pinned C source is shadow-utils 4.21.0-rc1 at commit
`038dee1daf6f100f1c5f290d70c0f2aff79c6b37`. The source closure, the LP64
target profile and the selected helper implementations are recorded in
`docs/planning/newuidmap-source-pin.md`; this page cites the pinned lines and
adds no new pin. The theory plan is
`docs/planning/sealean-newuidmap-theory-handoff.md`, and the work order is
`docs/planning/ROADMAP.newuidmap.md`.

## 1. Scope and boundary

The layer binds the pinned allocation helpers to the existing allocation and
release kernels. It makes no claim about libc internals, addresses, arenas,
headers, `sbrk`/`mmap`, the C compiler or a machine. The heap is the abstract
`Mem` of `Sealean/Core/Mem.lean`: a partial map from block identity to an
`Alloc` (extent, per-byte `MemVal`, per-byte write permission) and the next
unused identity. A fresh block is `Mem.alloc`'s `m.next`; `Mem.nextFresh m`
requires that identity to be non-null and dead.

The four contracts are **environment contracts**. They say what the caller may
assume about the helper; they do not model the helper's implementation. The
actual source executions that consume them are other layers: the parser and
conversion are N2/N4, the verifier is N9, and the serializer and write request
are N6/N10. This page supplies the representation and ownership facts those
layers instantiate.

- **`calloc_T`** (`lib/alloc/calloc.h:17-22`) is called at
  `lib/idmapping.c:49` as `calloc_T(ranges, struct map_range)`.
- **`xmalloc_T`** (`lib/alloc/malloc.h:27`, via `exit_if_null` at
  `lib/exit_if_null.h:26-45`) is called at `lib/idmapping.c:193` as
  `xmalloc_T(bufsize, char)`.
- **`free`** is called at `lib/idmapping.c:226` on the formatter buffer and at
  the parser's failure sites `lib/idmapping.c:63,70,77` on the checked mapping
  array. The helper library also has reachable null frees, for example in
  `append_uids` (`lib/subordinateio.c:955-966`).
- **`reallocf_T`** (`lib/alloc/reallocf.h:18-45`) occurs once in the pinned
  tree, in `append_uids` (`lib/subordinateio.c:968`). `append_uids` is called
  only from `find_subid_owners` (`lib/subordinateio.c:1030`), which is called
  only from the libsubid API (`libsubid/api.c:71`). `newuidmap` reaches
  `have_sub_uids` (`src/newuidmap.c:38`), which uses the NSS `has_range` hook or
  `have_range` (`lib/subordinateio.c:560-606, 638-651`), and never
  `find_subid_owners`. The `reallocf_T` contract is therefore part of the
  selected helper library but not of any `newuidmap` execution; no trace step
  or call rule is claimed for it.

## 2. Helper contracts at a glance

| Helper | Pinned definition | Contract added here | Consumption |
| --- | --- | --- | --- |
| `calloc_T(n, T)` | `lib/alloc/calloc.h:17-22` (`calloc(n, sizeof(T))`) | fresh, offset-0, zeroed block of `n * 24` bytes; refusal returns null and leaves the heap unchanged; zero-size pinned separately | `calloc_success`, `calloc_refusal`, `calloc_zero_size`, `calloc_step`, `calloc_refusal_step` |
| `xmalloc_T(n, T)` | `lib/alloc/malloc.h:18-27` (`mallocarray` → `reallocarray(NULL, n, size)`) | normal return is a fresh writable block of `n` bytes with undefined contents; failure is a named non-return; the size is representable before the call | `xmalloc_normal`, `xmalloc_step`, `XmallocExit`, `xmalloc_exit_step`, `xmalloc_exit_no_return` |
| `free(p)` | C library, reached through the parser and formatter | null is a no-op; a live base is consumed, its region invalidated, and unrelated allocations and the next identity preserved | `freeCKernel`, `freeC_null_step`, `freeC_live_step`, `free_consumes`, `free_preserves_other` |
| `reallocf_T(p, n, T)` | `lib/alloc/reallocf.h:18-45` (`reallocarrayf(p, n ?: 1, size ?: 1)`; frees `p` when the result is null) | success moves the common prefix to a fresh block, invalidates every old alias, and adds undefined storage; failure releases the original and returns null; null input allocates; zero count normalizes to one element | `reallocf_success`, `reallocf_prefix`, `reallocf_aliases_invalid`, `reallocf_failure`, `reallocf_releases_original`, `reallocf_null_input`, `reallocf_zero_size` |

All four kernels live in `Sealean/Newuidmap/Alloc.lean`. The module imports
exactly `Sealean.Semantics.Alloc`, `Sealean.Newuidmap.Policy`, `Init.Omega` and
`Init.Data.List.Lemmas`. `Sealean/Semantics/Alloc.lean`, `Core/Mem.lean` and
`Core/Stmt.lean` are unchanged; the new heap operations are definitions in this
module.

## 3. Layout, stride and extent

`struct map_range` is three `unsigned long` fields (`lib/idmapping.h:12-17`).
On the recorded LP64 profile each is 64 bits, so the stride is 24 bytes and the
record has 8-byte alignment. The module names the layout and proves that a
field access at `k * 24 + o`, with `o` in `{0, 8, 16}`, is 8-aligned and lies
inside the checked array extent:

```lean
def mapRangeSize : Nat := 24
def mapRangeUpper : Nat := 0
def mapRangeLower : Nat := 8
def mapRangeCount : Nat := 16
def mapRangeArrayExtent (ranges : Nat) : Nat := ranges * mapRangeSize

theorem mapRange_element_field_aligned {k o : Nat} (ho : o % 8 = 0) :
    (k * mapRangeSize + o) % 8 = 0

theorem mapRange_extent_covers_field {n k o : Nat} (hk : k < n) (ho : o < mapRangeSize) :
    k * mapRangeSize + o < mapRangeArrayExtent n
```

The array extent is the `size_t` product `ranges * 24`. The admitted `ranges`
comes from the real argument-count arithmetic, not an assumption: `newuidmap`
computes the range count from `argc` (`src/newuidmap.c:139`) and passes it to
`get_map_ranges`. Under `2 ≤ argc`, `((argc - 2) + 2) / 3 = argc / 3`; with
`argc` a 32-bit `int`, `ranges ≤ 2^31 - 1`, so the extent is at most
`24 * (2^31 - 1) < 2^64`:

```lean
theorem rangesOf_eq_c {argc : Nat} (h : 2 ≤ argc) : ((argc - 2) + 2) / 3 = rangesOf argc
theorem rangesOf_bound {argc : Nat} (h : argc ≤ 2 ^ 31 - 1) : rangesOf argc ≤ 2 ^ 31 - 1
theorem mapRangeArrayExtent_le_u64Max {ranges : Nat} (h : ranges ≤ 2 ^ 31 - 1) :
    mapRangeArrayExtent ranges ≤ u64Max
```

## 4. Buffer size

`write_mapping` computes the serialization buffer size before the allocation
(`lib/idmapping.c:192-193`):

```c
bufsize = (ULONG_DIGITS + 1) * 3 * ranges + 1;
pos = buf = xmalloc_T(bufsize, char);
```

`ULONG_DIGITS` is `((WIDTHOF(unsigned long) + 9) / 10) * 3`
(`lib/idmapping.c:85-93`), and `WIDTHOF` is `sizeof(x) * CHAR_BIT`
(`lib/sizeof.h:27`), so the expression is `size_t` arithmetic; `bufsize` is a
`size_t` (`lib/idmapping.c:119`). On the recorded profile `ULONG_DIGITS = 21`,
so `bufSize ranges = 66 * ranges + 1`. The module proves positivity and both
admission strengths:

```lean
def ulongWidth : Nat := 64
def ulongDigits : Nat := ((ulongWidth + 9) / 10) * 3
def bufSize (ranges : Nat) : Nat := (ulongDigits + 1) * 3 * ranges + 1

theorem bufSize_int_bound {ranges : Nat} (h : ranges ≤ 32535128) :
    0 < bufSize ranges ∧ bufSize ranges ≤ 2 ^ 31 - 1
theorem bufSize_u64_bound {ranges : Nat} (h : ranges ≤ 2 ^ 31 - 1) :
    0 < bufSize ranges ∧ bufSize ranges ≤ u64Max
theorem bufSize_int_bound_of_argc {argc : Nat} (h : argc ≤ 97605386) :
    0 < bufSize (rangesOf argc) ∧ bufSize (rangesOf argc) ≤ 2 ^ 31 - 1
```

The `int`-ceiling form is a conservative environment admission
(`argc ≤ 97605386`); the typing-correct statement is the `u64Max` bound, and
both hold under the recorded profile. The serializer's advancing position and
the equality `pos - buf = sum of segment lengths` are N6's contract; this layer
supplies the representable extent and the initialized prefix those bytes occupy.

## 5. Heap vocabulary

The layer adds these definitions without changing the core semantics:

| Name | Reading |
| --- | --- |
| `Alloc.zeroed size` | an allocation of `size` bytes, every cell `.byte 0`, wholly writable |
| `Alloc.Zeroed blk len` | every byte below `len` is `.byte 0` |
| `Alloc.Initialized blk off len` | every byte of `[off, off+len)` is a concrete `.byte u`; it excludes `.undef` and pointer fragments |
| `Mem.InitializedRange m b off len` | block `b` is live, `off + len` is inside its extent, and the block is `Initialized` there |
| `Mem.allocZeroed m size` | allocate `m.next` as `Alloc.zeroed size`, advance the identity |
| `Alloc.prefixOf src size` | the first `min size src.size` bytes of `src`, `.undef` beyond, writable |
| `Mem.allocPrefix m src size` | allocate a fresh block holding `Alloc.prefixOf src size` |
| `Mem.releaseBlock m b` | `m` when `b = 0`, otherwise `Mem.free m b` |
| `Mem.reallocTo m b src size` | `allocPrefix` followed by `releaseBlock` of `b` |
| `Mem.writeBytes m b off bs` | write the concrete byte list `bs` at `off`; out-of-bounds or read-only faults |
| `Owned m p` | `p` is a non-null base pointer of a live block |
| `XmallocExit args m` | the argument size is admitted and the heap's next identity is not allocatable |

`Alloc.Initialized` is deliberately stronger than "not `.undef`": it admits only
concrete bytes, which is what a zeroed record and the formatted output buffer
hold. A pointer cell inside an initialized region is outside this predicate; a
later need for one is a new predicate, not a weakening of this one.

## 6. `calloc_T`

The success outcome is a fresh, offset-0, zeroed block of the checked extent;
the refusal outcome is the null pointer with the heap unchanged. The kernel
branches on `Mem.nextFresh` and is governed by its named contract:

```lean
def callocPre (args : List Val) (m : Mem) : Bool :=
  (callocSizeOf args).isSome

def callocPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ size : Nat, callocSizeOf args = some size ∧
    ((Mem.nextFresh m = true ∧ FreshRegion m size (.byte 0) v m')
     ∨ (Mem.nextFresh m = false ∧ v = .ptr 0 0 ∧ m' = m))

theorem callocKernel_satisfies : Kernel.Satisfies callocKernel
```

`FreshRegion m size fill v m'` packages freshness (the block is `m.next`,
non-null, previously dead), the advanced identity, the frame on every other
block, the exact extent, the per-cell `fill`, no cell at or beyond the extent,
and per-byte writability. The success and refusal call rules are
`calloc_step` and `calloc_refusal_step`; both are instances of the existing
`Step.extern` rule, so the helper is bound to the same call semantics as any
other extern kernel.

**Zero size.** `argc = 2` admits `ranges = 0`, so `calloc_T(0, struct
map_range)` is reachable. The recorded environment returns a unique non-null
pointer; the model therefore allocates a fresh non-null block of extent 0 with
no readable cell (`calloc_zero_size`). The C standard also permits `NULL` for a
zero-size request; that alternative is outside this contract, and the parser's
existing null check is the failure path for it.

**Parser record.** Because `calloc` zeroes every byte, every field of every
record is concrete before the parser writes anything. The parser's `.u64`
stores preserve that invariant, and a consumer's field load cannot fault
`uninitializedRead`:

```lean
theorem Mem.load_of_bytes {m : Mem} {c : Chunk} {b : Block} {o : Offset} {blk : Alloc}
    (hblk : m.blocks b = some blk) (hbound : o + c.size ≤ blk.size)
    (halign : o % c.align = 0) (hbytes : blk.Initialized o c.size) :
    ∃ v : Val, m.load c b o = .ok v

theorem mapRange_store_preserves {m m' : Mem} {b : Block} {o : Offset} {x : Int} {n : Nat}
    (hn : 1 ≤ n) (hbytes : Mem.InitializedRange m b 0 (mapRangeArrayExtent n))
    (hs : m.store .u64 b o (.int x) = .ok m') :
    Mem.InitializedRange m' b 0 (mapRangeArrayExtent n)
```

`mapRange_field_load` and `mapRange_record_load` are the consumer forms for
`upper`, `lower` and `count`. The conversion language that produces the stored
values is N2's contract.

## 7. `xmalloc_T`

`xmalloc_T` is malloc followed by `exit_if_null`. The normal return is the
existing allocation kernel's fresh, writable, wholly undefined block of the
requested extent; `xmalloc_normal` restates that postcondition for the wrapper
and `xmalloc_step` gives the call rule. The wrapper's failure branch is not a
return:

```lean
def XmallocExit (args : List Val) (m : Mem) : Prop :=
  (allocSizeOf args).isSome = true ∧ Mem.nextFresh m = false

theorem xmalloc_exit_step ... (h : XmallocExit vs m) :
    Step ⟨env, m, .extern xmallocVerified args dest, k⟩ (.fault .invalidPointer)

theorem xmalloc_exit_no_return ... (h : XmallocExit vs m) :
    ∀ o : Outcome, Step ⟨env, m, .extern xmallocVerified args dest, k⟩ o →
      ∃ f : Fault, o = .fault f
```

The semantics has no process-exit state and no non-return extern rule, so the
exit is a named predicate plus the consequence that the call has no returning
step: no value is bound and the caller cannot proceed as if the allocation
succeeded. `Fault` gains no constructor; `Step` gains no rule; `exit(13)` stays
an environment fact (`lib/exit_if_null.h:26-45`). "Allocation failure" here means
the heap's refusal condition, not real memory exhaustion.

**Initialized prefix.** The formatter appends to the buffer and hands
`pos - buf` bytes to `write_full` (`lib/idmapping.c:197-217`). The invariant is
stated for any already-formatted byte list, so the serializer can instantiate
it without this module importing N6:

```lean
theorem Alloc.writeBytes_bytes {blk : Alloc} {len : Nat} (h : blk.Initialized 0 len)
    {bs : List UInt8} :
    (blk.writeBytes len bs).Initialized 0 (len + bs.length)

theorem Mem.writeBytes_bytes ... (hbytes : blk.Initialized 0 len)
    (hs : m.writeBytes b len bs = .ok m') (hblk' : m'.blocks b = some blk') :
    blk'.Initialized 0 (len + bs.length) ∧ blk'.size = blk.size
```

The prefix grows by exactly the formatted length; the window written is
therefore concrete and contains no `.undef`. The advancing position and the
byte count are N6's obligations; this layer supplies the representation those
bytes occupy.

**Disjointness.** The mapping array and the output buffer are two successive
allocations from the same heap: the buffer's identity is the array's plus one,
and allocating the buffer leaves every mapping cell unchanged
(`buffer_map_blocks_distinct`, `buffer_map_frame`). Formatting therefore cannot
perturb the verified rows.

## 8. `free`

`free(NULL)` is a no-op; a live base pointer is consumed and its region
invalidated; every other allocation and the next identity are preserved. Both
C-facing outcomes are in one kernel:

```lean
def freeCPre (args : List Val) (m : Mem) : Bool :=
  match args with
  | [a] =>
      match a with
      | .ptr 0 0 => true
      | _ =>
          match freeTarget a with
          | some b => (m.blocks b).isSome
          | none => false
  | _ => false

theorem freeCKernel_satisfies : Kernel.Satisfies freeCKernel
```

`freeC_null_step` and `freeC_live_step` are the two call rules.
`Owned m p` names a non-null base pointer of a live block; `free_consumes`
states `Owned m (.ptr b 0)` before a live release and `¬ Owned (Mem.free m b)
(.ptr b 0)` after it, and `free_preserves_other` carries ownership of a distinct
non-null block through the release. The null call is reachable in the helper
library, though the `newuidmap` slice frees only checked non-null pointers.

## 9. `reallocf_T`

The wrapper is `reallocarrayf(p, n ?: 1, sizeof(T) ?: 1)`; when the result is
null it frees `p` (`lib/alloc/reallocf.h:29-45`). The model always moves to a
fresh block and releases the old one. With `uidSize = 4` (the pinned 32-bit
`uid_t`) and `normalizeCount 0 = 1`:

- **Success** (`reallocf_success`, `reallocf_prefix`): the new block has extent
  `reallocSize n = normalizeCount n * 4`; the first `min newSize src.size`
  bytes equal the source's; the rest are `.undef`; the old block is dead; every
  other block is unchanged.
- **Old aliases** (`reallocf_aliases_invalid`): after a successful move, no
  pointer into the old block is `Owned`, even at offset 0. C may reuse the
  address; the model's fresh identity makes invalidation a strict
  over-approximation of that possibility.
- **Failure** (`reallocf_failure`, `reallocf_releases_original`): the result is
  null, the original block is dead, the next identity is unchanged, and no new
  region exists — the `if (q == NULL) free(p)` path.
- **Null input** (`reallocf_null_input`): `reallocf_T(NULL, n, uid_t)` is an
  allocation, as in C, not a fault; the installed block is wholly `.undef`.
- **Zero count** (`reallocf_zero_size`): `(n) ?: 1` makes the request one
  `uid_t`, so `reallocSize 0 = 4` and cell 0 is `.undef`.

The source's second normalization, `sizeof(T) ?: 1`, is vacuous for
`sizeof(uid_t) = 4`; the page records that the element size is never zero here.
No `newuidmap` execution reaches `reallocf_T` (section 1), so this is a library
contract only: no `Step` rule and no trace claim.

## 10. Witnesses

Every contract has a checked witness; the named failure witnesses are:

| Witness | Statement |
| --- | --- |
| `calloc_refusal_witness` | `callocKernel.exec [.int 2] occupiedHeap = .ok (.ptr 0 0) occupiedHeap` |
| `xmalloc_failure_witness` | `xmallocKernel.exec [.int 4] occupiedHeap = .fault .invalidPointer` |
| `freeC_null_step` | the null call steps to `.undef` and leaves the heap unchanged |
| `free_consumes` / `free_preserves_other` | block 1 is no longer owned after its release; block 2 remains owned |
| `reallocf_success` at block 1 of 4 bytes | `reallocf_T(p, 2, uid_t)` gives block 2 of 8 bytes, bytes 0-3 copied, 4-7 `.undef`, block 1 dead |
| `reallocf_zero_size` | `reallocSize 0 = 4` and the first cell is `.undef` |
| `allocWriteFree_trace` | zeroed map (block 1), undefined buffer (block 2), a two-byte write, the map frame, and both releases, ending at `next = 3` |

`occupiedHeap` is the mutation control: identity 1 is live and `next` is 1, so
`Mem.nextFresh` is false. It is the allocation-failure witness the roadmap
names. The module also carries eleven closed `example`s pinning the numerals
(`mapRangeSize = 24`, `bufSize 2 = 133`, the zeroed `.u64` load, the null free,
the reallocf success and failure executions) so those facts do not rest on a
hypothesis-free theorem.

## 11. Theorem groups and axiom footprint

The module contains 89 theorems and lemmas, all kernel-checked with no `sorry`,
`admit`, `native_decide` or `partial def`, and eleven `example`s. The census in
`tests/newuidmap/alloc/Check.lean` names all 89 and reports each one's
`#print axioms`; `tests/newuidmap/alloc/run.sh` enforces exactly one report per
name, the allowed axiom set, and the absence of `sorryAx`. Counted by class:
nine depend on no axiom, forty-six on `propext` alone, twenty on `propext` and
`Quot.sound`, and fourteen additionally on `Classical.choice` (the kernel and
call-rule theorems whose case splits use classical reasoning).

| group | representative declarations | footprint |
| --- | --- | --- |
| encoding | `Chunk.encodeInt_length`, `Chunk.encodeInt_all_bytes`, `Chunk.encode_u64_int_bytes` | `propext`, `Quot.sound` |
| zeroed and initialized regions | `Alloc.zeroed_initialized`, `Alloc.initialized_of_cells`, `Mem.initializedRange_of_cells`, `Mem.load_of_bytes` | mostly `propext`; `load_of_bytes` `propext`, `Quot.sound` |
| stores and byte writes | `Alloc.writeRange_bytes`, `Alloc.writeRange_initialized`, `Mem.store_u64_bytes`, `Alloc.writeBytes_bytes`, `Mem.writeBytes_bytes` | `propext`, `Quot.sound` |
| layout and extent | `mapRange_element_field_aligned`, `mapRange_extent_covers_field`, `rangesOf_bound`, `mapRangeArrayExtent_le_u64Max` | `propext`, `Quot.sound` |
| buffer size | `ulongDigits_eq`, `bufSize_eq`, `bufSize_int_bound`, `bufSize_u64_bound`, `bufSize_int_bound_of_argc` | `bufSize_eq` none; the bounds `propext`, `Quot.sound` |
| calloc | `callocKernel_satisfies`, `calloc_success`, `calloc_step`, `calloc_refusal`, `calloc_refusal_step`, `calloc_zero_size` | `_satisfies` `propext`, `Quot.sound`; the rest `propext` |
| xmalloc | `xmallocKernel_satisfies`, `xmalloc_normal`, `xmalloc_step`, `xmalloc_exit_step`, `xmalloc_exit_no_return` | `propext`, `Classical.choice`, `Quot.sound` |
| free | `freeCKernel_satisfies`, `freeC_null_step`, `freeC_live_step`, `free_consumes`, `free_preserves_other` | `_satisfies` `propext`, `Quot.sound`; the rest `propext` |
| reallocf | `reallocfKernel_satisfies`, `reallocf_success`, `reallocf_prefix`, `reallocf_aliases_invalid`, `reallocf_failure`, `reallocf_releases_original`, `reallocf_null_input`, `reallocf_zero_size` | `_satisfies` and `reallocf_null_input`/`reallocf_zero_size` `propext`, `Quot.sound`; the rest `propext` |
| disjointness | `buffer_map_blocks_distinct`, `buffer_map_frame` | first none; second `propext` |
| witnesses | `calloc_refusal_witness`, `xmalloc_failure_witness`, `allocWriteFree_trace` | `propext`; the trace `propext`, `Classical.choice`, `Quot.sound` |

Every reported axiom is one of `propext`, `Classical.choice`, `Quot.sound`.
`Sealean/Checks.lean` and `tests/checks/axioms.sh` are the repository's
pre-existing axiom gate and are unchanged by this layer; the allocation census
is the module-specific gate, following the policy layer's precedent.

## 12. Reproduction

The toolchain is the pinned Lean 4.35.0 of `lean-toolchain`, from the repository
root:

```bash
lake build
bash tests/newuidmap/alloc/run.sh
```

`lake build` compiles the module through the `Sealean` library globs; no
`lakefile.toml` change is needed. `run.sh` locates the repository root, builds
`Sealean.Newuidmap.Alloc`, elaborates `tests/newuidmap/alloc/Check.lean`, and
exits nonzero on a missing report, an unexpected axiom, or `sorryAx`. When the
pinned `lake` is not on `PATH`, name it with the same hook the other checks use:

```bash
LAKE="$HOME/.elan/bin/lake" bash tests/newuidmap/alloc/run.sh
```

## 13. Limits

- **libc internals.** The contracts stop at the helper's observable result; no
  address, arena, header, allocator algorithm or `sbrk`/`mmap` claim is made.
- **Allocation failure.** Failure is the heap's refusal condition
  `¬ Mem.nextFresh`, not real memory exhaustion; `Mem.alloc` always succeeds as
  an abstract step.
- **`xmalloc_T` exit.** The exit is a named predicate plus "no returning step";
  no `Step` rule and no `Fault` constructor were added. Process exit is not a
  heap event.
- **Zero-size `calloc_T`.** The recorded environment's unique non-null pointer
  is pinned; the standard's `NULL` alternative is outside the contract.
- **Buffer size.** The `int`-ceiling admission (`ranges ≤ 32535128`) is an
  environment admission; the typing-correct `u64Max` bound is also proved. The
  serializer's position arithmetic is N6's.
- **`reallocf_T`.** The model always moves; alias invalidation is a strict
  over-approximation of C's "may reuse the address". The zero-count
  normalization is `(n) ?: 1` with `sizeof(uid_t) = 4`.
- **Reachability.** `reallocf_T` is a library contract; no `newuidmap`
  execution reaches it. No trace step is claimed.
- **Lifetimes at process exit.** The success path's mapping block has no
  release step; process-exit reclamation is not modelled and no theorem claims
  a release for it.
- **Adjacent layers.** The conversion language (N2), the serializer's
  advancing position (N6), the verifier (N9) and the write request (N10) are
  other items' contracts; this layer supplies the representation facts they
  instantiate.
- **No compiler or machine correspondence.** The deliverable is the semantic
  surface and the contracts over it, not a refinement of the compiled binary or
  a kernel-application claim.
