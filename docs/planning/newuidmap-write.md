# newuidmap write request

This page is the normative record of the write path `newuidmap` takes after a
mapping request has been accepted, as modelled and proved in
`Sealean/Newuidmap/Write.lean` (namespace `Sealean.Newuidmap`): the projection of
the verified rows to the C `struct map_range` view, the encoded request bytes,
the instrumented buffer allocation at `bufSize`, the byte write that places the
formatted text, the three-way result of the write path, the `write_full`
boundary post and call step, and the rejection and allocation-failure
corollaries. The twenty-seven kernel reports below are the module's census; the
receipt fixes the toolchain and the two artifacts.

The handoff `docs/planning/sealean-newuidmap-theory-handoff.md` splits the work
into three layers — policy, C source and representation, environment. This page
belongs to the C-representation layer and is the boundary at which the formatted
text leaves the model. It consumes the parser of
`docs/planning/newuidmap-conversion.md` (N2), the verifier composition of
`docs/planning/newuidmap-verify.md` (N9), the serializer of
`docs/planning/newuidmap-serialize.md` (N6), the allocation contracts of
`docs/planning/newuidmap-alloc.md` (N3) and the extern contracts of
`docs/planning/newuidmap-extern.md` (N5). The ordering of the layers is in
`docs/planning/ROADMAP.newuidmap.md`.

## 1. Scope and boundary

This module's theorem is the instrumented `write_full` boundary; it does not
quantify over an admitted source execution. The pilot composition of
`docs/planning/newuidmap-pilot.md` joins this boundary with the local file
backend's authority at the model's `write_full` call step, so the chain is a
model-level composition: it does not deliver an admitted C `Program` execution,
and no compilation of the pinned C to these definitions is claimed.

The roadmap states the split directly: N10 is the write request
(`"The serialized bytes decode to exactly the list the verifier accepted, and
every decoded row is Authorized at the write_full boundary, including reachable
allocation failure and a write error."`), depends on N9, N6 and N3, and N11 is
the pilot composition that depends on N8, N9 and N10. This page therefore
records what happens between an accepted row list and the boundary call. The tie
from `src/newuidmap.c` to these definitions is made by no theorem in this chain;
the pilot composition joins this boundary with the local file backend's
authority at the model's call step.

- **A Lean path, not an executed program.** The module defines total Lean
  functions over the repository's `Mem`, `Kernel` and `Step`, and proves
  propositions about them. It is not a premise of any theorem below that the
  pinned C compiles to these definitions or that the binary reaches them.
- **No C module is imported.** Nothing under `Sealean/C/` is imported, and no
  admitted `Program` is a hypothesis. The model starts from the verifier's
  accepted list and models the allocation, the write and the request.
- **Requested bytes, not written bytes.** The boundary theorem is about the
  bytes and the count the caller hands to `write_full`. It makes no claim about
  what reached `/proc/<pid>/uid_map`. On `write_full = -1` the C helper may
  already have written a prefix (`lib/write_full.c:45-53`); that prefix is
  outside `Mem` and is not modelled here
  (`docs/planning/newuidmap-extern.md` §7). The boundary heap is unchanged.
- **One store, not per-row stores.** The C loop calls `seprintf` once per row
  and appends into `buf`; `writeMapping` summarizes that sequence as one
  `Mem.writeBytes` of the loop's emitted list. The request bytes, the count and
  the initialized prefix are right, but the intermediate positions and the
  per-row stores are not modelled. The theorem is not a per-store refinement.
- **Allocation failure means the buffer's `xmalloc_T`.** The write path's own
  allocation is the output buffer at `bufSize`. Its refusal is N3's
  `XmallocExit`. The mapping array's `calloc_T` refusal is upstream of
  `verifyInputs` (it belongs to the parse/verify trace) and is not claimed by
  `newuidmapWrite`.
- **No target-handle claim.** The descriptor path — `samedev_openat`, the
  target `uid_map` object and `close` — is N5's target contract.
  `writeFullKernel` requires a nonnegative descriptor, its own buffer, offset
  and count, and an in-bounds window. This module does not model the descriptor
  or the file object.
- **No map-array-contents claim.** `writeMapping` takes the verified list; it
  does not prove that the live mapping array's cells equal that list. No
  theorem in this chain makes that tie: the pilot composition of
  `docs/planning/newuidmap-pilot.md` carries the verified list to the boundary,
  not the live array's cells. N3's disjointness facts are used only as the
  reason the buffer allocation cannot perturb the verified rows.
- **`XmallocExit` is a named non-return predicate.** It is
  `(allocSizeOf args).isSome = true ∧ Mem.nextFresh m = false` in
  `Sealean/Newuidmap/Alloc.lean`, not an exit state. The corollary below says
  the allocator refuses and no request is issued; it does not say the process
  exits.
- **One module.** The path is one proof chain over `RowsToC`, `requestBytes`,
  `BytesAt`, `writeMapping` and `WriteResult`, so it is stated in one file. No
  declaration in it is claimed to be independent of the others.

## 2. The model

The row view and the request bytes:

```lean
def ParsedRow.toC (r : ParsedRow) : CMapRange :=
  ⟨r.upper, r.lower, r.count⟩

def RowsToC (rs : List ParsedRow) : List CMapRange :=
  rs.map ParsedRow.toC

def requestBytes (rs : List ParsedRow) : List UInt8 :=
  encode (RowsToC rs)
```

`ParsedRow` is the parser's triple, `CMapRange` is the policy module's C record
view `{ upper, lower, count }`, and `encode` is the serializer's text function.
`upper` fills `upper`, `lower` fills `lower`, and `count` is shared. Policy's
`MapRange.ofC` reads the same three fields in the opposite direction, so
`MapRange.ofC (ParsedRow.toC r)` is definitionally `r.toMap`, the view the
verifier authorized. The field order is load-bearing: a swapped `toC` would
format a different mapping without changing any parser or verifier statement.

The byte window:

```lean
def BytesAt (m : Mem) (b : Block) (off : Nat) (bs : List UInt8) : Prop :=
  ∀ i : Nat, i < bs.length → m.cell? b (off + i) = some (.byte (bs.getD i 0))
```

`BytesAt` names every cell of the window as the corresponding request byte. It
is a statement about the heap, not about the encoder's output list.

The write path:

```lean
def writeMapping (m : Mem) (rows : List ParsedRow) : Option (Block × Mem) :=
  if Mem.nextFresh m then
    let p := Mem.alloc m (bufSize (RowsToC rows).length)
    match p.1.writeBytes p.2 0 (requestBytes rows) with
    | .ok m' => some (p.2, m')
    | .error _ => none
  else none
```

`Mem.alloc m size` returns the extended heap and the fresh block; `p.1` is the
heap, `p.2` the block. The allocation size is `bufSize (RowsToC rows).length`,
N3's allocation-side spelling. The write is one `Mem.writeBytes` from offset
`0`. A refused allocation is `none`; a failed byte write is also `none`.

The result and the model function:

```lean
inductive WriteResult where
  | rejected
  | allocFailure
  | request (rows : List ParsedRow) (buf : Block) (m : Mem)

def WriteResult.IsRequest : WriteResult → Prop
  | .request _ _ _ => True
  | _ => False

def newuidmapWrite (v : Verifier) (is : List RowInputs) (m : Mem) : WriteResult :=
  match verifyInputs v is with
  | none => .rejected
  | some rows =>
      match writeMapping m rows with
      | none => .allocFailure
      | some (buf, m') => .request rows buf m'
```

The three constructors are the three outcomes of the write path: the verifier
rejected the request, the allocator refused the buffer, or a request was issued
at `buf`, `m`. `IsRequest` is the predicate the corollaries negate.

The boundary:

```lean
def writeFullVerified (buf : Block) (off count : Nat) (res : Int)
    (h : res = 0 ∨ res = -1) : VerifiedKernel :=
  ⟨writeFullKernel buf off count res,
    writeFullKernel_satisfies buf off count res h⟩
```

`writeFullKernel` is N5's contract for `write_full`. Its pre requires a
nonnegative descriptor, the same buffer, offset and count, and an in-bounds
window; its post is `v = .int res ∧ m' = m ∧ (res = 0 ∨ res = -1)`.
`writeFullVerified` packages that kernel with its satisfaction proof for the two
documented results.

## 3. The theorems

### 3.1 Row view and request bytes

```lean
theorem RowsToC_length (rs : List ParsedRow) :
    (RowsToC rs).length = rs.length
```

The C buffer is sized from the row count, and `bufSize` and `bufsize` both take
that count. This length identity is what lets the serializer's `bufsize`-based
extent be read at the allocation's `bufSize`.

### 3.2 Boundedness transfer

```lean
theorem rowsBounded_toC_of_parseRows {is : List RowInputs} {rs : List ParsedRow}
    (h : parseRows is = some rs) : RowsBounded (RowsToC rs)
```

The serializer's extent family takes `RowsBounded`, the LP64 `unsigned long`
bound (`r.upper`, `r.lower`, `r.count` each `< 2 ^ 64`). The parser's three
`a2i` bounds are the only source of it. The proof reads `parseRows_sound` for
`1 ≤ r.count`, `r.lower + r.count ≤ convU32Max`,
`r.upper + r.count ≤ convU32Max` and `r.upper ≤ rowUpperMax`, and closes each
field's bound by `omega` at `convU32Max = 4294967295`,
`rowUpperMax = 4294967294` and `2 ^ 64 = 18446744073709551616`. The theorem is
stated at the parser's bounds; a caller that supplies a different parser gets
no bound from this module.

### 3.3 Extent bridge

```lean
theorem bufsize_eq_bufSize (ranges : Nat) : bufsize ranges = bufSize ranges

theorem requestBytes_length_lt_bufSize {rs : List ParsedRow}
    (h : RowsBounded (RowsToC rs)) :
    (requestBytes rs).length < bufSize (RowsToC rs).length
```

After the digit-width declarations moved to the allocation module, `bufsize`
(N6) and `bufSize` (N3) are distinct names for the same expression;
`bufsize_eq_bufSize` is definitional. The strict bound is the serializer's
`encode_length_lt_bufsize` read at the request bytes: the text plus its
terminating NUL slot fits the allocation, so the write fit holds and the byte
past the text is outside the written window.

### 3.4 Loop output

```lean
theorem loopEncode_rows {pos limit q : Nat} {rows : List CMapRange} {bs : List UInt8}
    (h : loopEncode pos limit rows = some (q, bs)) :
    q = pos + (encode rows).length ∧ bs = encode rows

theorem loopEncode_request {rs : List ParsedRow}
    (h : RowsBounded (RowsToC rs)) :
    loopEncode 0 (bufsize (RowsToC rs).length) (RowsToC rs) =
      some ((requestBytes rs).length, requestBytes rs)

theorem loopEncode_request_emits {rs : List ParsedRow} {q : Nat} {bs : List UInt8}
    (h : loopEncode 0 (bufsize (RowsToC rs).length) (RowsToC rs) = some (q, bs)) :
    q = (requestBytes rs).length ∧ bs = requestBytes rs
```

`loopEncode` carries both the advancing position and the emitted bytes as its
result pair; `loopEncode_rows` is the general induction that the pair is the
whole text and the position is its length. The two request forms instantiate it
at position `0` and the allocation's capacity: the count is `pos - buf` and the
bytes are the formatted text. `loopEncode_request_emits` states the bytes with
no capacity hypothesis, so a consumer that already has a successful run does not
need the bound again.

### 3.5 Buffer placement

The allocation and byte-write lemmas:

```lean
theorem mem_alloc_blocks_self (m : Mem) (size : Nat) :
    (Mem.alloc m size).1.blocks m.next = some (Alloc.fresh size)

theorem mem_writeBytes_spec {m m' : Mem} {b : Block} {blk : Alloc} {off : Nat}
    {bs : List UInt8} (hblk : m.blocks b = some blk)
    (hs : m.writeBytes b off bs = .ok m') :
    off + bs.length ≤ blk.size ∧ m'.blocks b = some (blk.writeBytes off bs)

theorem alloc_writeBytes_data {blk : Alloc} {off : Nat} {bs : List UInt8} {i : Nat}
    (hi : i < bs.length) :
    (blk.writeBytes off bs).data (off + i) = .byte (bs.getD i 0)

theorem mem_writeBytes_fresh {m : Mem} {size : Nat} {bs : List UInt8}
    (hlen : bs.length ≤ size) :
    (Mem.alloc m size).1.writeBytes (Mem.alloc m size).2 0 bs =
      .ok { (Mem.alloc m size).1 with
             blocks := fun x =>
               if x = m.next then some ((Alloc.fresh size).writeBytes 0 bs)
               else (Mem.alloc m size).1.blocks x }
```

The fresh block is `Alloc.fresh size`, wholly writable with its size known, so
a write that fits succeeds. `mem_writeBytes_spec` gives the extent bound and the
written block; `alloc_writeBytes_data` gives the byte at each written offset.
`mem_writeBytes_fresh` combines them for the allocation's own block and is the
form the write path uses.

The placement theorem:

```lean
theorem bytesAt_writeBytes {m m' : Mem} {b : Block} {blk : Alloc}
    (hblk : m.blocks b = some blk) {off : Nat} {bs : List UInt8}
    (hs : m.writeBytes b off bs = .ok m') :
    BytesAt m' b off bs
```

Every cell of the written window is the corresponding byte of `bs`. The
statement takes no size premise: the bound comes from `mem_writeBytes_spec`,
because a successful write already implies writability and in-bounds extent.

### 3.6 Write-path success and failure

```lean
theorem writeMapping_exists_of_bounded {m : Mem} {rows : List ParsedRow}
    (hb : RowsBounded (RowsToC rows)) (hm : Mem.nextFresh m = true) :
    ∃ buf m', writeMapping m rows = some (buf, m')

theorem writeMapping_spec {m : Mem} {rows : List ParsedRow} {buf : Block} {m' : Mem}
    (h : writeMapping m rows = some (buf, m')) :
    buf = m.next ∧
      BytesAt m' buf 0 (requestBytes rows) ∧
      Mem.InitializedRange m' buf 0 (requestBytes rows).length

theorem writeMapping_none_iff {m : Mem} {rows : List ParsedRow}
    (h : RowsBounded (RowsToC rows)) :
    writeMapping m rows = none ↔ Mem.nextFresh m = false

theorem xmallocExit_of_writeMapping_none {m : Mem} {rows : List ParsedRow}
    (h : RowsBounded (RowsToC rows)) (hn : writeMapping m rows = none) :
    XmallocExit [.int ((bufSize (RowsToC rows).length : Int))] m
```

`writeMapping_spec` is the success case: the buffer is the fresh identity, the
window holds the request bytes, and `Mem.InitializedRange` — N3's live-block
form of the initialized prefix — covers exactly the request length. The range is
assembled from the written cells, the live block and the extent, not from an
already-initialized prefix, because the fresh buffer has none. The two failure
statements are the converse: under the parser's bounds the byte write cannot
fail, so `none` is exactly the allocator's refusal, and that refusal is N3's
`XmallocExit` at the `bufSize` argument. The `RowsBounded` hypothesis is not
removable: without it the fit, and hence the exclusion of a write error, is not
available.

### 3.7 Result branches

```lean
theorem newuidmapWrite_rejected {v : Verifier} {is : List RowInputs}
    (h : verifyInputs v is = none) (m : Mem) :
    newuidmapWrite v is m = .rejected
```

```lean
theorem newuidmapWrite_allocFailure {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} (hv : verifyInputs v is = some rows)
    (hb : RowsBounded (RowsToC rows)) {m : Mem} (hm : Mem.nextFresh m = false) :
    newuidmapWrite v is m = .allocFailure
```

```lean
theorem newuidmapWrite_requested {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} {m : Mem}
    (hv : verifyInputs v is = some rows) (hb : RowsBounded (RowsToC rows))
    (hm : Mem.nextFresh m = true) :
    ∃ buf m', newuidmapWrite v is m = .request rows buf m' ∧
      writeMapping m rows = some (buf, m')
```

```lean
theorem newuidmapWrite_request_verify {v : Verifier} {is : List RowInputs}
    {m₀ : Mem} {rows : List ParsedRow} {buf : Block} {m : Mem}
    (h : newuidmapWrite v is m₀ = .request rows buf m) :
    verifyInputs v is = some rows
```

```lean
theorem newuidmapWrite_request_writeMapping {v : Verifier} {is : List RowInputs}
    {m₀ : Mem} {rows : List ParsedRow} {buf : Block} {m : Mem}
    (h : newuidmapWrite v is m₀ = .request rows buf m) :
    writeMapping m₀ rows = some (buf, m)
```

The first three state each branch at its own conditions; the last two invert the
request constructor, so a consumer holding a `.request` result recovers the
verifier's list and the write-path heap without unfolding `newuidmapWrite`.
`.allocFailure` is stated only under the verified list and the parser's bounds,
which is exactly the condition under which section 3.6 excludes a write error.

### 3.8 The main theorem

```lean
theorem writeRequest_authorized {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} {m₀ m : Mem} {buf : Block}
    (h : newuidmapWrite v is m₀ = .request rows buf m) :
    parseRows is = some rows ∧
      RowsAccept is rows ∧
      verifyInputs v is = some rows ∧
      BytesAt m buf 0 (requestBytes rows) ∧
      Mem.InitializedRange m buf 0 (requestBytes rows).length ∧
      decode (requestBytes rows) = some (RowsToC rows) ∧
      ∀ c ∈ RowsToC rows, Authorized v.rows v.snap (MapRange.ofC c)
```

The conjuncts are the claim in full:

- `parseRows is = some rows`, `RowsAccept is rows` and
  `verifyInputs v is = some rows` bind `rows` to the parse-and-verify chain.
  There is no other list between parse and commit.
- `BytesAt m buf 0 (requestBytes rows)` and
  `Mem.InitializedRange m buf 0 (requestBytes rows).length` bind the buffer
  window: every cell of the window of length `(requestBytes rows).length` holds
  the encoded byte. This pair is the memory half of the claim; `decode` alone
  is about the encoder's list.
- `decode (requestBytes rows) = some (RowsToC rows)` is the serializer's round
  trip at the projected list, so the window's bytes decode to exactly the
  verified rows.
- `∀ c ∈ RowsToC rows, Authorized v.rows v.snap (MapRange.ofC c)` is the
  authorization half, read at the decoded C view. `MapRange.ofC` takes
  `outside` from the row's `lower`, so the authorized interval is the one the
  decoder produced. It is definitionally the verifier's row view, and the
  authorization is exactly as strong as the bundle's `sound` field.

The theorem is conditional on the bundle: `v.sound` is what turns a positive
backend answer into coverage, and this module adds no backend evidence.

### 3.9 The boundary post and step

```lean
theorem writeRequest_post {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} {m₀ m : Mem} {buf : Block}
    (h : newuidmapWrite v is m₀ = .request rows buf m)
    {fd : Nat} {res : Int} (hres : res = 0 ∨ res = -1) :
    (writeFullKernel buf 0 (requestBytes rows).length res).pre
        [.int (fd : Int), .ptr buf 0, .int ((requestBytes rows).length : Int)] m = true ∧
      (writeFullKernel buf 0 (requestBytes rows).length res).post
        [.int (fd : Int), .ptr buf 0, .int ((requestBytes rows).length : Int)]
        m (.int res) m
```

```lean
theorem writeRequest_step {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} {m₀ m : Mem} {buf : Block}
    (h : newuidmapWrite v is m₀ = .request rows buf m)
    {res : Int} (hres : res = 0 ∨ res = -1) {fd : Nat}
    (env : Env) (dest : Option VarName) (k : Cont) :
    Step ⟨env, m,
        .extern (writeFullVerified buf 0 (requestBytes rows).length res hres)
          [.const (.int (fd : Int)) .i32, .const (.ptr buf 0) (.ptr .void),
            .const (.int ((requestBytes rows).length : Int)) .u64] dest, k⟩
      (finish (bindDest env dest (.int res)) m k)
```

The post is stated at the request's own window: the first argument is a
`Nat`-typed descriptor, so `0 ≤ (fd : Int)` is derived by
`Int.natCast_nonneg`; the second is `buf` at offset `0`; the third is exactly
`(requestBytes rows).length`. The pre's in-bounds conjunct is discharged from
`writeMapping_spec`'s initialized range, which is why the request hypothesis is
load-bearing. Both documented results are quantified by the `hres` disjunction,
so `res = -1` is covered as well as `0`. The step is the effectful extern rule
at those three arguments, binding `.int res` and leaving the heap unchanged.
`hres` does not restrict `fd`, so the statement holds for every nonnegative
descriptor the consumer supplies.

This is the boundary, and not a source execution: the theorem starts from the
model's `.request` result, not from an admitted `Program` state. The pilot
composition of `docs/planning/newuidmap-pilot.md` joins this theorem with the
local file backend's authority at the model's `write_full` call step; it does
not claim an admitted C `Program` execution, and no compilation of the pinned C
to these definitions is claimed.

### 3.10 Rejection and allocation-failure corollaries

```lean
theorem writeRequest_rejected {v : Verifier} {is : List RowInputs}
    (h : verifyInputs v is = none) (m : Mem) :
    ¬ WriteResult.IsRequest (newuidmapWrite v is m)
```

```lean
theorem writeRequest_allocFailure {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} (hv : verifyInputs v is = some rows)
    (hb : RowsBounded (RowsToC rows)) {m : Mem} (hm : Mem.nextFresh m = false) :
    newuidmapWrite v is m = .allocFailure ∧
      XmallocExit [.int ((bufSize (RowsToC rows).length : Int))] m ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m)
```

A verifier rejection reaches no request — the model-level form of the C `exit`
inside the acceptance loop, before `write_mapping` is reached. A refused buffer
allocation also reaches no request, and the `XmallocExit` conjunct keeps the
failure tied to N3's named allocator predicate rather than an unlabelled `none`.
Neither corollary says the process exits; the first says no request is issued.

## 4. Non-triviality witnesses

The checked witnesses in the module are kernel-checked `example`s and the
fixtures they cite. They use the verifier's two-row and self-map bundles from
`docs/planning/newuidmap-verify.md` and N3's allocation trace.

| fixture | values | checked proposition |
| --- | --- | --- |
| two-row accepted request | `row100 = ⟨['1','0','0','0'], ['1','0','0'], ['2']⟩`, `row102 = ⟨['1','0','0','1'], ['1','0','2'], ['2']⟩`; `parsedRow100 = ⟨1000, 100, 2⟩`, `parsedRow102 = ⟨1001, 102, 2⟩`; `twoRowVerifier` accepts both | `newuidmapWrite twoRowVerifier [row100, row102] Mem.empty = .request [parsedRow100, parsedRow102] buf m`; `writeMapping Mem.empty [parsedRow100, parsedRow102] = some (buf, m)`; `writeRequest_authorized` at that result; `writeRequest_post` and `writeRequest_step` at `res = 0` and `res = -1` with `fd = 1` |
| request bytes | the same two rows | `(requestBytes [parsedRow100, parsedRow102]).length = 22`; `decode (requestBytes [parsedRow100, parsedRow102]) = some (RowsToC [parsedRow100, parsedRow102])` |
| singleton self-map | `emptyVerifier` (`rows = []`, backend always `false`) and the input `⟨['1','0','0','0'], ['1','0','0','0'], ['1']⟩` | `newuidmapWrite emptyVerifier [⟨['1','0','0','0'], ['1','0','0','0'], ['1']⟩] Mem.empty = .request [⟨1000, 1000, 1⟩] buf m`; `writeMapping Mem.empty [⟨1000, 1000, 1⟩] = some (buf, m)`; `requestBytes [⟨1000, 1000, 1⟩] = [49,48,48,48,32,49,48,48,48,32,49,10]` |
| rejection | `row105 = ⟨['1','0','0','2'], ['1','0','5'], ['2']⟩` | `newuidmapWrite twoRowVerifier [row105] Mem.empty = .rejected`; `¬ WriteResult.IsRequest (newuidmapWrite twoRowVerifier [row105] Mem.empty)` |
| allocation failure | `occupiedHeap`, whose next identity `1` is already live | `writeMapping occupiedHeap [parsedRow100, parsedRow102] = none`; `newuidmapWrite twoRowVerifier [row100, row102] occupiedHeap = .allocFailure`; `XmallocExit [.int ((bufSize 2 : Nat) : Int)] occupiedHeap` |
| byte window | N3's trace: `traceBufBlock` is `Alloc.fresh (bufSize 2)` in `traceBufHeap`, and `traceWritten` is the heap after writing `[49, 50]` at offset `0` | `BytesAt traceWritten traceBufBlock 0 [49, 50]` by `bytesAt_writeBytes` and `allocWriteFree_trace` |
| empty request | `[]` | `requestBytes [] = []` |
| row projection | `[parsedRow100]` | `RowsToC [parsedRow100] = [⟨1000, 100, 2⟩]` |

The two-row fixture has distinct inside and outside ids, so a swapped `toC`
column would fail the request bytes and the authorization conjunct; the
singleton self-map is the second positive and exercises `emptyVerifier`'s
self-map branch. The main theorem's witness is the two-row instantiation of
`writeRequest_authorized` at the `.request` witness above, plus the self-map's
`.request` existence witness. The `decode` proposition is checked inside that
instantiation and as an executable guard row below; there are no separate
standalone `decode` or `Authorized` declarations.

`tests/newuidmap/write/Check.lean` carries seven `#guard` rows, which the
evaluator computes and which are not kernel evidence:

| row | evaluated proposition |
| --- | --- |
| G1 | `decode (requestBytes [parsedRow100, parsedRow102]) = some (RowsToC [parsedRow100, parsedRow102])` |
| G2 | `(requestBytes [parsedRow100, parsedRow102]).length = 22` |
| G3 | `requestBytes [⟨1000, 1000, 1⟩] = [49,48,48,48,32,49,48,48,48,32,49,10]` |
| G4 | `verifyInputs twoRowVerifier [row100, row102] = some [parsedRow100, parsedRow102]` |
| G5 | `verifyInputs twoRowVerifier [row105] = none` |
| G6 | `bufsize 2 = bufSize 2` |
| G7 | `bufSize 1 = 67` |

The guard rows observe the parse/verify fixture, the round trip, the request
length, the singleton's twelve bytes, the two spellings of the buffer size and
the one-row allocation. No `#guard` is stated on `writeMapping` or
`newuidmapWrite`, because their results contain `Mem`, which has no decidable
equality; those are the kernel `example`s above.

## 5. Axiom footprint

`tests/newuidmap/write/Check.lean` prints one `#print axioms` report for each of
the twenty-seven declarations in the module's census — the twenty-six theorems
and helper lemmas, and the definition `writeFullVerified`, whose value stores
the boundary satisfaction proof. Every reported axiom is one of `propext`,
`Classical.choice` and `Quot.sound`, and no report names `sorryAx`:

| footprint | count | declarations |
| --- | ---: | --- |
| no axioms | 1 | `bufsize_eq_bufSize` |
| `[propext]` | 6 | `RowsToC_length`, `mem_alloc_blocks_self`, `newuidmapWrite_rejected`, `newuidmapWrite_request_verify`, `newuidmapWrite_request_writeMapping`, `writeRequest_rejected` |
| `[propext, Quot.sound]` | 5 | `rowsBounded_toC_of_parseRows`, `mem_writeBytes_spec`, `loopEncode_rows`, `loopEncode_request_emits`, `writeFullVerified` |
| `[propext, Classical.choice, Quot.sound]` | 15 | `requestBytes_length_lt_bufSize`, `loopEncode_request`, `alloc_writeBytes_data`, `mem_writeBytes_fresh`, `bytesAt_writeBytes`, `writeMapping_exists_of_bounded`, `writeMapping_spec`, `writeMapping_none_iff`, `xmallocExit_of_writeMapping_none`, `newuidmapWrite_allocFailure`, `newuidmapWrite_requested`, `writeRequest_authorized`, `writeRequest_post`, `writeRequest_step`, `writeRequest_allocFailure` |

`Classical.choice` is present on fifteen declarations and is recorded as
observed, not claimed absent: the module text has no `Classical.` call and no
`by_contra`. The dependency is inherited from library lemmas the proofs use —
the serializer's extent and round-trip laws and `omega` — and it is inside the
repository's allowed set, which is the set the gate checks. No report names an
axiom outside it.

## 6. Kernel receipt

The module's receipt fixes the toolchain and the two artifacts:

| field | value |
| --- | --- |
| toolchain | `leanprover/lean4:v4.35.0` |
| target | `Sealean` |
| module source sha256 | `166808f15f59d64db3ee64057cf3db5f6264b3b3b3961813af9ab84cce660277` |
| OLean sha256 | `228dab630298ce531af500c7eca9fd84dd14a03b782c200a20c6ddd2de465535` |
| provenance | `fresh`, `completed`, 22 jobs |
| assumption rows | 27 |
| receipt sha256 | `ddaaf07199c442d1d2bd6d5c0014fd9612ab3b03b24d166e02b0690263005797` |
| `assumptions.txt` and `axioms.txt` sha256 | `72daa54724934272ed3e91a39f054d18aff8b2908c4548afb954b1da4c108b94` |

The receipt records 673 import records and 674 bound OLean parts, and its
`base-pins.json` allowance is exactly `propext`, `Classical.choice` and
`Quot.sound`. The evidence directory is
`/home/gavin/.omp/run/sealean-newuidmap/evidence-n10/evidence-n10/`, holding
`proof-receipt.json`, `assumptions.txt`, `axioms.txt`, `base-pins.json`,
`build.log`, `module.olean.trace` and the receipt streams. The build log's last
line is `Build completed successfully (22 jobs).`; the receipt's source digest
matches the module in the tree.

## 7. Reproduction

From the repository root with the pinned Lean 4.35.0 of `lean-toolchain`:

```bash
lake build
lake build Sealean.Newuidmap.Write
bash tests/newuidmap/write/run.sh
LAKE="$HOME/.elan/bin/lake" bash tests/newuidmap/write/run.sh
```

`run.sh` locates the repository root from its own path, builds
`Sealean.Newuidmap.Write`, elaborates `tests/newuidmap/write/Check.lean`, prints
the reports, requires exactly one report per listed declaration and the total
count of twenty-seven, rejects any reported axiom outside the allowed three,
fails on `sorryAx`, and requires exactly seven `#guard` rows in `Check.lean`. It
honours `LAKE` when set and otherwise prefers an `elan` installation's `lake`.
The census is an explicit step, not part of `lake build`, because the `Sealean`
glob covers the library modules only.

## 8. Module shape

One file, `Sealean/Newuidmap/Write.lean`, importing exactly:

```lean
import Sealean.Newuidmap.Conversion
import Sealean.Newuidmap.Verify
import Sealean.Newuidmap.Serialize
import Sealean.Newuidmap.Alloc
import Sealean.Newuidmap.Extern
import Init.Data.List.Lemmas
import Init.Omega
```

There is no Mathlib dependency, no `Sealean/C/*` import and no `lakefile.toml`
change: the `Sealean` library globs `["Sealean", "Sealean.*"]` cover the module.
The module adds no axiom and contains no `sorry`, `partial`, `unsafe` or
`native_decide`. Every function it defines is total and computable; the only
`Prop`-valued components are `BytesAt`, `WriteResult.IsRequest` and the
statements of the theorems. All declarations are in namespace
`Sealean.Newuidmap`.

Two integrated repairs in the serializer are prerequisites this module
consumes, not edits:

- **`ulongDigits` and `ulongDigits_eq` live in the allocation module.**
  `Serialize.lean` imports `Sealean.Newuidmap.Alloc` and no longer declares
  either name; `bufsize` and `bufsize_eq` remain there.
  `docs/planning/newuidmap-serialize.md` attributes the two names to the import
  in its definition listing and its footprint section, and the serializer
  census still resolves `Sealean.Newuidmap.ulongDigits_eq` through the edge.
- **The byte decoder is `parseRowBytes`.** `Conversion.parseRow` is the row
  parser; the serializer's byte-level row helper is renamed so a module can
  import both. The serializer's theorem name `parseRow_encodeRow` and its
  census are unchanged. `docs/planning/newuidmap-serialize.md` lists the new
  name in its definition listing and prose.

## 9. Limits

- **No source execution.** The theorem is the instrumented `write_full`
  boundary. It does not claim the pinned C compiles to these definitions, that
  an admitted `Program` reaches this state, or that the kernel applies the
  mapping. The pilot composition of `docs/planning/newuidmap-pilot.md` joins
  this boundary with the local file backend's authority at the model's call
  step; it makes no compilation or admitted-`Program` claim either.
- **Requested bytes, not written bytes.** The boundary is the request the
  caller issues. No partial prefix on `write_full = -1` is modelled, and no
  bytes are claimed to have reached the target file.
- **One store, not a store sequence.** `writeMapping` summarizes the C loop's
  per-row `seprintf` appends as one `Mem.writeBytes` of the emitted list. The
  request bytes, count and initialized prefix are right; the intermediate
  positions are not modelled.
- **No target handle.** The descriptor, `samedev_openat`, the target `uid_map`
  object and `close` are N5's contracts. The boundary requires a nonnegative
  descriptor and its own buffer window.
- **No map-array contents.** That the live mapping array holds the verified
  rows is claimed by no theorem in this chain.
- **No capability transition.** `geteuid`, `prctl(PR_SET_KEEPCAPS)`, `seteuid`
  and `capset` (`lib/idmapping.c:165-190`) are outside this boundary. Any
  contract for them is an environment component left to the environment
  follow-up (N13), and the kernel's application of the mapping is separate
  again.
- **No write error under the parser's bounds.** On the fresh buffer the byte
  write succeeds whenever it fits, so `writeMapping = none` is exactly the
  allocator's refusal. The `write_full` `-1` is a boundary result, not a heap
  fault.
- **Allocation failure is the buffer's `xmalloc_T`.** The mapping array's
  `calloc_T` refusal is upstream of `verifyInputs` and is not claimed. The
  `XmallocExit` predicate also requires the size argument to be admitted; it is
  a named non-return, not a process-exit state, and no theorem says the process
  exits.
- **No compiler or machine correspondence.** The deliverable is the semantic
  path over `Mem`, `Kernel` and `Step`, not a refinement of the compiled binary.
