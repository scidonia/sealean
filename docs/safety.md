# Safety laws and the btree claim boundary

This page is the record of the safety-law programme: what each law states,
what the SQLite btree case proves, which inputs and trust boundaries the
statements rest on, and what is deliberately not claimed.

## Scope and claim

The claim is **model-level memory safety, UB-freedom and policy conformance**
under the model's admissions and the named trust boundaries below: for a
contract whose stated postcondition is its safety and policy predicate, every
admitted call reaches a terminating return satisfying it and no modeled fault
occurs. Policy conformance is the postcondition the contract itself states;
these laws add no policy of their own. The statements are about the elaborated
Lean terms and the hand-written btree model, not about a deployed system.

The following are outside the claim and are not asserted anywhere in this
repository:

- correspondence between the Lean model and a compiler, an ABI, or any
  compilation step;
- any compiled binary or machine code;
- the operating system, the allocator, or the Python runtime;
- concurrency, I/O, or crash behaviour;
- attacker reachability: that a real deployment can be reached with the
  modelled inputs;
- exploit construction, or the absence of exploitable bugs in a deployed
  binary;
- logic or authentication properties, which are not memory-safety statements.

A theorem below excludes a class of memory-corruption bug *in the model*. It
does not establish that a deployed program is free of exploits.

## The safety-law catalogue

Every law is a declaration in `Sealean/Contracts/Safety.lean`, which also
proves the concrete witness theorems named here; `Sealean/Checks.lean` prints
the computable guard facts and the axiom receipts.

### Guarded write extent and capacity

`WriteExtent` records a byte write by `block`, `off`, `written` and
`capacity`. `WriteExtent.Within` is `written ≤ capacity`, the computable guard
is `writeAdmitted written capacity = decide (written ≤ capacity)`, and
`guardedWrite` invokes the extern only on a passing guard, returning
`.error .outOfBounds` otherwise. The guard's two outcomes and the extent frame
are `guardedWrite_admits`, `guardedWrite_refuses`, `guardedWrite_refuses_not_ok`
and `guardedWrite_within`; `WriteExtent.frame` and `exactExtent_capacity` turn
an exact write extent and the capacity bound into agreement outside the buffer.

Witnesses: `writeAdmitted 1 4 = true` and `writeAdmitted 1200 600 = false`;
`safety_store_within` runs a one-byte write at offset 4 with capacity 4 through
the guard and shows the write stays inside `Footprint.range 1 4 4`;
`safety_guard_rejects` refuses a 1200-byte write into a 600-byte capacity.

### Loop and prefix induction

`copyBytes_frame` proves, by induction on the byte count, that a successful
`copyBytes` leaves every location outside the destination range unchanged; the
composition lemmas it uses are `range_succ_same`, `agreesOutside_union` and
`agreesOutside_same`. `writes_within_capacity` places every write of a
sequence inside the sequence's buffer range, and `copyBytes_within_capacity`
widens the destination range from the byte count to the capacity.

### Frame and disjoint composition

`Framed P fp` says a heap predicate is determined by bytes outside its
footprint. `Framed.preserved` carries it across an agreement,
`Framed.mono` narrows the footprint, `framed_and` conjoins two framed
predicates, and `frame_cells_preserved` reads a cell from the untouched side of
a disjoint pair. `framed_and_witness` is a concrete conjunction of framed cell
predicates.

### Overflow-checked length arithmetic

The row-buffer length is `byteLength bits width = (bits * width + 7) / 8`, with
`byteLength_le_iff` stating `byteLength bits width ≤ capacity ↔ bits * width ≤
8 * capacity`. The checked 64-bit product `sizeTMulChecked a b` returns
`some (a * b)` exactly when `a * b < 2 ^ 64` and `none` otherwise, with
`sizeTMulChecked_sound` giving the soundness direction; `u64_mul_le_of_le_div`
and `sizeT_mul_toNat` connect the mathematical bound to the `UInt64`
computation, and `alloc_extent_le` derives an allocation's capacity bound from
`allocPost`.

Witnesses: `sizeTMulChecked 1200 1 = some 1200`, `byteLength 8 600 = 600`, and
`sizeT_overflow_rejected` refuses `2 ^ 32 * 2 ^ 32`.

### Verified/SatisfiesTotal soundness

`satisfiesTotal_faultFree` extracts fault freedom from `SatisfiesTotal`, and
`verified_safety` adds the postcondition-to-safety implication: every admitted
call has a terminating return whose value and heap satisfy the safety
predicate, and the function is fault-free. `stage1Compose_safety` is the worked
instance of that link.

### Extern instances

The libc `memcpy` instance is `externExec_memcpy_frame`, with
`memcpy_within_capacity` for the unguarded extent and
`memcpy_guarded_no_write_outside` for the guarded one. The Pillow
`jpeg_read_scanlines` instance is `scanline_guard_admits`,
`scanline_guarded_no_write_outside`, `scanline_pass_witness` and
`sof3_scanline_rejected`: a 600-byte row buffer and the SOF3 witness's
1200-byte write, refused by the same guard.

## The btree case

The pinned bytes are SQLite 3.55.0's `src/btree.c` (the pin is
`docs/planning/btree-source-pin.md`), sha256
`76b6da9171883bf875c56db93cf373d14611dcb4b36c092f14f994c375a3164f`, projected
into `c/sqlite-btree/btree_pin.c`, sha256
`212c22468ad34f5ff8e4bdb730073651f42c64c010a2ecdcb7635a1488edd11e`. The
recorded target is x86-64 LP64 little-endian with `NDEBUG` and
`SQLITE_BYTEORDER=1234`, in the checked configuration whose connection flag
word sets `SQLITE_CellSizeCk` (the recorded build defines
`SQLITE_ENABLE_OVERSIZE_CELL_CHECK`; the probe sets the flag word directly).

The model domain is `Page`: `512 ≤ pageSize ≤ 65536`, `480 ≤ usable ≤
pageSize`, and `pageSize ≤ bytes.length`. A page's kind is one of the four
values `intKeyLeaf`, `intKeyInterior`, `indexLeaf` and `indexInterior`; the
checked primitives are `get2byte`, `get4byte`, `getVarint` and
`cellPointers`, and the pipeline is `decode`.

The property is `DecodeSafetyClaim : ∀ p : Page, DecodeReadSafe p ∧
AdmissionSafe p`. `DecodeReadSafe` requires the two header extents and every
admitted cell extent to fit `usable`; `AdmissionSafe` requires every admitted
cell extent to fit `usable` and `nCell ≤ mxCell pageSize`. The universal claim
is proved as `decodeSafetyClaim` in `Sealean/Sqlite/Btree/SafetyProof.lean`,
for every page in the admitted domain.

The result comprises twelve theorems: `decode_cells_fit`,
`decode_nCell_le_mxCell`, `admissionSafe`, `decode_extents_fit`,
`decode_readSafe`, `decodeSafetyClaim`, `decodeSafetyClaim_goodPage`,
`lookaheadPage_rejected`, `page8100_admitted`, `page8001_oversize`,
`floorPage_admitted` and `varint_little_endian_witness`. The axiom receipt is
the `#print axioms` block in `Sealean/Checks.lean`; the axiom check
`bash tests/checks/axioms.sh` allows only `propext`, `Classical.choice` and
`Quot.sound`, with no `sorryAx`.

The native evidence (recorded in `tests/btree/triage.md`) is the route
`bash tools/btree_native.sh --source DIR [--cc CC] [--negative]` and its
behavior contract `bash tests/btree/native_witness_contract.sh [--cc CC]`. The
route uses `--source`
only for the source-pin half and compiles the tracked projection for the decode
cases; its pass total is 10 without either flag, 11 with exactly one, and 12
with both. The behavior contract drives the no-source `--negative` run and pins
`11 passed, 0 failed`; it asserts the route's rows H1-H2 and reports
`2 passed, 0 failed`. The pager-shaped allocation
(`malloc(512 + 8 + sizeof(MemPage))`) is clean. The exact 512-byte allocation
reports an AddressSanitizer `heap-buffer-overflow`, `READ of size 1`, in
`cellSizePtrTableLeaf`; no C bug appears under the pager-shaped allocation, and
the mmap page path is outside the stated buffer contract.

## Model gaps

1. **Varint byte order.** The model's `decodeVarintAux`/`getVarint` is
   little-endian base-128; the pinned `sqlite3GetVarint` is big-endian.
   `varint_little_endian_witness` fixes `getVarint page8100 400 = some (1, 2)`
   and `getVarint page8001 400 = some (128, 2)`, while the native rows read
   `page8100 corrupt` (extent 131) and `page8001 ok` (extent 4). Neither
   direction is a subset of the other for multi-byte varints, so the theorem is
   not a value or cell-size correspondence claim.
2. **Unlogged lookahead.** `Decoded.reads` logs only the two header extents and
   the admitted cell extents; `getVarint` reads up to nine bytes, and
   `Page.hlen` states only `pageSize ≤ bytes.length`. Under the exact 512-byte
   allocation that lookahead is the AddressSanitizer red above; under the
   pager-shaped allocation the `PgHdr1` prefix's first byte is at `aData[512]`,
   so the read stays inside the allocation and the page is rejected
   (`508 + 6 > 512`). This is the model's understated read log and `hlen`, not
   a C bug.
3. **Four-byte clamp.** The pinned parse functions clamp `nSize` to at least
   four (`src/btree.c:1368,1407`, projected at
   `c/sqlite-btree/btree_pin.c:440,479`); `floorPage` has model extent 2 and
   reader extent 4. The pointer guard already gives `pc ≤ usable - 4`, so no
   admission changes.

The selected `get2byteAligned` form is an aligned two-byte load; the model reads
two bytes. The pin records that alignment-dependent form rather than claiming a
correspondence.

## Trust boundaries

- The admitted-C reader (`Sealean/C/Frontend.lean`, `Sealean/C/Source/Program.lean`)
  is trusted, and no elaboration-preservation theorem is claimed.
- The btree model is a hand-written level statement about the pinned decoder
  after its checks, not a projection of the C bytes.
- `sqlite3VdbeSerialGet` and `sqlite3VdbeMemSetNull` are declared rather than
  projected; the byte reads inside them are outside the statement.
- The pager is trusted for a buffer of at least `pageSize` bytes and the
  recorded `pageSize`/`usableSize`.
- `maxLocal`, `minLocal`, `maxLeaf` and `minLeaf` come from the pinned
  formulas.
- The checked configuration is the one with
  `SQLITE_ENABLE_OVERSIZE_CELL_CHECK`; the unchecked configuration is outside
  the claim.
- libc `memcpy` and libjpeg `jpeg_read_scanlines` are the named extern trust
  entries; C leaves overlapping `memcpy` ranges undefined, while the model
  names a byte-by-byte outcome, so no contract may rely on that outcome. The
  source layer's
  remaining library contracts (`memcmp`, `__builtin_bswap32` and the promoted
  cell) are the trust ledger in `docs/c-semantics.md` section 9.
- The target is x86-64 LP64 little-endian with the recorded compiler and
  defines.

## Conditional native routes

The btree check needs the pinned source tree for its `--source` half, never
fetches it, and is not part of `lake build`. The WAL and Pillow native checks
remain conditional on their own pinned trees, as `AGENTS.md` states; each
report is an observation over the supplied tree and compiler, not a theorem.

## Open item

The model-fidelity revision is open, not implemented here:

- read the payload and key varints big-endian;
- record the lookahead, or admit the pager's extra bytes in `Page`;
- apply the four-byte clamp.

The mmap page path is also open and remains outside the buffer contract. None
of these is presented as done.
