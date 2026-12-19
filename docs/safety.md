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

The generic laws and the concrete witness theorems named here are declarations
in `Sealean/Contracts/Safety.lean`; the Pillow `ScanlineRead` instance, such as
`Sealean.Pillow.Jpeg.scanline_guarded_no_write_outside`, lives in
`Sealean/Pillow/Jpeg/Safety.lean` under namespace `Sealean.Pillow.Jpeg`.
`Sealean/Checks.lean` prints the computable guard facts and the axiom receipts.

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
`jpeg_read_scanlines` instance, in `Sealean/Pillow/Jpeg/Safety.lean`, is
`Sealean.Pillow.Jpeg.scanline_guard_admits`,
`Sealean.Pillow.Jpeg.scanline_guarded_no_write_outside`,
`Sealean.Pillow.Jpeg.scanline_pass_witness` and
`Sealean.Pillow.Jpeg.sof3_scanline_rejected`: a 600-byte row buffer and the
SOF3 witness's 1200-byte write, refused by the same guard.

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
pageSize`, and `pageSize + slack ≤ bytes.length`. `slack` records the overrun
bytes the pager allocates after the page image: `0` for an exact allocation,
and `8 + sizeof(MemPage)` (144) for the probe's pager-shaped
`malloc(pageSize + 8 + sizeof(MemPage))`. The probe's 8-byte prefix is its
conservative lower bound for the pcache line, whose real overrun is
`ROUND8(sizeof(PgHdr1)) + szExtra`; the model needs only the recorded
`slack`. A page's kind is one of the four values `intKeyLeaf`,
`intKeyInterior`, `indexLeaf` and
`indexInterior`; the checked primitives are `get2byte`, `get4byte`,
`getVarint` and `cellPointers`, and the pipeline is `decode`.

`getVarint` is the pinned reader's big-endian base-128 walk (`getVarintGo`),
lazy over at most nine positions: the first byte is most significant, each
continuation contributes seven bits, and the ninth contributes all eight.
`readByte` is bounded by `bytes.length`, so a pager-shaped page may read into
its recorded overrun area; `varintReadExtent` states the width a walk attempted
even when the varint is refused. `computeCell` applies the pinned four-byte
`nSize` clamp in the two leaf kinds (`intKeyLeaf`, `indexLeaf`); an interior
cell already has `nSize ≥ 5`, so no clamp is written there.

The property is `DecodeSafetyClaim : ∀ p : Page, DecodeReadSafe p ∧
AdmissionSafe p`. `DecodeReadSafe` requires every extent in `Decoded.reads` to
fit the allocated buffer (`bytes.length`), where `reads` is the two header
extents `(0, 1)` and `(3, 2)`, the pointer array `(cellOffset, 2 * nCell)`,
each admitted cell extent and each admitted cell's varint extents.
`AdmissionSafe` still requires every admitted cell extent to fit `usable` and
`nCell ≤ mxCell pageSize`. The universal claim is proved as `decodeSafetyClaim`
in `Sealean/Sqlite/Btree/SafetyProof.lean`, for every page in the admitted
domain.

The result comprises sixteen theorems: `decode_cells_fit`,
`decode_nCell_le_mxCell`, `decode_extents_fit`, `admissionSafe`,
`decode_readSafe`, `decodeSafetyClaim`, `decodeSafetyClaim_goodPage`,
`getVarint_page8100_page8001`, `page8100_oversize`, `page8001_admitted`,
`floorPage_admitted`, `nineBytePage_admitted`, `pagerLookahead_rejected`,
`lookaheadPage_rejected`, `interiorCell_nSize_ge_five` and
`interiorPage_admitted`. The axiom receipt is the `#print axioms` block in
`Sealean/Checks.lean`; the axiom check `bash tests/checks/axioms.sh` allows only
`propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`.

The native evidence (recorded in `tests/btree/triage.md`) is the route
`bash tools/btree_native.sh --source DIR [--cc CC] [--negative]`, its behavior
contract `bash tests/btree/native_witness_contract.sh [--cc CC]`, and the
source pin `bash tools/btree_source_pin.sh --check --source DIR`. The route
uses `--source` only for the source-pin half and compiles the tracked
projection for the decode cases; its observed totals are `11 passed, 0 failed`
for the no-source `--negative` run the contract drives, `12 passed, 0 failed`
with `--source` (10 without either flag), and the source pin reports `22
passed, 0 failed`. The contract asserts the route's rows H1-H2 and reports `2
passed, 0 failed`. The pager-shaped allocation
(`malloc(512 + 8 + sizeof(MemPage))`, model `slack = 144`) is clean. On the
exact 512-byte allocation (`slack = 0`) the probe reports an AddressSanitizer
`heap-buffer-overflow`, `READ of size 1`, in `cellSizePtrTableLeaf`; the walk's
attempted extent `varintReadExtent (508, 5)` ends at 513, past `bytes.length =
512`, so the model refuses the varint where C reads at offset 512. No C bug
appears under the pager-shaped allocation, and the mmap page path is outside
the stated buffer contract.

## Model fidelity

The three base model gaps are closed under the recorded contracts, and none of
the closures claims a C bug.

1. **Varint byte order.** `getVarintGo` reads big-endian base-128 like
   `sqlite3GetVarint`. `getVarint_page8100_page8001` fixes the two-byte flip:
   `getVarint page8100 400 = some (128, 2)` and `getVarint page8001 400 = some
   (1, 2)`. `page8100_oversize` rejects `page8100` at the size guard (cell size
   131) and `page8001_admitted` admits `page8001` at cell `(400, 4)`, matching
   the reader's rows.
2. **Recorded lookahead and the pager overrun.** `Decoded.reads` records the
   two header extents, the pointer array, each admitted cell extent and each
   admitted cell's varint extents, bounded by `bytes.length`.
   `nineBytePage_admitted` records the nine-byte extent `(200, 9)`;
   `pagerLookahead_rejected` records `(508, 5)` on the pager shape, where the
   byte at 512 lies inside the overrun; `lookaheadPage_rejected` records the
   same attempted extent on an exact allocation, where `readByte` returns
   `none` and the decode reports `.varintOverflow`, identifying without
   performing the read the sanitizer reports.
3. **Four-byte clamp.** The two leaf kinds apply the pinned clamp
   (`src/btree.c:1368,1407`, projected at
   `c/sqlite-btree/btree_pin.c:440,479`); `floorPage_admitted` records the cell
   `(504, 4)`, the parse sum 2 raised to the reader's extent 4. The pointer
   guard already gives `pc ≤ usable - 4`, so no admission changes.

The selected `get2byteAligned` form is an aligned two-byte load; the model reads
two bytes. The pin records that alignment-dependent form rather than claiming a
correspondence.

### Bounded items

Each item below is a limit of the stated claim, recorded rather than modelled;
none is a C bug, and the C side is unchanged.

- **The non-leaf pointer bound.** The model keeps `ptr + 4 ≤ usable` for every
  kind; C bounds an interior pointer by one less than a leaf pointer. At
  `ptr = usable - 4` an interior cell has `nSize ≥ 5`
  (`interiorCell_nSize_ge_five`), so the size guard refuses the pointer (on an
  exact allocation the key-varint read at `usable` fails first) and the
  admitted set is unchanged; `interiorPage_admitted` records the reader's
  `interior-child ok` shape at extent 5. If a later change lets an interior
  cell size fall below five, the extra bound must be added or the claim
  restated.
- **The payload varint's 32-bit truncation.** The reader masks the payload to
  32 bits (`btree_pin.c:386`); the model keeps the full `Nat`. For a payload of
  `2 ^ 32` or more the local-payload split and the cell size can differ. No
  cell-size correspondence is claimed.
- **The size-only scan's ninth-byte skip.** `cellSizePtrTableLeaf` reads eight
  bytes and skips the ninth without reading it, while the model's value-reading
  varint reads all nine. On an admitted cell the difference is bounded by the
  cell extent, so it cannot produce an out-of-allocation read;
  `nineBytePage_admitted` records the model's nine-byte read.
- **The mmap page path.** The page images here come from `malloc`; the mmap
  path has its own allocation shape and is untested. It stays outside the
  stated buffer contract.
- **`payloadOff` is not the reader's `pPayload`.** For `intKeyLeaf` the model's
  `payloadOff = cell + n1` points at the key varint, not at the first payload
  byte. No theorem uses it; correcting the arithmetic is separate from the
  decoder correspondence.

## Trust boundaries

- The admitted-C reader (`Sealean/C/Frontend.lean`, `Sealean/C/Source/Program.lean`)
  is trusted, and no elaboration-preservation theorem is claimed.
- The btree model is a hand-written level statement about the pinned decoder
  after its checks, not a projection of the C bytes.
- `sqlite3VdbeSerialGet` and `sqlite3VdbeMemSetNull` are declared rather than
  projected; the byte reads inside them are outside the statement.
- The pager is trusted for the allocation it reports: at least `pageSize +
  slack` bytes, with `slack` the recorded overrun (`8 + sizeof(MemPage)` = 144
  in the probe, a lower bound for the pcache line's
  `ROUND8(sizeof(PgHdr1)) + szExtra`), and the recorded `pageSize`/`usableSize`.
  Those are the `Page` fields the module admits.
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
