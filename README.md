<p align="center"><img src="assets/sealean-repo-banner.svg" alt="SeaLean" width="100%"></p>

# SeaLean

A Lean model of a C subset's semantics, and the contract language stated over
it. There is no compiler, no lowering and no target correspondence here: the
deliverable is the semantic surface a C contract is written and proved against.

The shipped C JSON parser entry carries a kernel-checked theorem,
`Sealean.C.Source.shipped_json_parse_c_correct : ShippedJsonParseCCorrect`
(`Sealean/C/Source/`), stated over an independent Lean source semantics for
every admitted `json_parse` call: the returned status word and, through the
public decode, the committed count and record prefix, agreement with the
reference policy, and the written-region and input frame.
`docs/c-json-parser.md` is the full record of the theorem, its limits and its
trust boundary.

The pinned SQLite WAL checksum body is the second translation unit bound to a
kernel-checked Lean term: `Sealean/Sqlite/Wal/Program.lean` reads
`c/sqlite/wal_pin.c` at elaboration time, and the kernel checks the emitted
`walChecksumBytes` term's typing, a census of its loop, seed and output shapes,
and a mutation control; `walChecksum_correct` then proves that every admitted
call of that term has one final heap reached by every maximal run without fault
or divergence, with the two output words equal to the format's eight-byte-group
fold and every cell outside the eight output bytes unchanged. The pinned WAL
decoder and its `sqlite3Get4byte` helper are the third:
`Sealean/Sqlite/Wal/Decoder.lean` reads the same pin, and the kernel checks the
emitted `walDecoderProg` term's typing, a census of the decoder body's field
reads, stores and guard shapes with a near-miss control, a concrete run of the
helper, and a salt-offset mutation control; `walDecodeFrame_correct` proves its
exit table — return 1 exactly for an accepted frame and 0 otherwise, the
big-endian page number and database size written on acceptance and the outputs
unchanged on rejection, the salt, nonzero page number and nonzero page size
guards, the stored words compared against the running checksum candidate, and
the rolling pair left at that candidate after a guard-passing mismatch
(`guardsHold f = true`) but at the previous pair after an early guard failure.
Every exit row is under `WalDecoderAdmitted`.

The accepted-prefix results in `Sealean/Sqlite/Wal/Prefix.lean` (C1-C24) fold
acceptance at a caller-supplied order through a caller-supplied finite frame
list, stop at the first rejection, and agree with the format fold when the
24-byte WAL header is present and every returned frame's contribution is a
whole number of eight-byte groups; the decoder rows there take
`WalDecoderAdmitted` and `RecoveryLayout P` per call, so no heap is threaded
across calls and no recovery loop, filesystem I/O, index update, transaction
application or commit handling is modelled. Acceptance means agreement with the
format recurrence, not authenticity. The execution claims
(`walChecksum_correct`, `walDecodeFrame_correct` and the C20/C21 decoder rows)
are about the emitted terms under their stated admissions, while the scan's
equations and fold laws are format-model properties; neither is a claim about
the C source's meaning or compiled code. `docs/sqlite-wal.md` is the full record;
`docs/c-semantics.md` section 9 states what those readers refuse and where their
trust boundaries lie.

The Pillow JPEG decoder case is the fourth kernel-checked unit:
`Sealean/Pillow/Jpeg/Contract.lean` states the row-buffer relation
`bytes = (bits * xsize + 7) / 8`, the allocation overflow test, the 13.0.0
geometry guard and the libjpeg scanline read; `Sealean/Pillow/Jpeg/GuardProof.lean`
emits the guard and one read from the pinned `c/pillow/jpegdecode_13.c` and the
unguarded 12.3.0 read from `c/pillow/jpegdecode_12.c` at elaboration time, types
both slices, and proves that a firing guard returns the i32 word for `-1` before
any read and a passing guard reaches a read whose assumed
`output_width * output_components` extent fits the row buffer, while the 12.3.0
form is refuted at the SOF3 witness by a 600-byte buffer and a 1200-byte write.
libjpeg's output geometry and write extent are the named trust boundary, and
`docs/pillow-jpeg.md` is the full record. The slice is the guard and one read,
not the decode loop, and the native AddressSanitizer result recorded in
`tests/pillow/README.md` is an observation of two pinned fixtures and two pinned
builds rather than a theorem.

The SQLite btree page/record decoder model is the fifth kernel-checked unit,
after the JSON parser, the WAL checksum, the WAL decoder and the Pillow case.
`Sealean/Sqlite/Btree/SafetyProof.lean` proves
`decodeSafetyClaim : DecodeSafetyClaim`, for every page in the admitted `Page`
domain (`512 ≤ pageSize ≤ 65536`, `480 ≤ usable ≤ pageSize`, `pageSize + slack ≤
bytes.length`, where `slack` is the pager's overrun allocation: `0` for an exact
buffer and `144` for the recorded pager-shaped one), through the sixteen
theorems listed in `docs/safety.md` and `Sealean/Checks.lean`, including
`page8100_oversize`, `page8001_admitted`, `floorPage_admitted`,
`nineBytePage_admitted`, `pagerLookahead_rejected` and `lookaheadPage_rejected`.
The model reads the payload and key varints big-endian and lazily, records the
pointer-array, cell and varint extents in `Decoded.reads` against the allocation,
and applies the pinned four-byte leaf cell-size clamp. The three base model gaps
(varint byte order, the unlogged lookahead/read set, and the missing clamp) are
closed; the residual boundary is model-level: the model is not a projection of
the C bytes, the faulting read in the exact-512 ASan report is stated by the
recorded attempted extent, which the model refuses rather than performs, the
mmap page path is outside the stated buffer contract, and no cell-size
correspondence is claimed for payload varints of `2 ^ 32` or more.
The native route
`bash tools/btree_native.sh --source DIR [--cc CC] [--negative]` and its
contract `bash tests/btree/native_witness_contract.sh` observe the compiled
projection's access behaviour under two allocation shapes; that is an
access-level observation, not a claim about a binary or an exploit.
[docs/safety.md](docs/safety.md) is the full record of the laws, the btree
result and the claim boundary.

The source-layer progress API in `Sealean/C/Source/Progress.lean` records
reachability and classification over the sequential source semantics:
`AdmittedEntryState` is a program-generic admission predicate (`checkProgram`
plus a named entry lookup), `StateSafe` combines program typing with syntactic
return safety, and `admittedEntry_progress` / `admittedEntry_not_stuck` prove
that every state reachable from an admitted entry is terminal or has a
continuing `SStep` successor, with preservation at call and return boundaries.
The stuck, faulting, returning and diverging classifications have distinct
kernel-checked witnesses and mutual-exclusion lemmas. Progress applies only to
reachable states of admitted entries and means terminal or one continuing
step, not termination (`spinProg` diverges); the stuck witness is necessarily
non-admitted because typing admits `.ret none` only at `void`; the
classification is over legacy `SStep`, not `SStepWith`.

The semantic core is modelled on CompCert's Clight and memory model, the C
target of verified compilation (what [CertiRocq](https://zoep.github.io/blog/2026/12/04/certirocq-verified-compiler/)
emits C in). That is the semantic lineage, not a build step: this repository
contains no C-to-Clight compiler and imports no Clight AST. The C bytes are read
by the trusted admitted-C reader (`Sealean/C/Frontend.lean` and
`Sealean/C/Source/Program.lean`) into `Sealean.C.Source`. Concretely:

- pointers are `(block, offset)` values, never machine addresses;
- memory is a partial map from block identity to an allocation, with byte cells
  that are a concrete byte, a fragment of a stored pointer, or undefined;
- expressions are pure and evaluated left to right, as in Clight; all effects
  are statements;
- `load` and `store` are partial: bounds, alignment, initialization and write
  permission are checks that fail with a named fault.

`docs/c-semantics.md` states the model, what is borrowed, what differs, and how
to write a contract. The modules under `Sealean/Examples/` are worked,
kernel-checked contracts: `StoreByte`, `Skip`, `Whitespace`, `Number`,
`Literal`, `String` and `Emit`.

## C work

The C-work programme delivered a Lean front end for the admitted C subset. Its
parser builds the fork's real generated Cabs types, and its adapter translates
those types into `Sealean.C.Source`; the translation is tested by checked rows,
not proved. The kernel theorems are about the emitted source terms and do not
flow back through the front end.

The pinned OCaml Cerberus oracle and the Cabs fixtures are a development
reference, never a kernel or build component. No compiler, binary, ABI, exploit
or reachability claim is made.

`Sealean/C/Source/PackNonzero.lean` is the source-pinned C kernel for
`c/pack_nonzero.c`: `candidateProgram` emits `cPackProgram` with
`cPackProgram_check` and `cPackProgram_typed`, and `cPack_satisfies` /
`cPack_result` prove its total-correctness contract, retained postcondition and
destination-range frame over the independent source semantics. The parser,
translator, `emitProgramExpr` and `checkProgram_sound` are the trusted front
end; the kernel checks the emitted term's verdict and typing, not C-source or
Clang correspondence. `tests/pack/check.sh` pins the fixture SHA-256, runs the
Clang LP64 width/signedness diagnostic, and checks the axiom census for the
emitted theorem, contract theorems and the reusable source rules beside the
semantics; `docs/pack-nonzero.md` states the details.

- [docs/c-work.md](docs/c-work.md) — the programme record, evidence and residuals.
- [docs/planning/c-frontend.md](docs/planning/c-frontend.md) — the Cabs-to-source adapter.
- [tests/frontend/README.md](tests/frontend/README.md) — the translation fixtures and pins.
- [docs/planning/lean-c-parser.md](docs/planning/lean-c-parser.md) — the Lean lexer and parser.
- [docs/planning/c-coverage.md](docs/planning/c-coverage.md) — the admitted-subset coverage.
- [docs/candidate-importer.md](docs/candidate-importer.md) — the named candidate program importer.
- [docs/pinned-slice.md](docs/pinned-slice.md) — the reusable source-pinned slice reader and mutation control.
- [docs/pack-nonzero.md](docs/pack-nonzero.md) — the source-pinned pack-nonzero kernel and its trust boundary.
- [docs/planning/cerberus-oracle.md](docs/planning/cerberus-oracle.md) — the Cabs oracle bridge.
- [docs/releases/0.2.0.md](docs/releases/0.2.0.md) — the 0.2.0 release record.
- [docs/releases/0.3.0.md](docs/releases/0.3.0.md) — the 0.3.0 release record.

## External contract interface

`Sealean.External` is the stable downstream contract interface for external
proof layers. A downstream Lean library supplies explicit layouts and prelude
through `ExternalInputs` (converted unchanged to `SliceInputs`), declares an
opaque primitive with `OpaquePrimitive`, imports a small admitted body through
the existing pinned-slice or candidate entry points, and consumes and composes
the body's sequential `SingleThreadTheorem` with `NamedAssumption` values and
`TrustBoundary` metadata through `composeExternal`. Opaque primitives are
Lean-level contracts carrying an explicit assumption id and an explicit
`ExternContract.Realized` hypothesis; the interface records assumptions and
never discharges them. It adds no new dependency and no concurrency, thread,
weak-memory, atomic or runtime semantics, and no compiler, lowering, ABI or
C-source correspondence is claimed; its partial and non-returning contract
vocabulary extends only the sequential model with declared-abort and partial
outcomes. Source-pinned or candidate C helpers calling declared opaque primitives translate through the registry-aware C-text route (`pinnedSliceProgramWithExtern`, `candidateProgramWithExtern`, `readExternalPinnedSlice`, `importExternalCandidate`) with no manual `.externCall` AST construction, and the registry-aware external surface (`SingleThreadTheoremWith`, `ComposedResultWith`, `composeExternalWith`) consumes that semantics while keeping named assumptions visible in the trust boundary. `SequentialContract` carries pre-state, post-state/result, footprint, fault and assumption clauses; `SequentialContract.Satisfies`/`SatisfiesWith` normalize it over source runs through `toSingleThreadTheorem`/`toSingleThreadTheoremWith`, and `composeExternal` retains optional contract metadata. The full API, trust-boundary statements and non-claims are in
[docs/contract-interface.md](docs/contract-interface.md). The external check,
[tests/external/check.sh](tests/external/check.sh), is:

```bash
nix develop "path:$PWD" -c bash tests/external/check.sh
```

`tests/external/check.sh --docs` verifies the documented tokens, exact API and
non-claim clauses and markdown links in this README and
`docs/contract-interface.md`, with deletion and token-preserving near-miss
controls.

## newuidmap

The newuidmap authorization theory is a model-level Lean development of the UID-map
policy, the pinned check-and-format path and the `/etc/subuid` environment. A
kernel-checked refinement extends it to the pinned shadow-utils closure at a stated
boundary: its theorems relate Lean transcriptions of the admitted control flow to
the theory for every admitted input, while the agreement between each transcription
and its admitted typed IR body is a named premise (T3), not a theorem, so the
source-level reading holds only through that premise. A C-semantics bridge
programme continues the refinement and narrows that premise at named boundaries:
per boundary, under an enumerated interface or heap premise, a kernel-checked
theorem relates the transcription to the theory, and, where an executor run
exists, a successful executor run to the source relation, at one stated
observable, while the whole-body execution of a closure function and a single raw run of `main` remain measured and open. Neither part
claims compiler, binary, ABI, linker, machine-code or kernel-application
correspondence. The published direct typed-semantics boundary in
`Sealean/Newuidmap/Bridge/Publication.lean` states the write-request theorem over
a coherent local-file delegation snapshot, ending at the reached `write(2)` call
boundary, with explicit exclusions (no kernel installation, compiler, binary, ABI,
linker or machine-code correspondence, live NSS plugin semantics, live
`commonio` store equality, whole-body `write_full` execution or
heap/block/permission/pointer/bytes relation) and no relational reconciliation,
because the consumer census found no consumer requiring it.

- [docs/newuidmap.md](docs/newuidmap.md) — the programme record: the model theorem chain, axioms, source gates, build and differential results and boundary, and §13–§19's refinement theorem, axioms, admission gate, trusted contracts and exclusions.
- [docs/planning/ROADMAP.newuidmap.md](docs/planning/ROADMAP.newuidmap.md) — the N0–N14 work DAG.
- [docs/planning/ROADMAP.newuidmap-refinement.md](docs/planning/ROADMAP.newuidmap-refinement.md) — the R0–R8 refinement DAG.
- [docs/planning/ROADMAP.newuidmap-semantics.md](docs/planning/ROADMAP.newuidmap-semantics.md) — the S0–S7 C-semantics bridge DAG.
- Bridge item pages: [reference](docs/planning/newuidmap-semantics.md), [coverage](docs/planning/newuidmap-semantics-coverage.md), [authorization](docs/planning/newuidmap-semantics-authorization.md), [conversion](docs/planning/newuidmap-semantics-conversion.md), [serialization](docs/planning/newuidmap-semantics-serialization.md), [pinned](docs/planning/newuidmap-semantics-pinned.md), [backend](docs/planning/newuidmap-semantics-backend.md), [write](docs/planning/newuidmap-semantics-write.md), [environment](docs/planning/newuidmap-semantics-environment.md), [pilot](docs/planning/newuidmap-semantics-pilot.md), [failure paths](docs/planning/newuidmap-semantics-failure-paths.md) and [final published boundary](docs/planning/newuidmap-semantics-final.md).
- Refinement item pages: [admission](docs/planning/newuidmap-refinement-admission.md), [importer](docs/planning/newuidmap-refinement-importer.md), [ABI](docs/planning/newuidmap-refinement-abi.md), [extern contracts](docs/planning/newuidmap-refinement-extern.md), [units](docs/planning/newuidmap-refinement-units.md), [pilot](docs/planning/newuidmap-refinement-pilot.md) and [environment](docs/planning/newuidmap-refinement-env.md).
- [docs/planning/newuidmap-policy.md](docs/planning/newuidmap-policy.md) — `Covers`/`Authorized` and the endpoint decision.
- [docs/planning/newuidmap-source-pin.md](docs/planning/newuidmap-source-pin.md) — the shadow-utils pin and LP64 profile.
- Item pages: [conversion](docs/planning/newuidmap-conversion.md), [allocation](docs/planning/newuidmap-alloc.md), [extern contracts](docs/planning/newuidmap-extern.md), [serializer](docs/planning/newuidmap-serialize.md), [grammar admission](docs/planning/newuidmap-grammar.md), [file backend](docs/planning/newuidmap-file.md), [verifier](docs/planning/newuidmap-verify.md), [write request](docs/planning/newuidmap-write.md), [pilot](docs/planning/newuidmap-pilot.md), [environment](docs/planning/newuidmap-env.md) and [differential](docs/planning/newuidmap-differential.md).

## Build

Every command runs through the flake; no activated shell is needed.

```bash
nix develop "path:$PWD" -c lake build SealeanCore
nix develop "path:$PWD" -c lake build SealeanAll
nix develop "path:$PWD" -c bash tests/checks/axioms.sh
nix develop "path:$PWD" -c bash tools/check_parser_source.sh --gate
```

`path:$PWD` names the flake source explicitly, so an uncommitted tree is
exercised. The flake builds the official Lean 4.35.0 release that
`lean-toolchain` names and puts it in a dev shell with a C compiler, `clang`,
cmake, GNU make, `pkg-config`, and Python with `setuptools` and `pybind11`.
`nix flake check` checks the flake's outputs; it builds no library and proves
no behavior. `nix fmt` runs the configured formatters.

`nix develop "path:$PWD" -c lake build SealeanCore` builds the core library
target. `nix develop "path:$PWD" -c lake build SealeanAll` builds the full
tree: the semantics, the parser/JSON proof layer, the Newuidmap, SQLite and
Pillow pilots, the worked contracts, and the executable checks in
`Sealean/Checks.lean`. Bare `lake build` is the default `SealeanAll` build.
The component targets are `SealeanCore`, `SealeanParserJson`,
`SealeanNewuidmap`, `SealeanSqlite`, `SealeanPillow`, `SealeanExamples` and
`SealeanChecks`, with `SealeanAll` as the aggregate. The axiom check re-elaborates
`Sealean/Checks.lean` and requires every `#print axioms` report to name only
`propext`, `Classical.choice` and `Quot.sound`. The source gate pins the sha256
of `c/json_parser.c` and `c/json_parser.h` and the canonical body lines, then
re-elaborates `Sealean/C/SourceSemantics.lean`, `Sealean/C/Source/Program.lean`
and the source-body modules, so the C bytes are read again rather than taken
from a cached build.

The newuidmap refinement and C-semantics bridge gates are conditional and are not
part of `lake build`: the refinement gates
`tests/newuidmap/refinement/admission/run.sh` and
`tests/newuidmap/refinement/{units,pilot,env}/run.sh`, the ten bridge harnesses
`tests/newuidmap/bridge/{conversion,authorization,serialization,write,writereq,environment,backend,pilot,pinned,totality}/run.sh`,
and the semantics-coverage gate `tests/frontend/semantics-coverage/run.sh`. The
extern contract gate `tests/extern/check.sh` is also conditional. The
modes that read the admitted closure need the recorded admission dumps, the
pinned shadow-utils tree and the configured build.

## Contract examples

A contract is a `Contract` — a precondition and a postcondition over the
argument list, the initial heap, the returned value and the final heap — and the
claim is `SatisfiesTotal` (or `Verified`, which adds fault freedom). The worked,
kernel-checked instances live in `Sealean/Examples/`.

### Straight line: `store_byte`

```lean
def storeByteFunc : Func where
  name := "store_byte"
  params := [{ name := "p", ty := .ptr .u8 }]
  ret := .void
  body :=
    .seq (.assign (.deref (.var "p" (.ptr .u8)) .u8) (.const (.int 42) .u8))
      (.ret none)

/-- `p` points at a live, writable, in-bounds byte. -/
def storeBytePre (args : List Val) (m : Mem) : Prop :=
  ∃ b o, args = [.ptr b o] ∧ m.inBounds b o 1 = true ∧ m.writable b o 1 = true

/-- The byte reads back as 42; every other block and every cell of the written
block outside the stored byte is unchanged. -/
def storeBytePost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ b o, args = [.ptr b o] ∧ v = .undef ∧
    m'.load .u8 b o = .ok (.int 42) ∧
    (∀ b' j, b' ≠ b → m'.cell? b' j = m.cell? b' j) ∧
    (∀ j, ¬ (o ≤ j ∧ j < o + 1) → m'.cell? b j = m.cell? b j)

def storeByteContract : Contract where
  pre := storeBytePre
  post := storeBytePost

theorem storeByte_totalCorrect : SatisfiesTotal storeByteFunc storeByteContract := by
  refine satisfiesTotal_of_triple ?_
  …
```

The proof goes through the statement triples in `Sealean/Proofs/Hoare.lean`:
`satisfiesTotal_of_triple` turns a triple at `.stop` into the total-correctness
claim, `seq_rule` and `assignHeap_rule` discharge the statements,
`retNone_rule` the `return;`, and `store_frame` frames the store; its load fact
is `Mem.stored_load` and the store is `Mem.store_eq_stored`.

### Loop: `skip_whitespace`

```lean
/-- `i ≤ n`, the buffer is in bounds and every byte in `[i, n)` is readable. -/
def wsPre (args : List Val) (m : Mem) : Prop :=
  ∃ blk b o i n,
    args = [.ptr b o, .int (i : Int), .int (n : Int)] ∧
    m.blocks b = some blk ∧ i ≤ n ∧ n < 2 ^ 64 ∧
    m.inBounds b o n = true ∧ wsReadable m b o n

/-- Return the first non-whitespace index in `[i, n]`; memory is unchanged. -/
def wsPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ b o i n r,
    args = [.ptr b o, .int (i : Int), .int (n : Int)] ∧ v = .int (r : Int) ∧
    i ≤ r ∧ r ≤ n ∧ wsPrefix m b o i r ∧ (r = n ∨ wsNonWs m b o r) ∧ m' = m

def wsContract : Contract where
  pre := wsPre
  post := wsPost

/-- The loop invariant: the cursor is between `i₀` and `n`, the memory is
unchanged, and the bytes before the cursor are whitespace. -/
def wsInv (b : Block) (o : Offset) (i₀ n : Nat) (m₀ : Mem) : Env → Mem → Prop :=
  fun env m => ∃ i, i₀ ≤ i ∧ i ≤ n ∧ m = m₀ ∧ env = wsEnv b o i n ∧
    wsPrefix m₀ b o i₀ i

def wsVar (env : Env) (m : Mem) : Nat := …   -- n - i

theorem skipWs_totalCorrect : SatisfiesTotal skipWsFunc wsContract := by
  -- ws_total runs while_rule with I := wsInv, V := wsVar, P := wsOutcomePost
  …
```

`Sealean/Proofs/While.lean` supplies the rule: `while_rule` takes an invariant,
a strictly decreasing `Nat` variant, and the pass, exit and fault premises;
`while_triple` is the same rule in the statement-triple format.

### Statement triples and the frame rule

```lean
/-- A statement-level total-correctness triple: from every `P`-state, running
`st` in continuation `k` reaches an outcome satisfying `Q`. -/
def Triple (P : Env → Mem → Prop) (st : Stmt) (k : Cont) (Q : Outcome → Prop) : Prop :=
  ∀ env m, P env m → ∃ o, Q o ∧ HaltsTo ⟨env, m, st, k⟩ o

/-- The frame rule: a stable assertion, the written cell and their disjointness
hold after the store, together with the footprint agreement. -/
theorem store_frame {P : Assertion} {m m' : Mem} {c : Chunk} {b : Block}
    {o : Offset} {v : Val} (hstable : Stable P b o (Chunk.size c))
    (hs : m.store c b o v = .ok m')
    (hd : P.fp.Disjoint (Footprint.range b o (Chunk.size c)))
    (hP : P.holds m) (hload : m'.load c b o = .ok v) :
    (Assertion.star P (Assertion.pointsTo b o c v)).holds m' ∧
      agreesOutside m m' (Footprint.range b o (Chunk.size c)) := …

/-- A triple at the empty continuation is the contract's total correctness. -/
theorem satisfiesTotal_of_triple {f : Func} {c : Contract}
    (h : ∀ args m, c.pre args m →
      Triple (fun env m' => env = bindArgs f.params args ∧ m' = m)
        f.body .stop (Returns (c.post args m))) :
    SatisfiesTotal f c := …
```

The frame rule needs `Stable P`: the assertion must survive the write. Only
`pure` is currently discharged, and that gap is recorded in `docs/c-semantics.md`
rather than hidden by weakening `star`. `Assertion.star` and
`Assertion.pointsTo` are consumed by this rule; the loop rule's triple form is
used by `loop_total` in `Sealean/Proofs/While.lean`.

## Limits

Contracts are stated over the core `Func` term. The benchmarked SIMD producer is
not yet connected to it. The shipped scalar entry `json_parse` in
`c/json_parser.c` is proved total and fault-free in
`Sealean/Examples/ParserFull.lean`, whose canonical-line guards and source
digest bind it to that exact C text: every admitted call terminates, writes only
the tape prefix its record count bounds, leaves the rest of memory unchanged,
and returns the reference status, with the reference token list on `ok`. Its
reference is the tokenizer in `Sealean/Json/Walk.lean` and the machine in
`Sealean/Examples/Grammar.lean`, not Lean-LLVM's parser; its limits are an input
bound `bs.length < 2 ^ 30`, the representability bound the record word's 30-bit
token offsets impose, an eight-level nesting stack, a caller capacity `2 ≤ cap`
with `cap < 2 ^ 64`, and a record budget of `cap - 2` from the caller's `cap`. `Sealean.Json.jsonParse_entry_correct_cReference`
in `Sealean/Json/CBoundary.lean` is the unconditional call-boundary theorem: it
starts from that entry's actual arguments and initial heap, proves termination,
terminal uniqueness and fault freedom, identifies the returned status word with
the reference status and the decoded final heap with the entry's observation,
and states the reference's `ok`, `invalid`, capacity and depth policy under the
shipped `json_parse` name, discharging the five-field `CReferencePremise` at the
constructed canonical `cReference`.

`Sealean.Json.json_parse_c_total_correct` is the reified-model-body theorem. It
starts from the reified shipped `json_parse` body `sourceJsonParse` and the
admission `sourceAdmittedCall` — the four-argument shape, `2 ≤ cap` with
`cap < 2 ^ 64`, an 8-byte-aligned tape whose whole region
`[tape, tape + 8*cap)`, both header words included, is disjoint from the input —
and gives termination, terminal uniqueness, fault freedom, the returned status
word, the written-region frame with per-byte input and unrelated-cell
preservation, the public decode `decodePublicResult` to `cEntryObservation bs
cap`, and the `cReference` policy on the `ok` and refusal branches.
`sourceSummarySteps` records the entry's two replaced summary steps (`json_lex`
and, on `ok`, `json_machine`); `sourceReachableSteps` bundles all eight
kernel-to-source links.

The final source-level theorem is
`Sealean.C.Source.shipped_json_parse_c_correct : ShippedJsonParseCCorrect`
(`Sealean/C/Source/Public.lean`), stated over the independent source semantics
and the `Program` term that `Sealean/C/Source/Program.lean` emits from the same
pinned bytes at elaboration. For every `sourceAdmittedCall` it gives a
returning run, terminal uniqueness, fault freedom, the status word, the `8*cap`
written-region frame with every input byte preserved, the committed record
prefix, and the `cReference` policy. `docs/c-json-parser.md` states both
theorems, their limits and their trust boundary.

The reified-model-body theorem reaches the C text through a checked front end:
`Sealean/C/SourceSemantics.lean` elaborates the exact `c/json_parser.c` and
`c/json_parser.h` bytes at build time and the kernel checks that each emitted
definition is definitionally equal to its proved model, at the LP64 target —
`int` 32 bits, `long` and pointers 64, bytes little-endian. The front end is
trusted and no elaboration-preservation theorem is claimed, so this is a
checked term equality, not a refinement proof; `tools/check_parser_source.sh`
pins both digests and the canonical body lines. Stock compilation of the C
remains a separate trust assumption.

`Sealean.Json.jsonParse_entry_correct` remains the general-premise form taking
`(P : CReferencePremise cap r)`; `docs/c-json-parser.md` states the theorem and
its trust boundary. `ParserSlice.lean` and
`ParserScalars.lean` keep the earlier narrower bodies. Calls are first order
over `Func` terms, with no global environment and no recursion;
struct fields and array elements are lvalues over the caller's memory. There
are no floats, no `switch`/`goto`, and no integer/pointer casts in the core
`Func` terms; the admitted C source subset adds only the null-pointer constant
zero cast to a pointer destination, while nonzero integer/pointer casts remain
refused. Nothing here
claims correspondence to a C compiler or to machine code. `docs/planning/ROADMAP.md` records
these as explicit items rather than silent gaps.
