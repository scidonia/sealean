# SeaLean handoff — verify SQLite WAL frame validation

**Objective.** Prove that SQLite 3.55.0’s C function `walDecodeFrame`, invoked on a complete frame in an admitted recovery context, accepts exactly the frames selected by an independent byte-level specification. Prove what the caller observes on every exit. The first independently publishable milestone is the source-level correctness of `walChecksumBytes` for every admitted input, both WAL byte orders, and all three loop paths.

**Start here.** Work in `scidonia/sealean`. Read its `AGENTS.md`. Start tasks A, B and C below before building a general C frontend. The first implementation decision is whether SeaLean can express one genuine SQLite checksum iteration, with the original pointer effects and typed loads, under a documented target profile. The final claim concerns execution in SeaLean’s C source semantics. Filesystem reads, crash recovery, synchronization, checkpointing and compiler-to-machine correspondence are separate claims.

## Baselines and code to read

| Item | Reviewed baseline | Use |
|---|---|---|
| SeaLean | [`276d0281ac016b0e3e81492595bd41ac13b8b532`](https://github.com/scidonia/sealean/tree/276d0281ac016b0e3e81492595bd41ac13b8b532), Lean 4.35.0 | Read [source syntax](https://github.com/scidonia/sealean/blob/276d028/Sealean/C/Source/Syntax.lean), [reader and typed program](https://github.com/scidonia/sealean/blob/276d028/Sealean/C/Source/Program.lean), [execution](https://github.com/scidonia/sealean/blob/276d028/Sealean/C/Source/Exec.lean), and [public JSON proof](https://github.com/scidonia/sealean/blob/276d028/Sealean/C/Source/Public.lean). Reuse the memory model and call semantics. The existing reader and entry-specific checks are specialized to JSON. |
| SQLite | [Release 3.55.0](https://sqlite.org/releaselog/3_55_0.html), Git mirror `65ceee7c97b1ec3db2c2e76a78f3c254abc1d473`, [Fossil check-in](https://sqlite.org/src/info/c63252be05c68d554991a6c822b67595ea358916c16f2c27d1c611000e56a985) | SHA-256 of `src/wal.c` is `baff5a6c5a312412b9efe0895c12fe5e9d4cb3be38cd0bb33ae0e9fc4e250db3`. Pin the dependencies and selected preprocessing configuration alongside it. |
| C entry and callers | [Checksum](https://github.com/sqlite/sqlite/blob/65ceee7c97b1ec3db2c2e76a78f3c254abc1d473/src/wal.c#L874-L953), [decoder](https://github.com/sqlite/sqlite/blob/65ceee7c97b1ec3db2c2e76a78f3c254abc1d473/src/wal.c#L1032-L1084), [recovery call site](https://github.com/sqlite/sqlite/blob/65ceee7c97b1ec3db2c2e76a78f3c254abc1d473/src/wal.c#L1455-L1552), [four-byte helper](https://github.com/sqlite/sqlite/blob/65ceee7c97b1ec3db2c2e76a78f3c254abc1d473/src/util.c#L1766-L1785) | Follow the selected definitions of `Wal`, `WalIndexHdr`, `BYTESWAP32`, `SQLITE_BIGENDIAN`, and `sqlite3Get4byte`. The decoder reads `pWal->szPage` as a byte count. The distinct compact field `pWal->hdr.szPage` has a different representation. |
| Specification | [SQLite file format §§4.1–4.2](https://sqlite.org/fileformat2.html#walformat) | Derive the recurrence and serialized fields from the published format. The C additionally checks for page number zero and context page size zero. Record those as implementation-level guards. |

## Specification and public proof obligations

### B. Independent arithmetic and format model

Work on byte sequences and pairs of 32-bit words. Write `extend(order, seed, bytes)` for a left fold over successive eight-byte groups. Decode the two words of each group in the selected order. For words `x,y` and state `a,b`, the next state is `a′ = a + x + b`, then `b′ = b + y + a′`, both modulo 2³². Prove the append law at eight-byte boundaries for arbitrary seeds. The pure fold can accept empty input even though the C helper requires positive length.

Frame metadata and stored checksum words are always big-endian. Magic `0x377f0682` selects little-endian checksum input and `0x377f0683` selects big-endian. Given a previous checksum, define

```text
candidate = extend(order, previous, header[0:8] ++ page)
accept    = saltMatches && pageNumber != 0 && pageSize != 0
            && candidate == storedChecksum
```

Slices are half-open. Compare the eight salt bytes separately. The header contribution is **eight bytes**; the implementation has a nearby comment mentioning sixteen, while both executed calls and the file-format specification use eight. A zero database-size field denotes a non-commit frame and can be accepted. A checksum match means agreement with this recurrence and carries no authenticity guarantee.

### P1. Source theorem for the checksum helper

For every admitted invocation of the pinned `walChecksumBytes`, all maximal source runs terminate with the same final state and no modeled fault. The two output words equal `extend` applied to the initial input bytes and seed. All caller memory outside the eight-byte output is preserved.

- Admit every length from 8 through 65,536 divisible by eight, arbitrary bytes and seeds, and both values of the native/swapped selector used by SQLite. On the chosen little-endian host these exercise both serialized orders.
- Admit a null seed pointer (zero initial state), a separate initialized two-word seed, and exact aliasing `aIn == aOut`. In the alias case read the seed from the **initial** heap. Require readable, suitably aligned source words and writable output, with data and output disjoint by byte range. Uninitialized output is valid when the initial seed lives elsewhere or is null.
- Cover the swapped loop, ordinary native loop, and native 64-byte unrolled loop. Relate the cursor and two locals to the fold over the consumed prefix. Prove one eight-byte step once, compose it eight times for a 64-byte iteration, and use remaining groups as the variant. Derive alignment, one-past pointer validity, and bounds for every load. A caller-frame equality describes observable final memory; claim absence of transient writes outside that frame only if separately proved.

### P2. Source theorem for the frame decoder

Quantify over arbitrary initialized frame bytes, a complete 24-byte header, and a complete page of any supported SQLite size (powers of two from 512 to 65,536 in the selected configuration). Agree the initial C context with the specification on order, salt, byte count and previous checksum. Quantify over **every** previous checksum so the theorem composes. Provide a separate early-return lemma for a zero page-size context. The caller supplies live memory and initialized fields that are read. Use byte-range separation so header and payload may be adjacent slices of one allocation. The distinct page-number and database-size outputs are writable and may start uninitialized.

For every admitted call, prove termination, uniqueness and fault freedom, then prove this entire observation. The rows use source evaluation order.

| First applicable condition | Return | Rolling checksum in final context | Two scalar outputs |
|---|---:|---|---|
| Salt mismatch, zero page number, or zero context page size | 0 | Initial pair | Both preserve their original cells |
| Early guards pass and either stored checksum word differs | 0 | Computed candidate pair | Both preserve their original cells |
| Early guards pass and both words agree | 1 | Computed candidate pair | Big-endian page number and database-size field, respectively |

Preserve all input bytes and all other caller memory, including unrelated bytes in the same `Wal` object. State acceptance as an **iff**. The second row matters: the real function extends `pWal->hdr.aFrameCksum` in place twice before comparing it. A blanket rollback postcondition on failure would be false.

### P3. Accepted-prefix corollary

For a well-formed WAL header, start from `extend(order, (0,0), walHeader[0:24])`. Induct over a finite sequence of complete frames supplied by a caller that stops on the first rejection. Derive that the successful prefix, decoded fields and per-frame checksums agree with the format fold. Distinguish the last accepted checksum from the concrete checksum cell after a late rejection. Instantiate the memory admission for the recovery layout `aData = aFrame + 24` and the two distinct local outputs. Treat completed reads and the validated header as premises. This corollary is about successive calls to the decoder; proving the surrounding SQLite recovery loop would additionally require its I/O, index updates and commit handling.

## Implementation plan and task DAG

An arrow means the earlier task must supply its deliverable before the later one can close. The table gives the same immediate dependencies for agents reading plain Markdown.

```mermaid
flowchart TD
    A["A · Pin source and target"]
    B["B · Specify WAL bytes"]
    C["C · Audit SeaLean semantics"]
    D["D · Admit checksum C"]
    E["E · Admit decoder and helpers"]
    F["F · Build native reference checks"]
    G["G · Prove checksum P1"]
    H["H · Prove decoder P2"]
    I["I · Prove prefix P3"]
    J["J · Verify release evidence"]
    A --> D
    C --> D
    A --> E
    C --> E
    A --> F
    B --> F
    B --> G
    D --> G
    G --> H
    E --> H
    H --> I
    F --> J
    I --> J
```

| Task | Needs | Work and completion evidence |
|---|---|---|
| A · Pin source and target | — | Reproduce both pins. Choose one ordinary x86-64 little-endian LP64 build with WAL enabled. Record compiler, flags, generated headers, defines, assertions, byte order, integer widths, alignment and provenance of artifacts. Deterministically preprocess or extract the reachable bodies from the pinned translation units; retain the mapping to files and source spans. Record layout evidence for each accessed field. |
| B · Specify WAL bytes | — | Implement the independent fold, field decoder, acceptance predicate and exit observations. Prove append. Include hand-calculated vectors and witnesses for acceptance and rejection. Keep the spec independent of the C AST and branch structure. |
| C · Audit SeaLean semantics | — | Compare both bodies with `Syntax`, `Typing`, `Exec`, and `Core/Mem`. Record each missing construct and whether it needs a parser rule, a typed desugaring, a memory rule, or a target assumption. Specify how byte storage may be read as aligned `u32` on this profile, including object bounds, aliasing/effective type, and one-past comparisons. Document any residual implementation-defined or trusted interpretation. |
| D · Admit checksum C | A, C | Emit and typecheck the source body with unsigned-32 arithmetic, bit operations, casts, `do/while`, compound assignment and post-increment. First execute a **symbolic single native pair** from the original expression `*aData++`: establish the read address, cursor increment, and updated word. Then admit all paths. Preserve evaluation effects when desugaring. Demonstrate that a changed data-dependent expression changes the emitted term. |
| E · Admit decoder and helpers | A, C | Support required struct/array lvalues, address-of, short-circuit evaluation, and real call/return through the program environment. Derive actual layout for `Wal` and its nested header. Bind `sqlite3Get4byte` to the branch selected in A. For the common GCC branch this entails a four-byte `memcpy` to a local and `__builtin_bswap32`. Model the defined byte-copy and byte-swap behavior, including the addressable local. Specify `memcmp` through equality of the eight bytes when its result is compared to zero. Identify library and builtin contracts in the trust ledger. |
| F · Build native reference checks | A, B | Exercise the actual pinned static functions in a test-only build or same-translation-unit wrapper. Compare them with vectors from B. Capture the return, both outputs, rolling checksum and surrounding bytes. Include a recovery-shaped allocation. Record the command and source ID. This can run while the Lean proofs are in progress. |
| G · Prove P1 | B, D | Prove all loop paths and seed modes under one public theorem. Add a `#print axioms` entry. **First milestone:** the original C helper satisfies the checksum and memory contract at arbitrary admitted lengths. |
| H · Prove P2 | E, G | Apply P1 at each concrete call with its in-place seed; derive both admissions from the caller. Prove each exit row, exact outputs and frame. Show at least one reachable example per row, including a late rejection whose final pair differs from its initial pair. |
| I · Prove P3 | H | Compose P2 across accepted frames using B’s append law. Give a same-allocation witness with adjacent header and page and a multi-frame example with nonzero prior checksum. Make explicit where the caller stops. |
| J · Verify and package | F, I | Run clean builds, existing regressions, WAL source gates and native checks. Publish theorem types, axiom reports, source identity, target configuration, reproduction commands and remaining trusted assumptions. |

D and E both touch source semantics. Agree on shared integer, pointer and call interfaces in C. If one agent owns both, finish D’s one-pair experiment first. If it exposes an unsupported object-model assumption, record the exact expression, required rule and scope of the resulting claim. A hand-translated Lean loop can help develop the invariant; close G only against the typed program derived from the pinned C.

## Evidence required for completion

1. **Native and Lean checks.** From zero seed, the eight bytes `00 01 02 03 04 05 06 07` produce `(0x03020100, 0x0a080604)` in little-endian order and `(0x00010203, 0x0406080a)` in big-endian order. Also cover nonzero and wrapping seeds, lengths 8, 24, 56, 64, 72 and 65,536, both seed-storage arrangements and null seed. Exercise minimum/maximum pages, both WAL orders, commit/non-commit success, each early guard and mismatch of each checksum word separately.
2. **Source binding.** Pin the source, header and helper closure and the preprocessed projection. Re-elaborate from bytes on the check path even with a warm Lake cache. Include a pin-drift test and a distinct semantic mutation test in a disposable copy: after refreshing only the test input pin, a changed accumulator update or returned output must invalidate the theorem or semantic check. A stale digest alone cannot demonstrate semantic sensitivity.
3. **Kernel and regression checks.** Follow the repo’s `lake build`, `bash tests/checks/axioms.sh`, existing ABI harness and JSON source-gate commands. Add the WAL public theorems to the existing axiom audit. Keep the existing axiom allowlist. Add WAL-specific native and source-gate commands and record their exact invocations. Update `docs/c-semantics.md` together with any semantic extension, as required by the repository.
4. **Trust statement.** Identify the source reader/preprocessor, ABI/layout evidence, selected interpretation of typed word loads, libc/builtin contracts and kernel assumptions. Tie equivalence to the shipped source to the precise preprocessing/slicing boundary. Keep target-compiler testing as corroborating evidence. Publish P1 independently if P2 is blocked, naming the exact missing source construct or obligation.
5. **Discrepancies.** If the reference and C differ, first check endianness, seed aliasing, rejection side effects, admission and the source binding. Distinguish a specification error, a SeaLean semantic gap, and an implementation defect. For a confirmed upstream correctness defect, prepare a minimal corrective change, an ordinary regression test, and the original theorem checked against the revised source. Record the original and corrected pins separately. [SQLite contribution guidance](https://github.com/sqlite/sqlite/blob/65ceee7c97b1ec3db2c2e76a78f3c254abc1d473/AGENTS.md)

**Suggested placement.** Use a WAL-specific namespace such as `Sealean.Sqlite.Wal` for the format, contracts, emitted program and public theorems. Place genuinely shared source-language changes under `Sealean/C/Source/`. Keep native fixtures alongside the repository’s existing tests. The final documentation should let a maintainer answer three questions from one page: which C bytes were checked, which complete frames can be accepted, and what memory changes when validation fails.
